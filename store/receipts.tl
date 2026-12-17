//! Content-addressed receipt store, hit matcher, and nightly-refusal eviction
//! (`store/receipts.tl`).
//!
//! over `kernel/receipts.tl`:
//! - Persists and retrieves `ObjectKind::Receipt` (`ReceiptRecord`) objects keyed by
//!   `(unit_key, checker_identity)`;
//! - Matches cached receipts under both stages:
//!   - **Closed stream (`match_receipt_closed`)**: verifies every gate, checker pin, policy hash,
//!     structured-name axiom footprint, supervised exit status, and checker-key agreement via
//!     `kernel::receipts::validate_receipt`, and requires the unit's whole transitive
//!     closure hash (`unit_closure_hash`) unchanged;
//!   - **Read set (`match_receipt_read_set`)**: verifies `validate_receipt` AND re-checks every
//!     declaration's logged `read_set` (every looked-up constant type, value, or inductive data,
//!     `ReadOutcome::Missing` included) and `fired_rules` (14 accelerated `Nat` ops,
//!     `String.ofList`, `Char.ofNat`, `Quot.lift` against pinned `def_hash`) via
//!     `kernel::receipts::verify_read_set_hit`;
//! - Strictly enforces the gate matrix (`tcb/checker/identity.toml`):
//!   - `GateKind::Release` NEVER accepts any cached receipt (zero receipts, zero images);
//!   - `GateKind::PerCommit` and `GateKind::Nightly` accept `CheckMode::FreshProcess` only;
//!   - `GateKind::EditLoop` accepts `FreshProcess` and `ResidentServer`, never `InProcessDev`;
//! - Implements transitive nightly-refusal eviction (`compute_eviction_closure`,
//!   `evict_on_nightly_refusal`): when a nightly checker refuses a unit, evicts that receipt,
//!   every receipt whose run started from an image it wrote (transitively across written images),
//!   and every `ObjectKind::Certificate` referencing an evicted receipt.
//!
//! All trait implementations are written by hand without `#[derive]`.

use crate::objects::{Store, StoreAdmin, StoreError, TypedStoreError, get_typed, put_typed};
use crate::schema::{
    ObjectKey, ObjectKind, ReceiptRecord, SchemaPayload, receipt_cache_key_digest,
};
use export::prelude::StructuredName;
use kernel::receipts::{
    CheckMode, DeclReceipt, GateExpectation, GateKind, LookupKind, ReadOutcome, ReadSetMiss,
    ReceiptHeader, ReceiptReject, ValidatedReceipt, receipt_satisfies_gate, validate_receipt,
    verify_read_set_hit,
};
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::fnops::Fn;
use lang::ghost_num::Nat;
use lang::int::{u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::seq::Seq;
use std::alloc::alloc::Alloc;
use std::alloc::hashmap::HashMap;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::hash::{Hash, Hasher};
use std::spec::set::Set;
use std::tools::blake3::Digest;
use tactics_api::attrs::simp;
use tcb::spec::prims::{Digest256, digest256_eq};

// ---- Stage selector, hit summary, and miss reasons --------------------------------------------------

/// Receipt cache matching stage.
pub enum ReceiptMatchStage {
    /// Requires the entire transitive unit closure digest unchanged.
    ClosureHash,
    /// Requires every declaration's logged read set (misses included) and fired rules unchanged.
    ReadSet,
}

impl Copy for ReceiptMatchStage {
    open(pub) fn copy(&self) -> (r: ReceiptMatchStage)
        ensures r == *self
    {
        match self {
            ReceiptMatchStage::ClosureHash => ReceiptMatchStage::ClosureHash,
            ReceiptMatchStage::ReadSet => ReceiptMatchStage::ReadSet,
        }
    }
}

impl Clone for ReceiptMatchStage {
    open(pub) fn clone(&self) -> (c: ReceiptMatchStage)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for ReceiptMatchStage {
    open(pub) fn eq(&self, other: &ReceiptMatchStage) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (ReceiptMatchStage::ClosureHash, ReceiptMatchStage::ClosureHash)
            | (ReceiptMatchStage::ReadSet, ReceiptMatchStage::ReadSet) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([ReceiptMatchStage::eq]);
}

/// Verified receipt cache hit returned by `match_receipt_closed` or `match_receipt_read_set`.
pub struct ReceiptHit {
    /// Matching stage under which the hit succeeded (`ClosureHash` or `ReadSet`).
    pub stage: ReceiptMatchStage,
    /// Validated TCB receipt summary (binary SHA-256, stream BLAKE3, decl count, enter steps, mode).
    pub validated: ValidatedReceipt,
    /// Composite `(unit_key, checker_identity)` cache digest.
    pub cache_key_digest: Digest,
}

/// Auditable reason a cached `ReceiptRecord` missed or was refused for the requested gate.
pub enum ReceiptMatchMiss {
    /// Release builds forbid all cached receipts and images.
    ReleaseForbidsReceipts,
    /// TCB gate, pin, policy, supervision, structured-name axiom, or checker-key check failed.
    ValidationFailed(ReceiptReject),
    /// Whole-unit closure digest differed from the receipt's recorded closure digest.
    ClosureHashMismatch {
        /// Current closure digest of the unit.
        expected: Digest,
        /// Closure digest recorded when the receipt was produced.
        found: Digest,
    },
    /// Read-set or fired-rule verification missed on declaration `decl_index`.
    ReadSetMissed {
        /// Index of the mismatched declaration inside `receipt.decls`.
        decl_index: usize,
        /// Specific read-set lookup or fired-rule mismatch.
        miss: ReadSetMiss,
    },
}

/// Summary of a transitive eviction performed after a nightly checker refuses a unit.
pub struct EvictionReport {
    /// Receipt key that failed nightly cross-checking.
    pub refused_receipt: ObjectKey,
    /// Every environment image SHA-256 tainted because it was written by an evicted receipt.
    pub tainted_images: Vec<Digest256>,
    /// All evicted `ObjectKind::Receipt` keys (including `refused_receipt` and downstream dependents).
    pub evicted_receipts: Vec<ObjectKey>,
    /// All evicted `ObjectKind::Certificate` keys whose `receipt_key` was evicted.
    pub evicted_certificates: Vec<ObjectKey>,
    /// Total bytes reclaimed on disk by deleting evicted receipts and certificates.
    pub freed_bytes: u64,
}

impl Drop for EvictionReport {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let EvictionReport {
            refused_receipt: _,
            tainted_images,
            evicted_receipts,
            evicted_certificates,
            freed_bytes: _,
        } = self;
        let _ = (tainted_images, evicted_receipts, evicted_certificates);
    }
}

// ---- Store persistence helpers for `ObjectKind::Receipt` --------------------------------------------

/// Persists a `ReceiptRecord` in the active `Store` under `ObjectKind::Receipt` with explicit `deps`.
pub fn store_receipt(
    deps: &[ObjectKey],
    rec: ReceiptRecord,
) -> (r: Result<ObjectKey, StoreError>) with Store + Alloc
    ensures match r {
        Result::Ok(k) => k.kind == ObjectKind::Receipt,
        Result::Err(_) => true,
    }
{
    let payload = SchemaPayload::Receipt(rec);
    put_typed(deps, &payload)
}

/// Retrieves and decodes a `ReceiptRecord` from the active `Store` at `key`.
pub fn lookup_receipt(
    key: ObjectKey,
) -> (r: Result<Option<ReceiptRecord>, TypedStoreError>) with Store + Alloc + div
    requires key.kind == ObjectKind::Receipt
    ensures match r {
        Result::Ok(_) | Result::Err(_) => true,
    }
{
    match get_typed(key)? {
        Option::Some(SchemaPayload::Receipt(rec)) => Result::Ok(Option::Some(rec)),
        Option::Some(_) => Result::Ok(Option::None),
        Option::None => Result::Ok(Option::None),
    }
}

// ---- Receipt matchers ---------------------------------------------------------

/// Matches a cached `ReceiptRecord` under (full-closure hash + full TCB validation).
///
/// Always rejects `GateKind::Release`, rejects `ResidentServer`/`InProcessDev` on counted
/// gates (`PerCommit`/`Nightly`), enforces checker-key agreement against `expected_merkle_keys`,
/// and requires `rec.unit_closure_hash == *current_closure_hash`.
pub fn match_receipt_closed(
    rec: &ReceiptRecord,
    expect: &GateExpectation,
    expected_merkle_keys: &HashMap<Digest, Digest>,
    expected_decl_count: u64,
    current_closure_hash: &Digest,
) -> (r: Result<ReceiptHit, ReceiptMatchMiss>) with Alloc
    ensures (expect.gate == GateKind::Release) ==> match r {
        Result::Err(ReceiptMatchMiss::ReleaseForbidsReceipts) => true,
        _ => false,
    }
    ensures !receipt_satisfies_gate(rec.receipt.header.mode, expect.gate) ==> match r {
        Result::Err(_) => true,
        Result::Ok(_) => false,
    }
    ensures (rec.unit_closure_hash != *current_closure_hash) ==> match r {
        Result::Err(_) => true,
        Result::Ok(_) => false,
    }
    ensures match r {
        Result::Ok(hit) => hit.stage == ReceiptMatchStage::ClosureHash
            && expect.gate != GateKind::Release
            && receipt_satisfies_gate(hit.validated.mode, expect.gate)
            && rec.unit_closure_hash == *current_closure_hash,
        Result::Err(_) => true,
    }
{
    if expect.gate == GateKind::Release {
        return Result::Err(ReceiptMatchMiss::ReleaseForbidsReceipts);
    }
    let validated = match validate_receipt(&rec.receipt, expect, expected_merkle_keys, expected_decl_count) {
        Result::Ok(v) => v,
        Result::Err(e) => return Result::Err(ReceiptMatchMiss::ValidationFailed(e)),
    };
    if !rec.unit_closure_hash.eq(current_closure_hash) {
        return Result::Err(ReceiptMatchMiss::ClosureHashMismatch {
            expected: current_closure_hash.copy(),
            found: rec.unit_closure_hash.copy(),
        });
    }
    let cache_key_digest = receipt_cache_key_digest(&rec.cache_key);
    Result::Ok(ReceiptHit {
        stage: ReceiptMatchStage::ClosureHash,
        validated,
        cache_key_digest,
    })
}

/// Matches a cached `ReceiptRecord` under (read-set + fired name-keyed rules + TCB
/// gate/checker/policy/ validation).
///
/// Re-verifies every declaration's `read_set` (every looked-up constant type, value, or inductive
/// data, including `ReadOutcome::Missing`) and every fired name-keyed rule against the pinned
/// definition hashes via `kernel::receipts::verify_read_set_hit`.
pub fn match_receipt_read_set<F: Fn(&StructuredName, LookupKind) -> ReadOutcome>(
    rec: &ReceiptRecord,
    expect: &GateExpectation,
    expected_merkle_keys: &HashMap<Digest, Digest>,
    expected_decl_count: u64,
    probe: &F,
) -> (r: Result<ReceiptHit, ReceiptMatchMiss>) with Alloc
    requires forall d_idx in 0usize..rec.receipt.decls.len() {
        forall e_idx in 0usize..rec.receipt.decls[d_idx].read_set.len() {
            probe.requires(
                &rec.receipt.decls[d_idx].read_set[e_idx].const_name,
                rec.receipt.decls[d_idx].read_set[e_idx].kind,
            )
        }
    }
    ensures (expect.gate == GateKind::Release) ==> match r {
        Result::Err(ReceiptMatchMiss::ReleaseForbidsReceipts) => true,
        _ => false,
    }
    ensures !receipt_satisfies_gate(rec.receipt.header.mode, expect.gate) ==> match r {
        Result::Err(_) => true,
        Result::Ok(_) => false,
    }
    ensures match r {
        Result::Ok(hit) => hit.stage == ReceiptMatchStage::ReadSet
            && expect.gate != GateKind::Release
            && receipt_satisfies_gate(hit.validated.mode, expect.gate),
        Result::Err(_) => true,
    }
{
    if expect.gate == GateKind::Release {
        return Result::Err(ReceiptMatchMiss::ReleaseForbidsReceipts);
    }
    let validated = match validate_receipt(&rec.receipt, expect, expected_merkle_keys, expected_decl_count) {
        Result::Ok(v) => v,
        Result::Err(e) => return Result::Err(ReceiptMatchMiss::ValidationFailed(e)),
    };
    for i in 0usize..rec.receipt.decls.len() {
        let decl: &DeclReceipt = &rec.receipt.decls[i];
        if let Result::Err(miss) = verify_read_set_hit(decl, probe) {
            return Result::Err(ReceiptMatchMiss::ReadSetMissed { decl_index: i, miss });
        }
    }
    let cache_key_digest = receipt_cache_key_digest(&rec.cache_key);
    Result::Ok(ReceiptHit {
        stage: ReceiptMatchStage::ReadSet,
        validated,
        cache_key_digest,
    })
}

// ---- Ghost image-chain taint & nightly-refusal eviction specification -------------------------------

/// Value wrapper over `Digest256` supplying `Copy`, `Clone`, and `Eq` for ghost `Set<ImageDigest>`
/// taint tracking (`tcb/spec/prims::Digest256` lives below `lang` and carries `digest256_eq`).
pub struct ImageDigest {
    /// Underlying 256-bit SHA-256 environment image digest.
    pub raw: Digest256,
}

impl ImageDigest {
    /// Wraps a TCB `Digest256` as an `ImageDigest`.
    pub open(pub) fn from_digest256(raw: Digest256) -> (d: ImageDigest)
        ensures digest256_eq(&d.raw, &raw)
    {
        ImageDigest { raw }
    }
}

impl Copy for ImageDigest {
    open(pub) fn copy(&self) -> (r: ImageDigest)
        ensures r == *self
    {
        ImageDigest {
            raw: Digest256 {
                w0: self.raw.w0,
                w1: self.raw.w1,
                w2: self.raw.w2,
                w3: self.raw.w3,
            },
        }
    }
}

impl Clone for ImageDigest {
    open(pub) fn clone(&self) -> (c: ImageDigest)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for ImageDigest {
    open(pub) fn eq(&self, other: &ImageDigest) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        digest256_eq(&self.raw, &other.raw)
    }
    law eq_spec(a, b) by crush([ImageDigest::eq, digest256_eq]);
}

impl Hash for ImageDigest {
    fn hash<H: Hasher>(&self, state: H) -> H {
        let s1 = state.write_u64(self.raw.w0);
        let s2 = s1.write_u64(self.raw.w1);
        let s3 = s2.write_u64(self.raw.w2);
        s3.write_u64(self.raw.w3)
    }
}

/// Copies a 4-word `Digest256` value.
fn copy_digest256(d: &Digest256) -> (c: Digest256)
    ensures digest256_eq(&c, d)
{
    Digest256 { w0: d.w0, w1: d.w1, w2: d.w2, w3: d.w3 }
}

/// Ghost metadata view of one stored receipt's `(key, start_image_hash, end_image_hash)` image edge.
pub ghost struct ReceiptImageEdge {
    /// Object key of the receipt (`ObjectKind::Receipt`).
    pub receipt_key: ObjectKey,
    /// Starting environment image hash loaded before checking (`Option::None` for cold start).
    pub start_image: Option<ImageDigest>,
    /// Environment image hash written after checking (`Option::Some` when run persisted an image).
    pub end_image: Option<ImageDigest>,
}

impl Copy for ReceiptImageEdge {
    open(pub) fn copy(&self) -> (r: ReceiptImageEdge)
        ensures r == *self
    {
        *self
    }
}

/// Whether `edge` is tainted by `tainted_receipts` or by starting from an image in `tainted_images`.
pub open(pub) ghost fn edge_is_tainted(
    edge: ReceiptImageEdge,
    tainted_receipts: Set<ObjectKey>,
    tainted_images: Set<ImageDigest>,
) -> bool {
    tainted_receipts.contains(edge.receipt_key)
        || (match edge.start_image {
            Option::Some(img) => tainted_images.contains(img),
            Option::None => false,
        })
}

/// Single fixpoint sweep over `edges`, propagating taint from any tainted receipt to the image it
/// wrote (`end_image`) and from any tainted image to every receipt that started from it.
pub open(pub) ghost fn taint_sweep_step(
    edges: Seq<ReceiptImageEdge>,
    tainted_receipts: Set<ObjectKey>,
    tainted_images: Set<ImageDigest>,
) -> (Set<ObjectKey>, Set<ImageDigest>)
    decreases edges.len()
{
    if edges.len() == 0 {
        (tainted_receipts, tainted_images)
    } else {
        let e = edges.index_at(0);
        let (tr, ti) = taint_sweep_step(edges.subrange(1, edges.len()), tainted_receipts, tainted_images);
        if edge_is_tainted(e, tr, ti) {
            let tr2 = tr.insert(e.receipt_key);
            let ti2 = match e.end_image {
                Option::Some(out_img) => ti.insert(out_img),
                Option::None => ti,
            };
            (tr2, ti2)
        } else {
            (tr, ti)
        }
    }
}

/// Bounded `rounds`-pass transitive nightly-eviction closure starting from `{refused_key}`.
pub open(pub) ghost fn nightly_eviction_closure_spec(
    edges: Seq<ReceiptImageEdge>,
    refused_key: ObjectKey,
    rounds: Nat,
) -> (Set<ObjectKey>, Set<ImageDigest>)
    decreases rounds
{
    if rounds == 0 {
        (Set::singleton(refused_key), Set::empty())
    } else {
        let (tr, ti) = nightly_eviction_closure_spec(edges, refused_key, rounds - 1);
        taint_sweep_step(edges, tr, ti)
    }
}

// ---- Exec nightly-refusal eviction ------------------------------------------------------------------

/// Pure helper computing all receipts and environment images transitively tainted by refusing
/// `refused_key` over `all_receipts: &[(ObjectKey, ReceiptHeader)]`.
///
/// Includes `refused_key` itself, its `end_image_hash` (if any), and transitively every receipt
/// whose `start_image_hash` equals a tainted image together with any `end_image_hash` it wrote.
pub fn compute_eviction_closure(
    refused_key: ObjectKey,
    all_receipts: &[(ObjectKey, ReceiptHeader)],
) -> (out: (Vec<ObjectKey>, Vec<Digest256>)) with Alloc + div
    requires refused_key.kind == ObjectKind::Receipt
    ensures out.0.len() >= 1usize
    ensures out.0[0usize] == refused_key
{
    let mut tainted_receipt_set = HashMap::<ObjectKey, bool>::new();
    let mut tainted_receipts = Vec::<ObjectKey>::new();
    let _ = tainted_receipt_set.insert(refused_key.copy(), true);
    tainted_receipts.push(refused_key.copy());

    let mut tainted_image_set = HashMap::<ImageDigest, bool>::new();
    let mut tainted_images = Vec::<Digest256>::new();

    let mut changed = true;
    while changed
        invariant tainted_receipts.len() >= 1usize
        invariant tainted_receipts[0usize] == refused_key
    {
        changed = false;
        for i in 0usize..all_receipts.len()
            invariant tainted_receipts.len() >= 1usize
            invariant tainted_receipts[0usize] == refused_key
        {
            let rkey = all_receipts[i].0.copy();
            let hdr = &all_receipts[i].1;
            let start_tainted = match &hdr.start_image_hash {
                Option::Some(start_img) => {
                    let img = ImageDigest::from_digest256(copy_digest256(start_img));
                    tainted_image_set.contains_key(&img)
                }
                Option::None => false,
            };
            let is_tainted = tainted_receipt_set.contains_key(&rkey) || start_tainted;
            if is_tainted {
                if !tainted_receipt_set.contains_key(&rkey) {
                    let _ = tainted_receipt_set.insert(rkey.copy(), true);
                    tainted_receipts.push(rkey);
                    changed = true;
                }
                if let Option::Some(end_img) = &hdr.end_image_hash {
                    let img = ImageDigest::from_digest256(copy_digest256(end_img));
                    if !tainted_image_set.contains_key(&img) {
                        let _ = tainted_image_set.insert(img, true);
                        tainted_images.push(copy_digest256(end_img));
                        changed = true;
                    }
                }
            }
        }
    }

    (tainted_receipts, tainted_images)
}

/// Evicts `refused_key`, every receipt whose run started from an image written by an evicted
/// receipt (transitively), and every `ObjectKind::Certificate` citing an evicted receipt from the
/// store.
pub fn evict_on_nightly_refusal(
    refused_key: ObjectKey,
) -> (r: Result<EvictionReport, StoreError>) with Store + StoreAdmin + Alloc + div
    requires refused_key.kind == ObjectKind::Receipt
    ensures match r {
        Result::Ok(rep) => rep.refused_receipt == refused_key && rep.evicted_receipts.len() >= 1usize,
        Result::Err(_) => true,
    }
{
    let receipt_keys = StoreAdmin::list_keys_of_kind(ObjectKind::Receipt)?;
    let mut all_receipts = Vec::<(ObjectKey, ReceiptHeader)>::with_capacity(receipt_keys.len());
    for i in 0usize..receipt_keys.len() {
        let rk = receipt_keys[i].copy();
        match lookup_receipt(rk.copy()) {
            Result::Ok(Option::Some(rec)) => {
                all_receipts.push((rk, rec.receipt.header));
            }
            Result::Ok(Option::None) => {}
            Result::Err(TypedStoreError::Store(e)) => return Result::Err(e),
            Result::Err(TypedStoreError::Schema(_)) => {}
        }
    }

    let (evicted_receipts, tainted_images) =
        compute_eviction_closure(refused_key.copy(), all_receipts.as_slice());

    let mut evicted_receipt_set = HashMap::<ObjectKey, bool>::new();
    for i in 0usize..evicted_receipts.len() {
        let _ = evicted_receipt_set.insert(evicted_receipts[i].copy(), true);
    }

    let cert_keys = StoreAdmin::list_keys_of_kind(ObjectKind::Certificate)?;
    let mut evicted_certificates = Vec::<ObjectKey>::new();
    for i in 0usize..cert_keys.len() {
        let ck = cert_keys[i].copy();
        match get_typed(ck.copy()) {
            Result::Ok(Option::Some(SchemaPayload::Certificate(cert_rec))) => {
                if evicted_receipt_set.contains_key(&cert_rec.receipt_key) {
                    evicted_certificates.push(ck);
                }
            }
            Result::Ok(_) => {}
            Result::Err(TypedStoreError::Store(e)) => return Result::Err(e),
            Result::Err(TypedStoreError::Schema(_)) => {}
        }
    }

    let mut freed_bytes: u64 = 0u64;
    for i in 0usize..evicted_receipts.len() {
        let reclaimed = StoreAdmin::remove_object(evicted_receipts[i].copy())?;
        freed_bytes = freed_bytes.saturating_add(reclaimed);
    }
    for j in 0usize..evicted_certificates.len() {
        let reclaimed = StoreAdmin::remove_object(evicted_certificates[j].copy())?;
        freed_bytes = freed_bytes.saturating_add(reclaimed);
    }

    Result::Ok(EvictionReport {
        refused_receipt: refused_key,
        tainted_images,
        evicted_receipts,
        evicted_certificates,
        freed_bytes,
    })
}

// ---- Gate-policy & eviction soundness laws ----------------------------------------------------------

/// Release builds NEVER accept any cached receipt.
pub law release_always_misses_closed(
    rec: &ReceiptRecord,
    expect: &GateExpectation,
    expected_merkle_keys: &HashMap<Digest, Digest>,
    expected_decl_count: u64,
    current_closure_hash: &Digest,
) with Alloc
    requires expect.gate == GateKind::Release
    ensures match match_receipt_closed(rec, expect, expected_merkle_keys, expected_decl_count, current_closure_hash) {
        Result::Err(ReceiptMatchMiss::ReleaseForbidsReceipts) => true,
        _ => false,
    }
    by crush([match_receipt_closed::ensures(
        rec,
        expect,
        expected_merkle_keys,
        expected_decl_count,
        current_closure_hash,
    )]);

/// Resident-server receipts can never satisfy `PerCommit` or `Nightly` gates (`identity.toml`).
#[simp]
pub law resident_never_satisfies_per_commit_or_nightly()
    ensures !receipt_satisfies_gate(CheckMode::ResidentServer, GateKind::PerCommit)
        && !receipt_satisfies_gate(CheckMode::ResidentServer, GateKind::Nightly)
    by crush([receipt_satisfies_gate]);

/// `taint_sweep_step` never drops any already-tainted receipt or image.
pub law taint_sweep_step_monotone(
    edges: Seq<ReceiptImageEdge>,
    tr: Set<ObjectKey>,
    ti: Set<ImageDigest>,
)
    ensures {
        let (tr2, ti2) = taint_sweep_step(edges, tr, ti);
        tr.subset(tr2) && ti.subset(ti2)
    }
    decreases edges.len()
{
    by then(
        induction(edges),
        crush([taint_sweep_step, Set::subset_iff, Set::contains_insert]),
    )
}

/// If a receipt starting from a tainted `ImageDigest` is checked by `edge_is_tainted`, it is marked
/// tainted so downstream dependents are evicted alongside the refused receipt.
#[simp]
pub law tainted_start_image_taints_receipt(
    receipt_key: ObjectKey,
    start: ImageDigest,
    end_image: Option<ImageDigest>,
    tr: Set<ObjectKey>,
    ti: Set<ImageDigest>,
)
    requires ti.contains(start)
    ensures edge_is_tainted(
        ReceiptImageEdge { receipt_key, start_image: Option::Some(start), end_image },
        tr,
        ti,
    )
    by crush([edge_is_tainted]);

/// Nightly eviction closure ALWAYS retains `refused_key` in the evicted receipt set for every `rounds`.
pub law nightly_eviction_always_evicts_refused(
    edges: Seq<ReceiptImageEdge>,
    refused_key: ObjectKey,
    rounds: Nat,
)
    ensures nightly_eviction_closure_spec(edges, refused_key, rounds).0.contains(refused_key)
    decreases rounds
{
    by then(
        induction(rounds),
        crush([
            nightly_eviction_closure_spec,
            taint_sweep_step_monotone,
            Set::contains_singleton,
            Set::subset_elim,
        ]),
    )
}
