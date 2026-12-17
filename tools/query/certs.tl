//! Stable, versioned read-only view of per-function certificates, whole-program link certificates,
//! and dropped-pass audit records (`tools/query/certs.tl`).
//!
//! Part of the L9 `[api]` `tools/query` crate:
//! - Sits strictly in the **stable, versioned** tier (`CERT_VIEW_VERSION = 1.0`,
//!   `StabilityTier::StableVersioned`).
//! - Surfaces every content-addressed `ObjectKind::Certificate` (`FunCertEntry`, carrying
//!   `CertKeyData`, cited rule count, and `inst`-only inlined callee count) and whole-program
//!   `ProgCertEntry` (`link_check` + `data_check` + `--check-exe` verification status).
//! - Joins per-function certificates with `ReceiptView` to produce sorted, sectioned
//!   `CertChainReport` views for `tlc show --cert` and gate evaluation (`PerCommit`, `Nightly`,
//!   `Release`).
//! - Exposes `DroppedPassRecord` entries emitted whenever `on_uncertified = "drop-pass"` drops a
//!   pass, powering the `[ratchets]` `dropped_passes = 0` metric in `tools/policy/ratchets.tl`.

use crate::receipts::ReceiptView;
use compiler::driver::show::{CertChainReport, CertChainStep};
use compiler::passes::policy::DroppedPassRecord;
use compiler::query::hir::{ItemId, StabilityTier, ViewVersion};
use door::types::{Digest, FunId, ImageHash};
use export::prelude::StructuredName;
use kernel::receipts::{CheckMode, GateKind, SupervisedExitClass};
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u8, u16, u64, usize};
use lang::option::Option;
use lang::ordering::Ordering;
use lang::seq::Seq;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::effect::Steps;
use std::tools::store::{ObjectKey, ObjectKind};
use store::schema::{CertKeyData, CertificateRecord, ProgCertRecord, cert_key_digest};
use tactics_api::attrs::simp;
use tcb::checker::supervisor::CheckerKind;

// ---- Stable Schema Version --------------------------------------------------------------------------

/// Current stable schema version of `CertView` (`1.0`).
pub const CERT_VIEW_VERSION: ViewVersion = ViewVersion { major: 1u16, minor: 0u16 };

// ---- Certificate Stage Classification ---------------------------------------------------------------

/// Compilation certification step represented by one `ObjectKind::Certificate`.
pub enum CertStageKind {
    /// Generic Core₀ -> monomorphic Core (`inst_check`, inlining, `Copy::copy`, affine renaming).
    InstCheck,
    /// Monomorphic Core -> MIR simulation (`Sim<CoreMir>`, memory bridge, `NoTrap` citations).
    SimCoreMir,
    /// MIR -> physical target dialect simulation (`Sim<MirA64>` / `Sim<MirX64>`, isel + RA).
    SimMirMach,
    /// Physical dialect -> object bytes decode-and-compare (`layout_check`).
    LayoutCheck,
    /// Whole-program object -> linked image relocation check (`link_check`).
    LinkCheck,
    /// Whole-program read-only and mutable data-section check (`data_check`).
    DataCheck,
    /// Certified userland `asm fn` trust step (`door::certify_asm`).
    AsmTrust,
    /// Userland optimization pass certified via `door::certify_by` (`impl Pass<A, B>`).
    CustomPass,
}

impl CertStageKind {
    /// Canonical single-byte discriminant (`0..=7`).
    pub open(pub) fn tag(self) -> (t: u8)
        ensures t <= 7u8
    {
        match self {
            CertStageKind::InstCheck => 0u8,
            CertStageKind::SimCoreMir => 1u8,
            CertStageKind::SimMirMach => 2u8,
            CertStageKind::LayoutCheck => 3u8,
            CertStageKind::LinkCheck => 4u8,
            CertStageKind::DataCheck => 5u8,
            CertStageKind::AsmTrust => 6u8,
            CertStageKind::CustomPass => 7u8,
        }
    }

    /// Canonical stage label printed in `tlc show --cert`.
    pub open(pub) fn as_str(self) -> (s: &'static str)
        ensures !s.is_empty()
    {
        match self {
            CertStageKind::InstCheck => "inst_check",
            CertStageKind::SimCoreMir => "Sim<CoreMir>",
            CertStageKind::SimMirMach => "Sim<MirMach>",
            CertStageKind::LayoutCheck => "layout_check",
            CertStageKind::LinkCheck => "link_check",
            CertStageKind::DataCheck => "data_check",
            CertStageKind::AsmTrust => "certify_asm",
            CertStageKind::CustomPass => "custom_pass",
        }
    }

    /// Whether this stage certifies an individual function (`InstCheck`, `Sim*`, `LayoutCheck`,
    /// `AsmTrust`, `CustomPass`) rather than a whole linked image.
    pub open(pub) fn is_per_function(self) -> (per_fn: bool)
        ensures per_fn <==> (self != CertStageKind::LinkCheck && self != CertStageKind::DataCheck)
    {
        match self {
            CertStageKind::LinkCheck | CertStageKind::DataCheck => false,
            _ => true,
        }
    }

    /// Whether this stage certifies a whole linked executable/library image (`LinkCheck` or `DataCheck`).
    pub open(pub) fn is_whole_program(self) -> (whole: bool)
        ensures whole <==> (self == CertStageKind::LinkCheck || self == CertStageKind::DataCheck)
    {
        match self {
            CertStageKind::LinkCheck | CertStageKind::DataCheck => true,
            _ => false,
        }
    }
}

impl Copy for CertStageKind {
    open(pub) fn copy(&self) -> (r: CertStageKind)
        ensures r == *self
    {
        match self {
            CertStageKind::InstCheck => CertStageKind::InstCheck,
            CertStageKind::SimCoreMir => CertStageKind::SimCoreMir,
            CertStageKind::SimMirMach => CertStageKind::SimMirMach,
            CertStageKind::LayoutCheck => CertStageKind::LayoutCheck,
            CertStageKind::LinkCheck => CertStageKind::LinkCheck,
            CertStageKind::DataCheck => CertStageKind::DataCheck,
            CertStageKind::AsmTrust => CertStageKind::AsmTrust,
            CertStageKind::CustomPass => CertStageKind::CustomPass,
        }
    }
}

impl Clone for CertStageKind {
    open(pub) fn clone(&self) -> (c: CertStageKind)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for CertStageKind {
    open(pub) fn eq(&self, other: &CertStageKind) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.copy().tag() == other.copy().tag()
    }
    law eq_spec(a, b) by crush([CertStageKind::eq, CertStageKind::tag]);
}

// ---- Per-Function & Whole-Program Certificate Entries -----------------------------------------------

/// Read-only view of one checked per-function certificate (`ObjectKind::Certificate`).
pub struct FunCertEntry {
    /// Content-addressed store key (`cert_object_key.kind == ObjectKind::Certificate`).
    pub cert_object_key: ObjectKey,
    /// Stable 64-bit Core₀ `FunId` of the certified function.
    pub fun_id: FunId,
    /// Optional stable HIR `ItemId` of the certified function.
    pub item_id: Option<ItemId>,
    /// Certification stage (`InstCheck`, `SimCoreMir`, `SimMirMach`, `LayoutCheck`, `AsmTrust`, `CustomPass`).
    pub stage: CertStageKind,
    /// Human-readable stage or userland pass path (e.g. `"Sim<MirA64>"`, `"my_opts::MulPow2"`).
    pub stage_label: String,
    /// Minimal certificate key (`fa`, `fb`, `w`, callee machine ifaces, `inst`-only inlined
    /// callees, cited rule hashes, checker key).
    pub cert_key: CertKeyData,
    /// Canonical BLAKE3 digest of `cert_key` (printed as 12-hex-digit hash in `show --cert`).
    pub cert_key_digest: Digest,
    /// Content digest of the checked refinement / layout theorem statement.
    pub stmt_digest: Digest,
    /// Store key of the `ObjectKind::Receipt` certifying this theorem (`receipt_key.kind == Receipt`).
    pub receipt_key: ObjectKey,
}

impl Drop for FunCertEntry {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let FunCertEntry {
            cert_object_key: _,
            fun_id: _,
            item_id: _,
            stage: _,
            stage_label,
            cert_key,
            cert_key_digest: _,
            stmt_digest: _,
            receipt_key: _,
        } = self;
        let _ = (stage_label, cert_key);
    }
}

impl FunCertEntry {
    /// Number of rewrite rules cited by this certificate's walk (`Cites::rules`).
    pub fn cited_rule_count(&self) -> (n: usize)
        ensures (n as Nat) == self.cert_key.rules.view().len()
    {
        self.cert_key.rules.len()
    }

    /// Number of inlined callee implementation hashes recorded in `cert_key` (`0` unless `InstCheck`).
    pub fn inlined_callee_count(&self) -> (n: usize)
        ensures (n as Nat) == self.cert_key.inlined_callees.view().len()
    {
        self.cert_key.inlined_callees.len()
    }
}

/// Read-only view of one whole-program linked image certificate (`ProgCertRecord`).
pub struct ProgCertEntry {
    /// Digest of the linked executable or library bytes (`ImageHash`).
    pub image_hash: ImageHash,
    /// Digest of the linked `top_exe` / `exe_satisfies` theorem statement.
    pub link_thm_digest: Digest,
    /// Ordered digests of every constituent per-function certificate key (`CertKey`).
    pub cert_keys: Vec<Digest>,
    /// Store key of the `ObjectKind::Receipt` certifying `link_check`.
    pub link_receipt_key: ObjectKey,
    /// Store key of the `ObjectKind::Receipt` certifying `data_check`.
    pub data_receipt_key: ObjectKey,
    /// True iff `tl-replay --check-exe` confirmed the file on disk matches `image_hash`.
    pub check_exe_verified: bool,
}

impl Drop for ProgCertEntry {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ProgCertEntry {
            image_hash: _,
            link_thm_digest: _,
            cert_keys,
            link_receipt_key: _,
            data_receipt_key: _,
            check_exe_verified: _,
        } = self;
        let _ = cert_keys;
    }
}

// ---- Ghost Specifications ---------------------------------------------------------------------------

/// Ghost predicate: every `FunCertEntry` in `certs` has `cert_object_key.kind == Certificate` and
/// `receipt_key.kind == Receipt`.
pub open(pub) ghost fn cert_entries_keys_valid_spec(certs: Seq<FunCertEntry>) -> Prop {
    forall i: Nat {
        i < certs.len() ==> (
            certs.index_at(i).cert_object_key.kind == ObjectKind::Certificate
                && certs.index_at(i).receipt_key.kind == ObjectKind::Receipt
        )
    }
}

/// Ghost predicate: only `CertStageKind::InstCheck` records `inlined_callees`; every other
/// certificate stage leaves `cert_key.inlined_callees` empty so body edits never re-key unrelated
/// downstream certificates.
pub open(pub) ghost fn non_inst_certs_no_inlined_callees_spec(certs: Seq<FunCertEntry>) -> Prop {
    forall i: Nat {
        (i < certs.len() && certs.index_at(i).stage != CertStageKind::InstCheck)
            ==> (certs.index_at(i).cert_key.inlined_callees.view().len() == 0)
    }
}

// ---- Private Helpers for Copying & Deterministic Ordering -------------------------------------------

fn copy_checker_kind(k: &CheckerKind) -> (out: CheckerKind)
    ensures out == *k
{
    match k {
        CheckerKind::LeanGen => CheckerKind::LeanGen,
        CheckerKind::LeanGenRef => CheckerKind::LeanGenRef,
        CheckerKind::TlReplay => CheckerKind::TlReplay,
        CheckerKind::Nanoda => CheckerKind::Nanoda,
    }
}

fn clone_structured_names(xs: &[StructuredName]) -> (out: Vec<StructuredName>) with Alloc
    ensures out.len() == xs.len()
{
    let mut out: Vec<StructuredName> = Vec::with_capacity(xs.len());
    let mut i: usize = 0usize;
    while i < xs.len()
        invariant i <= xs.len() && out.len() == i
        decreases xs.len() - i
    {
        out.push(xs[i].clone());
        i += 1usize;
    }
    out
}

fn clone_digests(xs: &[Digest]) -> (out: Vec<Digest>) with Alloc
    ensures out.len() == xs.len()
{
    let mut out: Vec<Digest> = Vec::with_capacity(xs.len());
    let mut i: usize = 0usize;
    while i < xs.len()
        invariant i <= xs.len() && out.len() == i
        decreases xs.len() - i
    {
        out.push(xs[i].copy());
        i += 1usize;
    }
    out
}

fn clone_fun_digest_pairs(xs: &[(u64, Digest)]) -> (out: Vec<(u64, Digest)>) with Alloc
    ensures out.len() == xs.len()
{
    let mut out: Vec<(u64, Digest)> = Vec::with_capacity(xs.len());
    let mut i: usize = 0usize;
    while i < xs.len()
        invariant i <= xs.len() && out.len() == i
        decreases xs.len() - i
    {
        out.push((xs[i].0, xs[i].1.copy()));
        i += 1usize;
    }
    out
}

fn clone_cert_key_data(k: &CertKeyData, keep_inlined: bool) -> (out: CertKeyData) with Alloc
    ensures !keep_inlined ==> (out.inlined_callees.view().len() == 0)
{
    let inlined = if keep_inlined {
        clone_fun_digest_pairs(k.inlined_callees.as_slice())
    } else {
        Vec::new()
    };
    CertKeyData {
        fa: k.fa.copy(),
        fb: k.fb.copy(),
        w: k.w.copy(),
        callees: clone_fun_digest_pairs(k.callees.as_slice()),
        inlined_callees: inlined,
        rules: clone_digests(k.rules.as_slice()),
        checker: k.checker.copy(),
    }
}

fn cmp_fun_cert_order(a: &FunCertEntry, b: &FunCertEntry) -> Ordering {
    if a.fun_id.0 < b.fun_id.0 {
        Ordering::Less
    } else if a.fun_id.0 > b.fun_id.0 {
        Ordering::Greater
    } else {
        let ta = a.stage.copy().tag();
        let tb = b.stage.copy().tag();
        if ta < tb {
            Ordering::Less
        } else if ta > tb {
            Ordering::Greater
        } else {
            Ordering::Equal
        }
    }
}

fn build_chain_step_from_receipt(
    stage_label: String,
    cert_key_digest_val: Digest,
    stmt_digest_val: Digest,
    receipt_key: ObjectKey,
    receipts: &ReceiptView,
) -> (res: (CertChainStep, bool, bool)) with Alloc {
    match receipts.get(receipt_key) {
        Option::Some(r) => {
            let fresh_ok = r.mode == CheckMode::FreshProcess
                && r.exit_class == SupervisedExitClass::Accepted
                && r.unsafe_or_partial_observed == 0u64
                && r.verified_declarations > 0u64;
            let rel_ok = receipts.has_three_checker_release(r.unit_key);
            let step = CertChainStep {
                stage_label,
                cert_key_digest: cert_key_digest_val,
                stmt_digest: stmt_digest_val,
                checker_id: r.checker_id.clone(),
                checker_kind: copy_checker_kind(&r.checker_kind),
                check_mode: r.mode.copy(),
                exit_class: r.exit_class.copy(),
                checker_steps: r.total_enter_steps,
                axiom_footprint: clone_structured_names(r.axiom_footprint.as_slice()),
            };
            (step, fresh_ok, rel_ok)
        }
        Option::None => {
            let step = CertChainStep {
                stage_label,
                cert_key_digest: cert_key_digest_val,
                stmt_digest: stmt_digest_val,
                checker_id: String::from_str("missing"),
                checker_kind: CheckerKind::LeanGen,
                check_mode: CheckMode::InProcessDev,
                exit_class: SupervisedExitClass::Refused { exit_code: 1u8 },
                checker_steps: 0u64,
                axiom_footprint: Vec::new(),
            };
            (step, false, false)
        }
    }
}

fn contains_digest(xs: &[Digest], target: Digest) -> bool {
    let mut i: usize = 0usize;
    while i < xs.len()
        invariant i <= xs.len()
        decreases xs.len() - i
    {
        if xs[i] == target {
            return true;
        }
        i += 1usize;
    }
    false
}

// ---- `CertView` (Stable, Versioned Read-Only Certificate Facade) ------------------------------------

/// Stable, versioned read-only view of per-function certificates, whole-program `ProgCert`s, and
/// `on_uncertified = "drop-pass"` drop records.
pub struct CertView {
    version: ViewVersion,
    fun_certs: Vec<FunCertEntry>,
    prog_certs: Vec<ProgCertEntry>,
    dropped_passes: Vec<DroppedPassRecord>,
    uncertified_funs: Vec<FunId>,
}

impl Drop for CertView {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let CertView {
            version: _,
            fun_certs,
            prog_certs,
            dropped_passes,
            uncertified_funs,
        } = self;
        let _ = (fun_certs, prog_certs, dropped_passes, uncertified_funs);
    }
}

impl CertView {
    /// Constructs an empty `CertView` at `CERT_VIEW_VERSION`.
    pub fn empty() -> (v: CertView)
        ensures v.stability_tier().is_stable()
            && v.version() == CERT_VIEW_VERSION
            && v.fun_certs().len() == 0usize
            && v.prog_certs().len() == 0usize
            && v.dropped_pass_count() == 0u64
    {
        CertView {
            version: CERT_VIEW_VERSION,
            fun_certs: Vec::new(),
            prog_certs: Vec::new(),
            dropped_passes: Vec::new(),
            uncertified_funs: Vec::new(),
        }
    }

    /// Stability tier of `CertView` (always `StabilityTier::StableVersioned`).
    pub fn stability_tier(&self) -> (tier: StabilityTier)
        ensures tier.is_stable() && tier.version() == self.version()
    {
        StabilityTier::StableVersioned { version: self.version }
    }

    /// Schema version of this `CertView` instance (currently `CERT_VIEW_VERSION`).
    pub fn version(&self) -> (v: ViewVersion)
        ensures true
    {
        self.version
    }

    /// Read-only slice of all per-function certificates in deterministic `(fun_id, stage)` order.
    pub fn fun_certs(&self) -> (cs: &[FunCertEntry])
        ensures true
    {
        self.fun_certs.as_slice()
    }

    /// Collects all certificates belonging to Core₀ function `fun_id` in pipeline stage order.
    pub fn fun_certs_for(&self, fun_id: FunId) -> (cs: Vec<&FunCertEntry>) with Alloc
        ensures cs.len() <= self.fun_certs().len()
    {
        let mut out: Vec<&FunCertEntry> = Vec::new();
        let mut i: usize = 0usize;
        while i < self.fun_certs.len()
            invariant i <= self.fun_certs.len() && out.len() <= i
            decreases self.fun_certs.len() - i
        {
            if self.fun_certs[i].fun_id == fun_id {
                out.push(&self.fun_certs[i]);
            }
            i += 1usize;
        }
        out
    }

    /// Collects all certificates belonging to stable HIR item `item`.
    pub fn fun_certs_for_item(&self, item: ItemId) -> (cs: Vec<&FunCertEntry>) with Alloc
        ensures cs.len() <= self.fun_certs().len()
    {
        let mut out: Vec<&FunCertEntry> = Vec::new();
        let mut i: usize = 0usize;
        while i < self.fun_certs.len()
            invariant i <= self.fun_certs.len() && out.len() <= i
            decreases self.fun_certs.len() - i
        {
            if self.fun_certs[i].item_id == Option::Some(item) {
                out.push(&self.fun_certs[i]);
            }
            i += 1usize;
        }
        out
    }

    /// Read-only slice of all whole-program link certificates (`ProgCertEntry`).
    pub fn prog_certs(&self) -> (ps: &[ProgCertEntry])
        ensures true
    {
        self.prog_certs.as_slice()
    }

    /// Looks up the whole-program `ProgCertEntry` for linked image `img`.
    pub fn prog_cert_for_image(&self, img: ImageHash) -> (p: Option<&ProgCertEntry>)
        ensures match p {
            Option::Some(v) => v.image_hash == img,
            Option::None => true,
        }
    {
        let mut i: usize = 0usize;
        while i < self.prog_certs.len()
            invariant i <= self.prog_certs.len()
            decreases self.prog_certs.len() - i
        {
            if self.prog_certs[i].image_hash == img {
                return Option::Some(&self.prog_certs[i]);
            }
            i += 1usize;
        }
        Option::None
    }

    /// Read-only slice of every pass dropped under `on_uncertified = "drop-pass"`.
    pub fn dropped_passes(&self) -> (ds: &[DroppedPassRecord])
        ensures true
    {
        self.dropped_passes.as_slice()
    }

    /// Count of dropped optimization passes (`dropped_passes = 0` metric in `tl.toml` `[ratchets]`).
    pub fn dropped_pass_count(&self) -> (n: u64)
        ensures (n as Nat) == self.dropped_passes().view().len()
    {
        self.dropped_passes.len() as u64
    }

    /// Read-only slice of functions lacking a complete certified compilation chain (visibility).
    pub fn uncertified_funs(&self) -> (fs: &[FunId])
        ensures true
    {
        self.uncertified_funs.as_slice()
    }

    /// Count of functions missing at least one required certificate in the compilation chain.
    pub fn uncertified_fun_count(&self) -> (n: u64)
        ensures (n as Nat) == self.uncertified_funs().view().len()
    {
        self.uncertified_funs.len() as u64
    }

    /// Whether every certificate for `fun_id` has an eligible receipt in `receipts` for `gate`.
    pub fn fun_satisfies_gate(&self, fun_id: FunId, gate: GateKind, receipts: &ReceiptView) -> (ok: bool)
        ensures (gate == GateKind::Release) ==> !ok
    {
        if gate == GateKind::Release {
            return false;
        }
        let mut u: usize = 0usize;
        while u < self.uncertified_funs.len()
            invariant u <= self.uncertified_funs.len()
            decreases self.uncertified_funs.len() - u
        {
            if self.uncertified_funs[u] == fun_id {
                return false;
            }
            u += 1usize;
        }
        let mut found_any: bool = false;
        let mut i: usize = 0usize;
        while i < self.fun_certs.len()
            invariant i <= self.fun_certs.len()
            decreases self.fun_certs.len() - i
        {
            let c = &self.fun_certs[i];
            if c.fun_id == fun_id {
                found_any = true;
                if !receipts.satisfies_cached_gate(c.receipt_key, gate) {
                    return false;
                }
            }
            i += 1usize;
        }
        found_any
    }

    /// Joins `fun_id`'s certificate entries with `receipts` to build a sorted `CertChainReport`
    /// rendered by `tlc show --cert`.
    pub fn to_cert_chain_report(
        &self,
        fun_id: FunId,
        target_path: &str,
        receipts: &ReceiptView,
    ) -> (rep: CertChainReport) with Alloc + Steps
        ensures rep.fun_id == Option::Some(fun_id)
    {
        let mut steps: Vec<CertChainStep> = Vec::new();
        let mut fn_cert_digests: Vec<Digest> = Vec::new();
        let mut all_fresh_accepted: bool = true;
        let mut release_complete: bool = true;
        let mut i: usize = 0usize;
        while i < self.fun_certs.len()
            invariant i <= self.fun_certs.len()
            decreases self.fun_certs.len() - i
        {
            Steps::tick(1u64);
            let c = &self.fun_certs[i];
            if c.fun_id == fun_id {
                fn_cert_digests.push(c.cert_key_digest.copy());
                let (step, fresh_ok, rel_ok) = build_chain_step_from_receipt(
                    c.stage_label.clone(),
                    c.cert_key_digest.copy(),
                    c.stmt_digest.copy(),
                    c.receipt_key,
                    receipts,
                );
                if !fresh_ok {
                    all_fresh_accepted = false;
                }
                if !rel_ok {
                    release_complete = false;
                }
                steps.push(step);
            }
            i += 1usize;
        }
        let mut image_hash: Option<ImageHash> = Option::None;
        let mut p_idx: usize = 0usize;
        while p_idx < self.prog_certs.len()
            invariant p_idx <= self.prog_certs.len()
            decreases self.prog_certs.len() - p_idx
        {
            Steps::tick(1u64);
            let p = &self.prog_certs[p_idx];
            let mut linked_here: bool = false;
            let mut k: usize = 0usize;
            while k < fn_cert_digests.len()
                invariant k <= fn_cert_digests.len()
                decreases fn_cert_digests.len() - k
            {
                if contains_digest(p.cert_keys.as_slice(), fn_cert_digests[k]) {
                    linked_here = true;
                    break;
                }
                k += 1usize;
            }
            if linked_here {
                image_hash = Option::Some(p.image_hash);
                let (link_step, link_fresh, link_rel) = build_chain_step_from_receipt(
                    String::from_str(CertStageKind::LinkCheck.as_str()),
                    p.image_hash.0.copy(),
                    p.link_thm_digest.copy(),
                    p.link_receipt_key,
                    receipts,
                );
                let (data_step, data_fresh, data_rel) = build_chain_step_from_receipt(
                    String::from_str(CertStageKind::DataCheck.as_str()),
                    p.image_hash.0.copy(),
                    p.link_thm_digest.copy(),
                    p.data_receipt_key,
                    receipts,
                );
                if !link_fresh || !data_fresh || !p.check_exe_verified {
                    all_fresh_accepted = false;
                }
                if !link_rel || !data_rel || !p.check_exe_verified {
                    release_complete = false;
                }
                steps.push(link_step);
                steps.push(data_step);
                break;
            }
            p_idx += 1usize;
        }
        if steps.len() == 0usize {
            all_fresh_accepted = false;
            release_complete = false;
        }
        CertChainReport {
            target_path: String::from_str(target_path),
            fun_id: Option::Some(fun_id),
            image_hash,
            steps,
            all_fresh_accepted,
            release_complete,
        }
    }

    /// Builds a stable read-only `CertView` from persisted store certificate records, linked
    /// program certificates, dropped-pass records, and uncertified function IDs.
    pub fn from_store_certs(
        fun_records: &[(ObjectKey, FunId, Option<ItemId>, CertStageKind, String, CertificateRecord)],
        prog_records: &[(ProgCertRecord, ObjectKey, ObjectKey, bool)],
        dropped_passes: Vec<DroppedPassRecord>,
        uncertified_funs: Vec<FunId>,
    ) -> (view: CertView) with Alloc + Steps
        ensures view.stability_tier().is_stable()
        ensures view.version() == CERT_VIEW_VERSION
        ensures cert_entries_keys_valid_spec(view.fun_certs().view())
        ensures non_inst_certs_no_inlined_callees_spec(view.fun_certs().view())
    {
        let mut fun_certs: Vec<FunCertEntry> = Vec::new();
        let mut i: usize = 0usize;
        while i < fun_records.len()
            invariant i <= fun_records.len()
            invariant cert_entries_keys_valid_spec(fun_certs.view())
            invariant non_inst_certs_no_inlined_callees_spec(fun_certs.view())
            decreases fun_records.len() - i
        {
            Steps::tick(1u64);
            let row = &fun_records[i];
            let obj_key = row.0;
            let fun_id = row.1;
            let item_id = row.2;
            let stage = row.3;
            let stage_label = &row.4;
            let cert_rec = &row.5;
            if obj_key.kind == ObjectKind::Certificate
                && cert_rec.receipt_key.kind == ObjectKind::Receipt
            {
                let keep_inlined = stage == CertStageKind::InstCheck;
                let cert_key = clone_cert_key_data(&cert_rec.cert_key, keep_inlined);
                let key_digest = cert_key_digest(&cert_key);
                let entry = FunCertEntry {
                    cert_object_key: obj_key,
                    fun_id,
                    item_id,
                    stage,
                    stage_label: stage_label.clone(),
                    cert_key,
                    cert_key_digest: key_digest,
                    stmt_digest: cert_rec.stmt_digest.copy(),
                    receipt_key: cert_rec.receipt_key,
                };
                fun_certs.push(entry);
            }
            i += 1usize;
        }
        // Sort deterministically by `(fun_id, stage)`.
        let n = fun_certs.len();
        let mut si: usize = 1usize;
        while si < n
            invariant fun_certs.len() == n
            invariant cert_entries_keys_valid_spec(fun_certs.view())
            invariant non_inst_certs_no_inlined_callees_spec(fun_certs.view())
            decreases n - si
        {
            let mut sj: usize = si;
            while sj > 0usize
                invariant sj <= si
                invariant fun_certs.len() == n
                invariant cert_entries_keys_valid_spec(fun_certs.view())
                invariant non_inst_certs_no_inlined_callees_spec(fun_certs.view())
                decreases sj
            {
                Steps::tick(1u64);
                if cmp_fun_cert_order(&fun_certs[sj - 1usize], &fun_certs[sj]) == Ordering::Greater {
                    fun_certs.swap(sj - 1usize, sj);
                    sj -= 1usize;
                } else {
                    break;
                }
            }
            si += 1usize;
        }
        let mut prog_certs: Vec<ProgCertEntry> = Vec::with_capacity(prog_records.len());
        let mut p_idx: usize = 0usize;
        while p_idx < prog_records.len()
            invariant p_idx <= prog_records.len()
            decreases prog_records.len() - p_idx
        {
            Steps::tick(1u64);
            let prow = &prog_records[p_idx];
            let prec = &prow.0;
            let link_rk = prow.1;
            let data_rk = prow.2;
            let check_exe_verified = prow.3;
            prog_certs.push(ProgCertEntry {
                image_hash: ImageHash(prec.image_hash.copy()),
                link_thm_digest: prec.link_thm_digest.copy(),
                cert_keys: clone_digests(prec.cert_keys.as_slice()),
                link_receipt_key: link_rk,
                data_receipt_key: data_rk,
                check_exe_verified,
            });
            p_idx += 1usize;
        }
        CertView {
            version: CERT_VIEW_VERSION,
            fun_certs,
            prog_certs,
            dropped_passes,
            uncertified_funs,
        }
    }
}

// ---- Structural Laws --------------------------------------------------------------------------------

/// `CertView` always advertises the stable, versioned tier.
#[simp]
pub law cert_view_is_stable(v: &CertView)
    ensures v.stability_tier().is_stable()
    by crush([CertView::stability_tier::ensures(v)]);

/// Every `CertStageKind` is classified as either per-function or whole-program, never both.
#[simp]
pub law cert_stage_per_fun_whole_prog_disjoint(k: CertStageKind)
    ensures k.is_per_function() != k.is_whole_program()
    by crush([CertStageKind::is_per_function, CertStageKind::is_whole_program]);

/// Every `CertStageKind` prints as a non-empty canonical stage label.
#[simp]
pub law cert_stage_str_nonempty(k: CertStageKind)
    ensures !k.as_str().is_empty()
    by crush([CertStageKind::as_str]);
