//! Stable, versioned read-only view of external checker verification receipts and eviction events
//! (`tools/query/receipts.tl`).
//!
//! Part of the L9 `[api]` `tools/query` crate:
//! - Exposes every persisted `ObjectKind::Receipt` with its exact checker identity (`LeanGen`,
//!   `LeanGenRef`, `TlReplay`, `Nanoda`), binary SHA-256, strict policy digest,
//!   starting and written environment image hashes, closure / read-set hit
//!   metadata, structured-name axiom footprint, deterministic `enter` steps, and `WIFEXITED`-first
//!   `SupervisedExitClass`.
//! - Enforces the gate matrix (`tcb/checker/identity.toml`) in its read-only predicates:
//!   - `GateKind::Release` NEVER accepts any cached receipt;
//!   - `GateKind::PerCommit` and `GateKind::Nightly` accept `CheckMode::FreshProcess` receipts only
//!     (never `ResidentServer` or `InProcessDev`);
//!   - `GateKind::EditLoop` accepts `FreshProcess` and `ResidentServer`, never `InProcessDev`.
//! - Projects receipt records to exact `LeafCheckerStatus` tokens (`"learn-lean"`,
//!   `"learn-lean, resident"`, `"lean"`, `"nanoda"`, `"release"` — never a bare `"verified"`).

use compiler::driver::leaves::LeafCheckerStatus;
use compiler::query::hir::{StabilityTier, ViewVersion};
use door::types::Digest;
use export::prelude::StructuredName;
use kernel::receipts::{
    CheckMode, GateKind, STRICT_POLICY_ID, SupervisedExitClass, exit_class_is_accepted,
    receipt_satisfies_gate,
};
use lang::bool::bool;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u8, u16, u64, usize};
use lang::option::Option;
use lang::ordering::Ordering;
use lang::seq::Seq;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::effect::Steps;
use std::tools::store::{ObjectKey, ObjectKind};
use store::receipts::{EvictionReport, ReceiptMatchStage};
use store::schema::ReceiptRecord;
use tactics_api::attrs::simp;
use tcb::checker::supervisor::CheckerKind;
use tcb::spec::prims::Digest256;

// ---- Stable Schema Version --------------------------------------------------------------------------

/// Current stable schema version of `ReceiptView` (`1.0`).
pub const RECEIPT_VIEW_VERSION: ViewVersion = ViewVersion { major: 1u16, minor: 0u16 };

// ---- Structured-Name Strict Two-Axiom Ghost Predicate -----------------------------------------------

/// Ghost predicate: every structured axiom name in `axioms` lies inside the strict two-axiom
/// budget `{["propext"], ["Quot", "sound"]}` (`export::prelude::StructuredName::is_allowed_axiom`).
pub open(pub) ghost fn axiom_footprint_strict_spec(axioms: Seq<StructuredName>) -> Prop {
    forall i: Nat {
        i < axioms.len() ==> axioms.index_at(i).is_allowed_axiom()
    }
}

// ---- Read-Only Receipt, Eviction & Coverage Records -------------------------------------------------

/// Read-only view of one persisted checker verification receipt (`ObjectKind::Receipt`).
pub struct ReceiptEntry {
    /// Content-addressed store key (`receipt_key.kind == ObjectKind::Receipt`).
    pub receipt_key: ObjectKey,
    /// Unit key (`DeclHash` or unit-stream BLAKE3 digest) vouched for by this receipt.
    pub unit_key: Digest,
    /// Transitive closure digest recorded when this receipt was produced.
    pub unit_closure_hash: Digest,
    /// Which pinned external checker produced this receipt (`LeanGen`, `LeanGenRef`, `TlReplay`, `Nanoda`).
    pub checker_kind: CheckerKind,
    /// Pinned checker identity label (e.g. `"learn-lean-gen-15ca658"`, `"tl-replay-4.35.0"`).
    pub checker_id: String,
    /// On-disk SHA-256 of the executed checker binary.
    pub binary_sha256: Digest256,
    /// Policy identifier string (must match `STRICT_POLICY_ID` for valid receipts).
    pub policy_id: String,
    /// SHA-256 of `tcb/checker/policy.toml`.
    pub policy_hash: Digest256,
    /// Pinned Lean 4.35.0 `Init` base image SHA-256.
    pub base_image_hash: Digest256,
    /// Starting environment image SHA-256 (`Option::None` for cold single-process runs).
    pub start_image_hash: Option<Digest256>,
    /// Written environment image SHA-256 (`Option::Some` when the run persisted an image).
    pub end_image_hash: Option<Digest256>,
    /// Execution mode (`FreshProcess`, `ResidentServer`, or `InProcessDev`).
    pub mode: CheckMode,
    /// Matching stage under which this receipt can be reused (`ClosureHash` or `ReadSet`).
    pub match_stage: ReceiptMatchStage,
    /// Supervised exit classification decoded `WIFEXITED`-first (`tcb/checker/supervisor.tl`).
    pub exit_class: SupervisedExitClass,
    /// Total declarations verified by the checker (`--stats` count).
    pub verified_declarations: u64,
    /// Count of unsafe or partial declarations observed (must be `0` for valid acceptance).
    pub unsafe_or_partial_observed: u64,
    /// Total deterministic normalizer `enter` steps summed across all declarations in the receipt.
    pub total_enter_steps: u64,
    /// Number of read-set entries logged across all declarations.
    pub read_set_entries: usize,
    /// Number of fired name-keyed reduction rules logged across all declarations.
    pub fired_rule_count: usize,
    /// Wall-clock duration in milliseconds (advisory telemetry only; never gates budgets).
    pub wall_elapsed_ms: u64,
    /// Union of transitive structured-name axiom footprints across all declarations.
    pub axiom_footprint: Vec<StructuredName>,
}

impl Drop for ReceiptEntry {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ReceiptEntry {
            receipt_key: _,
            unit_key: _,
            unit_closure_hash: _,
            checker_kind: _,
            checker_id,
            binary_sha256: _,
            policy_id,
            policy_hash: _,
            base_image_hash: _,
            start_image_hash: _,
            end_image_hash: _,
            mode: _,
            match_stage: _,
            exit_class: _,
            verified_declarations: _,
            unsafe_or_partial_observed: _,
            total_enter_steps: _,
            read_set_entries: _,
            fired_rule_count: _,
            wall_elapsed_ms: _,
            axiom_footprint,
        } = self;
        let _ = (checker_id, policy_id, axiom_footprint);
    }
}

impl ReceiptEntry {
    /// Whether this receipt recorded a clean supervised acceptance with zero unsafe/partial decls.
    pub open(pub) fn is_clean_accept(&self) -> (ok: bool)
        ensures ok <==> (exit_class_is_accepted(&self.exit_class)
            && self.unsafe_or_partial_observed == 0u64
            && self.verified_declarations > 0u64)
    {
        exit_class_is_accepted(&self.exit_class)
            && self.unsafe_or_partial_observed == 0u64
            && self.verified_declarations > 0u64
    }

    /// Whether this receipt was produced by a cold run starting from an empty environment
    /// (`start_image_hash.is_none()`, required for release single-process replays).
    pub open(pub) fn is_cold_run(&self) -> (cold: bool)
        ensures cold <==> self.start_image_hash.is_none()
    {
        self.start_image_hash.is_none()
    }

    /// Whether this receipt is eligible as a cached hit for `gate`.
    ///
    /// Always returns `false` for `GateKind::Release` (releases replay cold with zero cached
    /// receipts), for `ResidentServer` on `PerCommit`/`Nightly`, and for any non-clean run.
    pub open(pub) fn satisfies_cached_gate(&self, gate: GateKind) -> (ok: bool)
        ensures (gate == GateKind::Release) ==> !ok
        ensures (self.mode == CheckMode::ResidentServer && gate != GateKind::EditLoop) ==> !ok
        ensures !self.is_clean_accept() ==> !ok
        ensures ok <==> (self.is_clean_accept() && receipt_satisfies_gate(self.mode, gate))
    {
        self.is_clean_accept() && receipt_satisfies_gate(self.mode, gate)
    }

    /// Projects this receipt to its exact canonical `LeafCheckerStatus` (never `"verified"`).
    pub open(pub) fn to_leaf_status(&self) -> (st: LeafCheckerStatus)
        ensures !st.as_str().is_empty() && st.as_str() != "verified"
    {
        if self.unsafe_or_partial_observed != 0u64 {
            LeafCheckerStatus::Unproved
        } else {
            LeafCheckerStatus::from_receipt_meta(&self.checker_kind, self.mode, self.exit_class)
        }
    }
}

/// Read-only audit view of a transitive nightly-refusal eviction (`store::receipts::EvictionReport`).
pub struct EvictionEventView {
    /// Receipt key refused during nightly cross-checking.
    pub refused_receipt: ObjectKey,
    /// Number of downstream receipts transitively evicted because they started from tainted images.
    pub evicted_receipt_count: usize,
    /// Number of certificates evicted because they referenced an evicted receipt.
    pub evicted_cert_count: usize,
    /// Number of tainted environment images invalidated.
    pub tainted_image_count: usize,
    /// Bytes reclaimed on disk.
    pub freed_bytes: u64,
}

impl Copy for EvictionEventView {
    open(pub) fn copy(&self) -> (r: EvictionEventView)
        ensures r == *self
    {
        EvictionEventView {
            refused_receipt: self.refused_receipt,
            evicted_receipt_count: self.evicted_receipt_count,
            evicted_cert_count: self.evicted_cert_count,
            tainted_image_count: self.tainted_image_count,
            freed_bytes: self.freed_bytes,
        }
    }
}

impl Clone for EvictionEventView {
    open(pub) fn clone(&self) -> (c: EvictionEventView)
        ensures c == *self
    {
        self.copy()
    }
}

/// Aggregate checker receipt coverage counters across a build.
pub struct CheckerCoverageSummary {
    /// Total receipts in this view.
    pub total_receipts: usize,
    /// Clean fresh-process `learn-lean` (`LeanGen`) receipts.
    pub fresh_learn_lean: usize,
    /// Resident-server `learn-lean, resident` receipts (edit-loop only).
    pub resident_learn_lean: usize,
    /// Clean fresh-process `lean-gen-ref` reference-configuration receipts.
    pub fresh_learn_lean_ref: usize,
    /// Clean fresh-process Lean 4.35 `tl-replay` receipts.
    pub fresh_tl_replay: usize,
    /// Clean fresh-process `nanoda_bin --hard` receipts.
    pub fresh_nanoda: usize,
    /// Receipts with non-accepted exit classes or non-zero unsafe/partial counts.
    pub rejected_or_failed: usize,
}

impl Copy for CheckerCoverageSummary {
    open(pub) fn copy(&self) -> (r: CheckerCoverageSummary)
        ensures r == *self
    {
        CheckerCoverageSummary {
            total_receipts: self.total_receipts,
            fresh_learn_lean: self.fresh_learn_lean,
            resident_learn_lean: self.resident_learn_lean,
            fresh_learn_lean_ref: self.fresh_learn_lean_ref,
            fresh_tl_replay: self.fresh_tl_replay,
            fresh_nanoda: self.fresh_nanoda,
            rejected_or_failed: self.rejected_or_failed,
        }
    }
}

impl Clone for CheckerCoverageSummary {
    open(pub) fn clone(&self) -> (c: CheckerCoverageSummary)
        ensures c == *self
    {
        self.copy()
    }
}

// ---- Ghost Specifications ---------------------------------------------------------------------------

/// Ghost predicate: every `ReceiptEntry` in `entries` carries an `ObjectKind::Receipt` store key.
pub open(pub) ghost fn receipt_entries_kind_valid_spec(entries: Seq<ReceiptEntry>) -> Prop {
    forall i: Nat {
        i < entries.len() ==> entries.index_at(i).receipt_key.kind == ObjectKind::Receipt
    }
}

/// Ghost predicate: every cleanly accepted receipt in `entries` records `STRICT_POLICY_ID`,
/// zero unsafe/partial declarations, and a strict two-axiom structured-name footprint.
pub open(pub) ghost fn accepted_receipts_strict_policy_spec(entries: Seq<ReceiptEntry>) -> Prop {
    forall i: Nat {
        (i < entries.len() && entries.index_at(i).is_clean_accept())
            ==> (entries.index_at(i).policy_id.view() == STRICT_POLICY_ID.view()
                && entries.index_at(i).unsafe_or_partial_observed == 0u64
                && axiom_footprint_strict_spec(entries.index_at(i).axiom_footprint.view()))
    }
}

// ---- Private Helpers for Copying L0 Types & Deterministic Ordering ----------------------------------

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

fn copy_digest256(d: &Digest256) -> (out: Digest256)
    ensures out == *d
{
    Digest256 { w0: d.w0, w1: d.w1, w2: d.w2, w3: d.w3 }
}

fn copy_opt_digest256(opt: &Option<Digest256>) -> (out: Option<Digest256>)
    ensures out == *opt
{
    match opt {
        Option::Some(d) => Option::Some(copy_digest256(d)),
        Option::None => Option::None,
    }
}

fn cmp_bytes_lex(a: &[u8], b: &[u8]) -> Ordering {
    let min_len = if a.len() < b.len() { a.len() } else { b.len() };
    let mut i: usize = 0usize;
    while i < min_len
        invariant i <= min_len
        decreases min_len - i
    {
        if a[i] < b[i] {
            return Ordering::Less;
        }
        if a[i] > b[i] {
            return Ordering::Greater;
        }
        i += 1usize;
    }
    if a.len() < b.len() {
        Ordering::Less
    } else if a.len() > b.len() {
        Ordering::Greater
    } else {
        Ordering::Equal
    }
}

fn cmp_receipt_entry_order(a: &ReceiptEntry, b: &ReceiptEntry) -> Ordering {
    match a.unit_key.cmp(&b.unit_key) {
        Ordering::Equal => cmp_bytes_lex(a.checker_id.as_bytes(), b.checker_id.as_bytes()),
        non_eq => non_eq,
    }
}

fn contains_structured_name(xs: &[StructuredName], target: &StructuredName) -> bool {
    let mut i: usize = 0usize;
    while i < xs.len()
        invariant i <= xs.len()
        decreases xs.len() - i
    {
        if xs[i].eq(target) {
            return true;
        }
        i += 1usize;
    }
    false
}

// ---- `ReceiptView` (Stable, Versioned Read-Only Receipt Facade) -------------------------------------

/// Stable, versioned read-only view of checker verification receipts and eviction history.
pub struct ReceiptView {
    version: ViewVersion,
    receipts: Vec<ReceiptEntry>,
    evictions: Vec<EvictionEventView>,
}

impl Drop for ReceiptView {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ReceiptView { version: _, receipts, evictions } = self;
        let _ = (receipts, evictions);
    }
}

impl ReceiptView {
    /// Constructs an empty `ReceiptView` at `RECEIPT_VIEW_VERSION`.
    pub fn empty() -> (v: ReceiptView)
        ensures v.stability_tier().is_stable()
            && v.version() == RECEIPT_VIEW_VERSION
            && v.all_receipts().len() == 0usize
    {
        ReceiptView {
            version: RECEIPT_VIEW_VERSION,
            receipts: Vec::new(),
            evictions: Vec::new(),
        }
    }

    /// Stability tier of `ReceiptView` (always `StabilityTier::StableVersioned`).
    pub fn stability_tier(&self) -> (tier: StabilityTier)
        ensures tier.is_stable() && tier.version() == self.version()
    {
        StabilityTier::StableVersioned { version: self.version }
    }

    /// Schema version of this `ReceiptView` instance (currently `RECEIPT_VIEW_VERSION`).
    pub fn version(&self) -> (v: ViewVersion)
        ensures true
    {
        self.version
    }

    /// Read-only slice of all persisted checker receipts in deterministic `(unit_key, checker_id)` order.
    pub fn all_receipts(&self) -> (xs: &[ReceiptEntry])
        ensures true
    {
        self.receipts.as_slice()
    }

    /// Looks up a receipt by its content-addressed `ObjectKey`.
    pub fn get(&self, key: ObjectKey) -> (r: Option<&ReceiptEntry>)
        ensures match r {
            Option::Some(v) => v.receipt_key == key,
            Option::None => true,
        }
    {
        let mut i: usize = 0usize;
        while i < self.receipts.len()
            invariant i <= self.receipts.len()
            decreases self.receipts.len() - i
        {
            if self.receipts[i].receipt_key == key {
                return Option::Some(&self.receipts[i]);
            }
            i += 1usize;
        }
        Option::None
    }

    /// Collects all receipts vouching for `unit_key` (across all checkers and modes).
    pub fn receipts_for_unit(&self, unit_key: Digest) -> (xs: Vec<&ReceiptEntry>) with Alloc
        ensures xs.len() <= self.all_receipts().len()
    {
        let mut out: Vec<&ReceiptEntry> = Vec::new();
        let mut i: usize = 0usize;
        while i < self.receipts.len()
            invariant i <= self.receipts.len() && out.len() <= i
            decreases self.receipts.len() - i
        {
            if self.receipts[i].unit_key == unit_key {
                out.push(&self.receipts[i]);
            }
            i += 1usize;
        }
        out
    }

    /// Whether receipt `key` exists and satisfies cached-hit eligibility for `gate`.
    pub fn satisfies_cached_gate(&self, key: ObjectKey, gate: GateKind) -> (ok: bool)
        ensures (gate == GateKind::Release) ==> !ok
    {
        if gate == GateKind::Release {
            return false;
        }
        match self.get(key) {
            Option::Some(entry) => entry.satisfies_cached_gate(gate),
            Option::None => false,
        }
    }

    /// Whether `unit_key` has cold single-process clean accepts from all three release checkers
    /// (`LeanGen`, `TlReplay`, and `Nanoda`).
    pub fn has_three_checker_release(&self, unit_key: Digest) -> (complete: bool)
        ensures true
    {
        let mut has_lean_gen: bool = false;
        let mut has_tl_replay: bool = false;
        let mut has_nanoda: bool = false;
        let mut i: usize = 0usize;
        while i < self.receipts.len()
            invariant i <= self.receipts.len()
            decreases self.receipts.len() - i
        {
            let e = &self.receipts[i];
            if e.unit_key == unit_key
                && e.is_clean_accept()
                && e.is_cold_run()
                && e.mode == CheckMode::FreshProcess
            {
                match &e.checker_kind {
                    CheckerKind::LeanGen => {
                        has_lean_gen = true;
                    }
                    CheckerKind::TlReplay => {
                        has_tl_replay = true;
                    }
                    CheckerKind::Nanoda => {
                        has_nanoda = true;
                    }
                    CheckerKind::LeanGenRef => {}
                }
            }
            i += 1usize;
        }
        has_lean_gen && has_tl_replay && has_nanoda
    }

    /// Computes the highest-rank canonical `LeafCheckerStatus` vouched for `unit_key` across all
    /// receipts (returns `LeafCheckerStatus::Release` iff `has_three_checker_release(unit_key)`).
    pub fn best_status_for_unit(&self, unit_key: Digest) -> (st: LeafCheckerStatus)
        ensures !st.as_str().is_empty() && st.as_str() != "verified"
    {
        if self.has_three_checker_release(unit_key) {
            return LeafCheckerStatus::Release;
        }
        let mut best: LeafCheckerStatus = LeafCheckerStatus::Open;
        let mut i: usize = 0usize;
        while i < self.receipts.len()
            invariant i <= self.receipts.len()
            decreases self.receipts.len() - i
        {
            let e = &self.receipts[i];
            if e.unit_key == unit_key {
                let cand = e.to_leaf_status();
                if cand.rank() > best.rank() {
                    best = cand;
                }
            }
            i += 1usize;
        }
        best
    }

    /// Read-only slice of all nightly-refusal eviction events recorded in this session.
    pub fn evictions(&self) -> (xs: &[EvictionEventView])
        ensures true
    {
        self.evictions.as_slice()
    }

    /// Computes aggregate checker coverage counters across all receipts in `self`.
    pub fn coverage_summary(&self) -> (sum: CheckerCoverageSummary)
        ensures sum.total_receipts == self.all_receipts().len()
    {
        let mut fresh_learn_lean: usize = 0usize;
        let mut resident_learn_lean: usize = 0usize;
        let mut fresh_learn_lean_ref: usize = 0usize;
        let mut fresh_tl_replay: usize = 0usize;
        let mut fresh_nanoda: usize = 0usize;
        let mut rejected_or_failed: usize = 0usize;
        let mut i: usize = 0usize;
        while i < self.receipts.len()
            invariant i <= self.receipts.len()
            decreases self.receipts.len() - i
        {
            let e = &self.receipts[i];
            if !e.is_clean_accept() {
                rejected_or_failed += 1usize;
            } else {
                match e.mode {
                    CheckMode::ResidentServer => {
                        resident_learn_lean += 1usize;
                    }
                    CheckMode::FreshProcess => match &e.checker_kind {
                        CheckerKind::LeanGen => {
                            fresh_learn_lean += 1usize;
                        }
                        CheckerKind::LeanGenRef => {
                            fresh_learn_lean_ref += 1usize;
                        }
                        CheckerKind::TlReplay => {
                            fresh_tl_replay += 1usize;
                        }
                        CheckerKind::Nanoda => {
                            fresh_nanoda += 1usize;
                        }
                    },
                    CheckMode::InProcessDev => {}
                }
            }
            i += 1usize;
        }
        CheckerCoverageSummary {
            total_receipts: self.receipts.len(),
            fresh_learn_lean,
            resident_learn_lean,
            fresh_learn_lean_ref,
            fresh_tl_replay,
            fresh_nanoda,
            rejected_or_failed,
        }
    }

    /// Builds a stable read-only `ReceiptView` from persisted `ReceiptRecord`s and eviction reports.
    pub fn from_store_receipts(
        records: &[(ObjectKey, ReceiptRecord, ReceiptMatchStage)],
        evictions: &[EvictionReport],
    ) -> (view: ReceiptView) with Alloc + Steps
        ensures view.stability_tier().is_stable()
        ensures view.version() == RECEIPT_VIEW_VERSION
        ensures receipt_entries_kind_valid_spec(view.all_receipts().view())
        ensures accepted_receipts_strict_policy_spec(view.all_receipts().view())
    {
        let mut receipts: Vec<ReceiptEntry> = Vec::new();
        let mut i: usize = 0usize;
        while i < records.len()
            invariant i <= records.len()
            invariant receipt_entries_kind_valid_spec(receipts.view())
            invariant accepted_receipts_strict_policy_spec(receipts.view())
            decreases records.len() - i
        {
            Steps::tick(1u64);
            let row = &records[i];
            let key = &row.0;
            let rec = &row.1;
            let stage = row.2;
            if key.kind == ObjectKind::Receipt {
                let mut total_enter_steps: u64 = 0u64;
                let mut read_set_entries: usize = 0usize;
                let mut fired_rule_count: usize = 0usize;
                let mut axiom_footprint: Vec<StructuredName> = Vec::new();
                let mut axioms_strict: bool = true;
                let mut d_idx: usize = 0usize;
                while d_idx < rec.receipt.decls.len()
                    invariant d_idx <= rec.receipt.decls.len()
                    invariant axioms_strict ==> axiom_footprint_strict_spec(axiom_footprint.view())
                    decreases rec.receipt.decls.len() - d_idx
                {
                    Steps::tick(1u64);
                    let decl = &rec.receipt.decls[d_idx];
                    total_enter_steps = total_enter_steps.saturating_add(decl.enter_steps);
                    read_set_entries = read_set_entries.saturating_add(decl.read_set.len());
                    fired_rule_count = fired_rule_count.saturating_add(decl.fired_rules.len());
                    let mut a_idx: usize = 0usize;
                    while a_idx < decl.axioms.len()
                        invariant a_idx <= decl.axioms.len()
                        invariant axioms_strict ==> axiom_footprint_strict_spec(axiom_footprint.view())
                        decreases decl.axioms.len() - a_idx
                    {
                        let ax = &decl.axioms[a_idx];
                        if !ax.is_allowed_axiom() {
                            axioms_strict = false;
                        }
                        if !contains_structured_name(axiom_footprint.as_slice(), ax) {
                            axiom_footprint.push(ax.clone());
                        }
                        a_idx += 1usize;
                    }
                    d_idx += 1usize;
                }
                let policy_matches = rec.receipt.header.policy_id.as_str() == STRICT_POLICY_ID;
                let mut exit_class = rec.receipt.verdict.exit_class.copy();
                if exit_class_is_accepted(&exit_class)
                    && rec.receipt.verdict.unsafe_or_partial_observed == 0u64
                    && rec.receipt.verdict.verified_declarations > 0u64
                    && (!policy_matches || !axioms_strict)
                {
                    exit_class = SupervisedExitClass::Refused { exit_code: 1u8 };
                }
                let entry = ReceiptEntry {
                    receipt_key: key.copy(),
                    unit_key: rec.cache_key.unit_key.copy(),
                    unit_closure_hash: rec.unit_closure_hash.copy(),
                    checker_kind: copy_checker_kind(&rec.receipt.header.checker_kind),
                    checker_id: rec.receipt.header.checker_id.clone(),
                    binary_sha256: copy_digest256(&rec.receipt.header.binary_sha256),
                    policy_id: rec.receipt.header.policy_id.clone(),
                    policy_hash: copy_digest256(&rec.receipt.header.policy_hash),
                    base_image_hash: copy_digest256(&rec.receipt.header.base_image_hash),
                    start_image_hash: copy_opt_digest256(&rec.receipt.header.start_image_hash),
                    end_image_hash: copy_opt_digest256(&rec.receipt.header.end_image_hash),
                    mode: rec.receipt.header.mode.copy(),
                    match_stage: stage.copy(),
                    exit_class,
                    verified_declarations: rec.receipt.verdict.verified_declarations,
                    unsafe_or_partial_observed: rec.receipt.verdict.unsafe_or_partial_observed,
                    total_enter_steps,
                    read_set_entries,
                    fired_rule_count,
                    wall_elapsed_ms: rec.receipt.verdict.wall_elapsed_ms,
                    axiom_footprint,
                };
                receipts.push(entry);
            }
            i += 1usize;
        }
        // Sort deterministically by `(unit_key, checker_id)`.
        let n = receipts.len();
        let mut si: usize = 1usize;
        while si < n
            invariant receipts.len() == n
            invariant receipt_entries_kind_valid_spec(receipts.view())
            invariant accepted_receipts_strict_policy_spec(receipts.view())
            decreases n - si
        {
            let mut sj: usize = si;
            while sj > 0usize
                invariant sj <= si
                invariant receipts.len() == n
                invariant receipt_entries_kind_valid_spec(receipts.view())
                invariant accepted_receipts_strict_policy_spec(receipts.view())
                decreases sj
            {
                Steps::tick(1u64);
                if cmp_receipt_entry_order(&receipts[sj - 1usize], &receipts[sj]) == Ordering::Greater {
                    receipts.swap(sj - 1usize, sj);
                    sj -= 1usize;
                } else {
                    break;
                }
            }
            si += 1usize;
        }
        let mut ev_views: Vec<EvictionEventView> = Vec::with_capacity(evictions.len());
        let mut e_idx: usize = 0usize;
        while e_idx < evictions.len()
            invariant e_idx <= evictions.len()
            decreases evictions.len() - e_idx
        {
            Steps::tick(1u64);
            let ev = &evictions[e_idx];
            ev_views.push(EvictionEventView {
                refused_receipt: ev.refused_receipt.copy(),
                evicted_receipt_count: ev.evicted_receipts.len(),
                evicted_cert_count: ev.evicted_certificates.len(),
                tainted_image_count: ev.tainted_images.len(),
                freed_bytes: ev.freed_bytes,
            });
            e_idx += 1usize;
        }
        ReceiptView {
            version: RECEIPT_VIEW_VERSION,
            receipts,
            evictions: ev_views,
        }
    }
}

// ---- Structural Laws --------------------------------------------------------------------------------

/// `ReceiptView` always advertises the stable, versioned tier.
#[simp]
pub law receipt_view_is_stable(v: &ReceiptView)
    ensures v.stability_tier().is_stable()
    by crush([ReceiptView::stability_tier::ensures(v)]);

/// No cached receipt ever satisfies `GateKind::Release`.
#[simp]
pub law release_gate_never_accepts_cached_receipt(e: &ReceiptEntry)
    ensures !e.satisfies_cached_gate(GateKind::Release)
    by crush([ReceiptEntry::satisfies_cached_gate, receipt_satisfies_gate]);

/// Resident-server receipts (`"learn-lean, resident"`) never satisfy `PerCommit` or `Nightly` gates.
#[simp]
pub law resident_receipt_never_counted_gate(e: &ReceiptEntry)
    requires e.mode == CheckMode::ResidentServer
    ensures !e.satisfies_cached_gate(GateKind::PerCommit)
        && !e.satisfies_cached_gate(GateKind::Nightly)
    by crush([ReceiptEntry::satisfies_cached_gate, receipt_satisfies_gate]);

/// A receipt observing any unsafe or partial declaration is never a clean accept.
#[simp]
pub law unsafe_decl_refuses_clean_accept(e: &ReceiptEntry)
    requires e.unsafe_or_partial_observed > 0u64
    ensures !e.is_clean_accept()
    by crush([ReceiptEntry::is_clean_accept]);
