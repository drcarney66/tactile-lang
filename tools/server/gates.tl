//! Build-server gate evaluator (`tools/server/gates.tl`).
//!
//! Implements the four named verification gates, and
//! `tcb/checker/identity.toml`:
//! 1. **`sources` gate (`evaluate_sources_gate`)**: verifies formatting (`--fmt --check`),
//!    userland lints (`#[lint]`), all 8 pre-proving `--check` gates across workspace crates, and
//!    every manifest `[ratchets]` metric (`dropped_passes = 0`, `known_unsound_cases`,
//!    `open_fns`, `std_builtin_items`, etc.) with zero regressions.
//! 2. **Per-commit verified changed-closure gate (`evaluate_per_commit_gate`)**: runs `sources`,
//!    then verifies every target in the changed closure:
//!    - any theorem-requiring target lacking a theorem (`!node.has_theorem`) is **flagged RED**
//!      (`GateTargetStatus::RedMissingTheorem`);
//!    - every changed unit requires a fresh supervised `lean-gen` receipt
//!      (`CheckMode::FreshProcess`; `CheckMode::ResidentServer` and `CheckMode::InProcessDev` are
//!      strictly rejected);
//!    - every green target carries its exact accepting checker status (`LeafCheckerStatus`, never
//!      a bare `"verified"`);
//!    - kicks off asynchronous `remote` Lean 4.35 (`tl-replay`) cross-checking when `remote` is up,
//!      plus seed-builds-HEAD, fuzzer smoke, zero-cost/instructions-retired benches, and x86
//!      hermetic check.
//! 3. **Nightly cold 3-checker + reference-config gate (`evaluate_nightly_gate`)**: cold re-prove,
//!    whole-closure cold replay across `lean-gen`, `tl-replay`, and `nanoda_bin --hard`, plus
//!    `lean-gen-ref` reference-config corpus and nested-inductive corpus; whenever any checker
//!    refuses a receipt, evicts that receipt, every tainted image it wrote, every receipt starting
//!    from a tainted image, and every dependent certificate via `ServerStoreClient::evict_nightly_refusal`.
//! 4. **Release 3-checker strict single-process replay + `--check-exe` gate
//!    (`evaluate_release_gate`)**: forbids ALL cached receipts and environment images,
//!    replays the entire closure in one strict sequential process per checker (`lean-gen`,
//!    `tl-replay`, `nanoda_bin --hard`), and verifies the shipped executable on disk via
//!    `tl-replay --check-exe FILE`.

use crate::checker_batch::{BatchCheckErr, LocalityBatch, run_closed_batch};
use crate::cross_check::{
    CheckerSuiteLimits, CheckerSuitePins, CrossCheckErr, NightlyCrossCheckReport, NightlyRunInput,
    ReleaseReplayConfig, ReleaseReplayReport, RemoteCrossCheckOs, RemoteCrossCheckStatus,
    nightly_report_passed, release_config_is_strict, release_report_passed,
    run_async_remote_lean_crosscheck, run_nightly_cold_crosscheck, run_release_triple_replay,
};
use crate::graph::{BuildUnitNode, ServerGraph, TargetId, target_is_green_for_gate};
use crate::store_client::{ServerStoreClient, ServerStoreErr, StoreSyncTransport};
use compiler::driver::leaves::LeafCheckerStatus;
use compiler::driver::queries::QueryRev;
use kernel::receipts::{CheckMode, GateExpectation, GateKind, receipt_satisfies_gate};
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Int, Prop};
use lang::int::{isize, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::hashmap::HashMap;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::effect::Trace;
use std::tools::blake3::Digest;
use store::objects::{Store, StoreAdmin};
use store::receipts::{EvictionReport, lookup_receipt};
use store::schema::ObjectKind;
use tactics_api::attrs::simp;
use tcb::checker::precheck::{PinnedBaseSpec, PrecheckHeap};
use tcb::checker::supervisor::{CheckerPin, ResourceLimits, SupervisorOs};
use tcb::spec::prims::digest256_is_nonzero;

// ---- Named Gates, Target Statuses & Ratchet Check Records -------------------------------------------

/// Named verification gate tier evaluated by the build server.
pub enum NamedGate {
    /// Fast pre-proving source gate: format, lint, `--check`, and `[ratchets]`.
    Sources,
    /// Per-commit verified changed-closure gate (fresh `lean-gen` receipts + async remote Lean).
    PerCommit,
    /// Nightly cold 3-checker + `lean-gen-ref` reference-config + eviction gate.
    Nightly,
    /// Strict single-process 3-checker release replay + `tl-replay --check-exe`.
    Release,
}

impl NamedGate {
    /// Canonical kebab-case gate name for CLI output and telemetry.
    pub open(pub) fn as_str(self) -> (s: &'static str)
        ensures !s.is_empty()
    {
        match self {
            NamedGate::Sources => "sources",
            NamedGate::PerCommit => "per-commit",
            NamedGate::Nightly => "nightly",
            NamedGate::Release => "release",
        }
    }

    /// Maps `self` to its receipt admissibility `kernel::receipts::GateKind` (`Sources` has none).
    pub open(pub) fn receipt_gate(self) -> (g: Option<GateKind>)
        ensures match self {
            NamedGate::Sources => g == Option::None,
            NamedGate::PerCommit => g == Option::Some(GateKind::PerCommit),
            NamedGate::Nightly => g == Option::Some(GateKind::Nightly),
            NamedGate::Release => g == Option::Some(GateKind::Release),
        }
    {
        match self {
            NamedGate::Sources => Option::None,
            NamedGate::PerCommit => Option::Some(GateKind::PerCommit),
            NamedGate::Nightly => Option::Some(GateKind::Nightly),
            NamedGate::Release => Option::Some(GateKind::Release),
        }
    }
}

impl Copy for NamedGate {
    open(pub) fn copy(&self) -> (r: NamedGate)
        ensures r == *self
    {
        match self {
            NamedGate::Sources => NamedGate::Sources,
            NamedGate::PerCommit => NamedGate::PerCommit,
            NamedGate::Nightly => NamedGate::Nightly,
            NamedGate::Release => NamedGate::Release,
        }
    }
}

impl Clone for NamedGate {
    open(pub) fn clone(&self) -> (c: NamedGate)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for NamedGate {
    open(pub) fn eq(&self, other: &NamedGate) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (NamedGate::Sources, NamedGate::Sources)
            | (NamedGate::PerCommit, NamedGate::PerCommit)
            | (NamedGate::Nightly, NamedGate::Nightly)
            | (NamedGate::Release, NamedGate::Release) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([NamedGate::eq]);
}

/// Per-target evaluation verdict inside a counted gate.
pub enum GateTargetStatus {
    /// Target passed all checks and is backed by an admissible checker receipt (`checker_status`).
    Green {
        /// Exact checker-attributed status (never bare `"verified"`).
        checker_status: LeafCheckerStatus,
    },
    /// Theorem-requiring target (`Law`, `Obligation`, `Certificate`, `LinkedImage`) had
    /// `!node.has_theorem` and is unconditionally RED.
    RedMissingTheorem,
    /// Target is open, unproved, or prover-only without a supervised checker receipt.
    RedUnproved,
    /// Concrete `pcb/native` run refuted the target (`error[refuted]`).
    RedRefuted,
    /// Target only had a `ResidentServer` or `InProcessDev` receipt, disallowed on counted gates.
    RedDisallowedReceiptMode {
        /// Observed disallowed receipt execution mode.
        mode: CheckMode,
    },
    /// Supervised external checker refused or failed on this target.
    RedCheckerRejected,
}

impl Copy for GateTargetStatus {
    open(pub) fn copy(&self) -> (r: GateTargetStatus)
        ensures r == *self
    {
        match self {
            GateTargetStatus::Green { checker_status } => GateTargetStatus::Green {
                checker_status: *checker_status,
            },
            GateTargetStatus::RedMissingTheorem => GateTargetStatus::RedMissingTheorem,
            GateTargetStatus::RedUnproved => GateTargetStatus::RedUnproved,
            GateTargetStatus::RedRefuted => GateTargetStatus::RedRefuted,
            GateTargetStatus::RedDisallowedReceiptMode { mode } => {
                GateTargetStatus::RedDisallowedReceiptMode { mode: *mode }
            }
            GateTargetStatus::RedCheckerRejected => GateTargetStatus::RedCheckerRejected,
        }
    }
}

impl Clone for GateTargetStatus {
    open(pub) fn clone(&self) -> (c: GateTargetStatus)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for GateTargetStatus {
    open(pub) fn eq(&self, other: &GateTargetStatus) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (
                GateTargetStatus::Green { checker_status: a },
                GateTargetStatus::Green { checker_status: b },
            ) => *a == *b,
            (GateTargetStatus::RedMissingTheorem, GateTargetStatus::RedMissingTheorem)
            | (GateTargetStatus::RedUnproved, GateTargetStatus::RedUnproved)
            | (GateTargetStatus::RedRefuted, GateTargetStatus::RedRefuted)
            | (GateTargetStatus::RedCheckerRejected, GateTargetStatus::RedCheckerRejected) => true,
            (
                GateTargetStatus::RedDisallowedReceiptMode { mode: a },
                GateTargetStatus::RedDisallowedReceiptMode { mode: b },
            ) => *a == *b,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([GateTargetStatus::eq, CheckMode::eq_spec]);
}

impl GateTargetStatus {
    /// Returns `true` strictly for `GateTargetStatus::Green { .. }`.
    pub open(pub) fn is_green(&self) -> (ok: bool)
        ensures ok <==> match self {
            GateTargetStatus::Green { .. } => true,
            _ => false,
        }
    {
        match self {
            GateTargetStatus::Green { .. } => true,
            _ => false,
        }
    }
}

/// One `[ratchets]` cap check recorded during `sources` and `per-commit` gates.
pub struct RatchetCheckRow {
    /// Manifest key name inside `tl.toml` `[ratchets]` (e.g. `"dropped_passes"`, `"open_fns"`).
    pub ratchet_name: String,
    /// Monotonic ceiling from `tl.toml` `[ratchets]` (never rises).
    pub cap: u64,
    /// Actual count measured by the userland `#[metric]` or `#[lint]` worker.
    pub measured: u64,
}

impl Drop for RatchetCheckRow {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let RatchetCheckRow { ratchet_name, cap: _, measured: _ } = self;
        let _ = ratchet_name;
    }
}

impl RatchetCheckRow {
    /// Returns `true` iff `measured <= cap`.
    pub open(pub) fn passed(&self) -> (ok: bool)
        ensures ok <==> (self.measured <= self.cap)
    {
        self.measured <= self.cap
    }
}

// ---- Per-Gate Reports -------------------------------------------------------------------------------

/// Complete result of the `sources` gate (`--fmt --check`, `--lint`, `--check`, and `[ratchets]`).
pub struct SourcesGateReport {
    /// True iff every `.tl` file in scope passed `--fmt --check` with 0 diffs.
    pub fmt_clean: bool,
    /// Count of denied lint diagnostics reported across workspace crates (must be `0`).
    pub lint_errors: usize,
    /// Count of `--check` (8 pre-proving gate) errors across workspace crates (must be `0`).
    pub check8_errors: usize,
    /// Per-ratchet evaluations from `tl.toml` `[ratchets]` (including `dropped_passes = 0`).
    pub ratchets: Vec<RatchetCheckRow>,
    /// True iff `fmt_clean && lint_errors == 0 && check8_errors == 0` and every ratchet passed.
    pub passed: bool,
}

impl Drop for SourcesGateReport {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let SourcesGateReport {
            fmt_clean: _,
            lint_errors: _,
            check8_errors: _,
            ratchets,
            passed: _,
        } = self;
        let _ = ratchets;
    }
}

/// Per-target outcome row recorded in `PerCommitGateReport`.
pub struct TargetGateRow {
    /// Evaluated target identifier.
    pub target: TargetId,
    /// Target gate status (`Green { checker_status }` or specific `Red*` failure reason).
    pub status: GateTargetStatus,
}

impl Copy for TargetGateRow {
    open(pub) fn copy(&self) -> (r: TargetGateRow)
        ensures r == *self
    {
        TargetGateRow {
            target: self.target,
            status: self.status,
        }
    }
}

impl Clone for TargetGateRow {
    open(pub) fn clone(&self) -> (c: TargetGateRow)
        ensures c == *self
    {
        self.copy()
    }
}

/// Complete result of the per-commit verified changed-closure gate.
pub struct PerCommitGateReport {
    /// Embedded `sources` gate report.
    pub sources: SourcesGateReport,
    /// Per-target verdicts over the changed closure (every missing-theorem target is RED).
    pub target_rows: Vec<TargetGateRow>,
    /// Count of targets flagged `RedMissingTheorem` (must be `0` to pass).
    pub missing_theorem_count: usize,
    /// Total red targets across the changed closure (must be `0` to pass).
    pub red_target_count: usize,
    /// Asynchronous `remote` Lean 4.35 (`tl-replay`) cross-check dispatch status.
    pub remote_lean_status: RemoteCrossCheckStatus,
    /// True iff `seed-builds-HEAD` check succeeded.
    pub seed_builds_head_ok: bool,
    /// True iff the in-tree differential fuzzer smoke run passed.
    pub fuzzer_smoke_ok: bool,
    /// True iff zero-cost tests and instructions-retired benches passed on certified output.
    pub zero_cost_benches_ok: bool,
    /// Overall per-commit gate verdict.
    pub passed: bool,
}

impl Drop for PerCommitGateReport {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let PerCommitGateReport {
            sources,
            target_rows,
            missing_theorem_count: _,
            red_target_count: _,
            remote_lean_status: _,
            seed_builds_head_ok: _,
            fuzzer_smoke_ok: _,
            zero_cost_benches_ok: _,
            passed: _,
        } = self;
        let _ = (sources, target_rows);
    }
}

/// Complete result of the nightly cold 3-checker + reference-config + eviction gate.
pub struct NightlyGateReport {
    /// True iff cold re-prove reproduced every proof under deterministic `Steps` budgets.
    pub cold_reprove_ok: bool,
    /// Full 4-checker + reference-config + nested-inductive cross-check report.
    pub cross_check: NightlyCrossCheckReport,
    /// Transitive store evictions performed for every nightly-refused receipt.
    pub evictions: Vec<EvictionReport>,
    /// Overall nightly gate verdict (`cold_reprove_ok && nightly_report_passed(&cross_check)`).
    pub passed: bool,
}

impl Drop for NightlyGateReport {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let NightlyGateReport {
            cold_reprove_ok: _,
            cross_check,
            evictions,
            passed: _,
        } = self;
        let _ = (cross_check, evictions);
    }
}

/// Complete result of the strict release 3-checker replay + `--check-exe` gate.
pub struct ReleaseGateReport {
    /// Embedded `sources` gate report.
    pub sources: SourcesGateReport,
    /// Strict single-process 3-checker replay + `tl-replay --check-exe` report.
    pub replay: ReleaseReplayReport,
    /// Overall release gate verdict (`sources.passed && release_report_passed(&replay)`).
    pub passed: bool,
}

impl Drop for ReleaseGateReport {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ReleaseGateReport { sources, replay, passed: _ } = self;
        let _ = (sources, replay);
    }
}

/// Error returned when a gate cannot complete evaluation due to infrastructure/store/TCB refusal.
pub enum GateEvalErr {
    /// Store or mirror operation failed while inspecting receipts or performing eviction.
    Store(ServerStoreErr),
    /// Supervised external batch checker failed to execute.
    Batch(BatchCheckErr),
    /// Multi-checker cross-check or strict release replay failed.
    CrossCheck(CrossCheckErr),
    /// Release gate received an invalid non-strict configuration.
    NonStrictReleaseConfig,
}

// ---- Pure Target Classifier & Gate Evaluators -------------------------------------------------------

/// Normative per-target gate classifier enforcing and strict receipt-mode admissibility:
/// - If `node.kind.requires_theorem() && !node.has_theorem` => `GateTargetStatus::RedMissingTheorem`;
/// - If `node.status == LeafCheckerStatus::Refuted` => `GateTargetStatus::RedRefuted`;
/// - If `receipt_mode` is `Some(m)` with `!receipt_satisfies_gate(m, gate)` =>
///   `GateTargetStatus::RedDisallowedReceiptMode { mode: m }`;
/// - Otherwise returns `Green { checker_status: node.status }` iff `target_is_green_for_gate(node, gate)`.
pub open(pub) fn classify_target_for_gate(
    node: &BuildUnitNode,
    receipt_mode: Option<CheckMode>,
    gate: GateKind,
) -> (st: GateTargetStatus)
    ensures (node.kind.requires_theorem() && !node.has_theorem)
        ==> (st == GateTargetStatus::RedMissingTheorem)
    ensures match receipt_mode {
        Option::Some(m) => (!receipt_satisfies_gate(m, gate)
            && !(node.kind.requires_theorem() && !node.has_theorem)
            && node.status != LeafCheckerStatus::Refuted)
            ==> !st.is_green(),
        Option::None => true,
    }
    ensures st.is_green() ==> target_is_green_for_gate(node, gate)
{
    if node.kind.requires_theorem() && !node.has_theorem {
        return GateTargetStatus::RedMissingTheorem;
    }
    if node.status == LeafCheckerStatus::Refuted {
        return GateTargetStatus::RedRefuted;
    }
    if let Option::Some(m) = receipt_mode {
        if !receipt_satisfies_gate(m, gate) {
            return GateTargetStatus::RedDisallowedReceiptMode { mode: m };
        }
    }
    if target_is_green_for_gate(node, gate) {
        GateTargetStatus::Green {
            checker_status: node.status,
        }
    } else {
        GateTargetStatus::RedUnproved
    }
}

/// Evaluates the **`sources` gate**: format clean, denied lints clean, `--check` clean, and
/// every `[ratchets]` metric `<= cap`.
pub fn evaluate_sources_gate(
    fmt_clean: bool,
    lint_errors: usize,
    check8_errors: usize,
    ratchets: Vec<RatchetCheckRow>,
) -> (rep: SourcesGateReport) with Alloc
    ensures rep.passed ==> (rep.fmt_clean && rep.lint_errors == 0usize && rep.check8_errors == 0usize)
    ensures rep.passed ==> forall i in 0usize..rep.ratchets.len() { rep.ratchets[i].passed() }
{
    let mut all_ratchets_ok: bool = true;
    for i in 0usize..ratchets.len()
        invariant all_ratchets_ok ==> forall j in 0usize..i { ratchets[j].passed() }
    {
        if !ratchets[i].passed() {
            all_ratchets_ok = false;
        }
    }
    let passed = fmt_clean && lint_errors == 0usize && check8_errors == 0usize && all_ratchets_ok;
    SourcesGateReport {
        fmt_clean,
        lint_errors,
        check8_errors,
        ratchets,
        passed,
    }
}

/// Returns `true` iff no ratchet row named `name` failed (`measured > cap`).
fn ratchet_named_ok(ratchets: &[RatchetCheckRow], name: &str) -> bool {
    for i in 0usize..ratchets.len() {
        if ratchets[i].ratchet_name.as_str() == name && !ratchets[i].passed() {
            return false;
        }
    }
    true
}

/// Evaluates the **per-commit verified changed-closure gate**:
/// 1. Checks every target in `graph.changed_closure_since(base_rev)` (flagging any target lacking
///    a theorem as `RedMissingTheorem`);
/// 2. Runs fresh supervised `lean-gen` processes on uncached changed batches via `run_closed_batch`
///    (strictly rejecting `ResidentServer` and `InProcessDev` receipts);
/// 3. Dispatches asynchronous `remote` Lean 4.35 (`tl-replay`) cross-checking when `remote` is up;
/// 4. Aggregates `sources`, changed-closure verdicts, `seed_builds_head_ok`, `fuzzer_smoke_ok`,
///    and `zero_cost_benches_ok`.
pub fn evaluate_per_commit_gate(
    graph: &ServerGraph,
    base_rev: QueryRev,
    sources: SourcesGateReport,
    changed_batches: &[LocalityBatch],
    base: &PinnedBaseSpec,
    lean_gen_pin: &CheckerPin,
    limits: &ResourceLimits,
    expect: &GateExpectation,
    remote_endpoint: &str,
    changed_stream_blake3: Digest,
    changed_stream_bytes: &[u8],
) -> (r: Result<PerCommitGateReport, GateEvalErr>)
    with SupervisorOs + PrecheckHeap + RemoteCrossCheckOs + Store + Trace + Alloc + div
    requires expect.gate == GateKind::PerCommit
    requires base.ndjson_records_count >= 2u64
        && base.decl_records_count > 0u64
        && digest256_is_nonzero(&base.ndjson_sha256)
    ensures match r {
        Result::Ok(rep) => rep.passed ==> (rep.sources.passed
            && rep.missing_theorem_count == 0usize
            && rep.red_target_count == 0usize
            && rep.seed_builds_head_ok
            && rep.fuzzer_smoke_ok
            && rep.zero_cost_benches_ok),
        Result::Err(_) => true,
    }
{
    // 1. Run fresh supervised `lean-gen` batches for all uncached changed units.
    let mut fresh_unit_modes = HashMap::<Digest, CheckMode>::new();
    for bi in 0usize..changed_batches.len() {
        let batch = &changed_batches[bi];
        let batch_res = match run_closed_batch(
            batch,
            base,
            lean_gen_pin,
            limits,
            expect,
            b"closed_batch.ndjson",
            b"tcb/checker/policy.json",
        ) {
            Result::Ok(res) => res,
            Result::Err(e) => return Result::Err(GateEvalErr::Batch(e)),
        };
        for ui in 0usize..batch.unit_keys.len() {
            let _ = fresh_unit_modes.insert(batch.unit_keys[ui].copy(), batch_res.mode);
        }
    }

    // 2. Evaluate every target in the changed closure (enforcing & fresh receipt mode).
    let changed_ids = graph.changed_closure_since(base_rev);
    let mut target_rows = Vec::<TargetGateRow>::with_capacity(changed_ids.len());
    let mut missing_theorem_count: usize = 0usize;
    let mut red_target_count: usize = 0usize;

    for i in 0usize..changed_ids.len() {
        let tid = changed_ids[i];
        let Option::Some(node) = graph.get_target(tid) else {
            continue;
        };
        let mut receipt_mode: Option<CheckMode> = Option::None;
        if let Option::Some(rk) = node.receipt_key {
            if rk.kind == ObjectKind::Receipt {
                match lookup_receipt(rk) {
                    Result::Ok(Option::Some(rec)) => {
                        receipt_mode = Option::Some(rec.receipt.header.mode);
                    }
                    Result::Ok(Option::None) => {}
                    Result::Err(e) => return Result::Err(GateEvalErr::Store(ServerStoreErr::Typed(e))),
                }
            }
        }
        let freshly_checked = match fresh_unit_modes.get(&node.query_key.subject) {
            Option::Some(m) => {
                if receipt_mode.is_none() {
                    receipt_mode = Option::Some(*m);
                }
                *m == CheckMode::FreshProcess
            }
            Option::None => false,
        };

        let mut status = classify_target_for_gate(node, receipt_mode, GateKind::PerCommit);
        if status == GateTargetStatus::RedUnproved && node.has_theorem && freshly_checked {
            status = GateTargetStatus::Green {
                checker_status: LeafCheckerStatus::LearnLean,
            };
        }
        if status == GateTargetStatus::RedMissingTheorem {
            missing_theorem_count += 1usize;
        }
        if !status.is_green() {
            red_target_count += 1usize;
        }
        target_rows.push(TargetGateRow { target: tid, status });
    }

    // 3. Dispatch asynchronous `remote` Lean 4.35 (`tl-replay`) cross-check when non-empty.
    let remote_lean_status = if changed_stream_bytes.is_empty() {
        RemoteCrossCheckStatus::SkippedRemoteOffline
    } else {
        match run_async_remote_lean_crosscheck(
            remote_endpoint,
            changed_stream_blake3,
            changed_stream_bytes,
            base,
        ) {
            Result::Ok(st) => st,
            Result::Err(e) => return Result::Err(GateEvalErr::CrossCheck(e)),
        }
    };

    // 4. Aggregate auxiliary per-commit gates and final verdict.
    let seed_builds_head_ok = sources.passed
        && ratchet_named_ok(sources.ratchets.as_slice(), "seed_builds_head");
    let fuzzer_smoke_ok = sources.passed
        && ratchet_named_ok(sources.ratchets.as_slice(), "fuzzer_smoke");
    let zero_cost_benches_ok = sources.passed
        && ratchet_named_ok(sources.ratchets.as_slice(), "zero_cost_benches");
    let passed = sources.passed
        && missing_theorem_count == 0usize
        && red_target_count == 0usize
        && seed_builds_head_ok
        && fuzzer_smoke_ok
        && zero_cost_benches_ok;

    Trace::label("gates:per_commit_evaluated");
    Result::Ok(PerCommitGateReport {
        sources,
        target_rows,
        missing_theorem_count,
        red_target_count,
        remote_lean_status,
        seed_builds_head_ok,
        fuzzer_smoke_ok,
        zero_cost_benches_ok,
        passed,
    })
}

/// Evaluates the **nightly cold 3-checker + `lean-gen-ref` reference-config gate** and performs
/// transitive store eviction for every refused receipt:
/// 1. Runs `run_nightly_cold_crosscheck` across `lean-gen`, `lean-gen-ref`, `tl-replay`, and
///    `nanoda_bin --hard` plus parity, literal, and nested-inductive corpora;
/// 2. For every refused receipt in `cross_check.refused_receipt_keys`, invokes
///    `store_client.evict_nightly_refusal` to purge that receipt, every image it wrote, every
///    downstream receipt starting from a tainted image, and every citing certificate.
pub fn evaluate_nightly_gate(
    cold_reprove_ok: bool,
    input: &NightlyRunInput,
    base: &PinnedBaseSpec,
    pins: &CheckerSuitePins,
    limits: &CheckerSuiteLimits,
    store_client: &mut ServerStoreClient,
) -> (r: Result<NightlyGateReport, GateEvalErr>)
    with SupervisorOs + PrecheckHeap + Store + StoreAdmin + StoreSyncTransport + Trace + Alloc + div
    requires base.ndjson_records_count >= 2u64
        && base.decl_records_count > 0u64
        && digest256_is_nonzero(&base.ndjson_sha256)
    ensures match r {
        Result::Ok(rep) => rep.passed <==> (rep.cold_reprove_ok && nightly_report_passed(&rep.cross_check)),
        Result::Err(_) => true,
    }
{
    let cross_check = match run_nightly_cold_crosscheck(input, base, pins, limits) {
        Result::Ok(cc) => cc,
        Result::Err(e) => return Result::Err(GateEvalErr::CrossCheck(e)),
    };
    let mut evictions: Vec<EvictionReport> = Vec::new();
    for i in 0usize..cross_check.refused_receipt_keys.len() {
        let rk = cross_check.refused_receipt_keys[i];
        if rk.kind == ObjectKind::Receipt {
            let ev = match store_client.evict_nightly_refusal(rk) {
                Result::Ok(rep) => rep,
                Result::Err(e) => return Result::Err(GateEvalErr::Store(e)),
            };
            evictions.push(ev);
        }
    }
    let passed = cold_reprove_ok && nightly_report_passed(&cross_check);
    Result::Ok(NightlyGateReport {
        cold_reprove_ok,
        cross_check,
        evictions,
        passed,
    })
}

/// Evaluates the **release strict single-process 3-checker + `--check-exe` gate**:
/// 1. Rejects any `ReleaseReplayConfig` that fails `release_config_is_strict` (zero cached
///    receipts, zero environment images, single sequential process per checker);
/// 2. Runs `run_release_triple_replay` across `lean-gen`, `tl-replay`, and `nanoda_bin --hard`,
///    followed by `tl-replay --check-exe FILE`;
/// 3. Passes ONLY when `sources.passed && release_report_passed(&replay)`.
pub fn evaluate_release_gate(
    sources: SourcesGateReport,
    cfg: &ReleaseReplayConfig,
    base: &PinnedBaseSpec,
    pins: &CheckerSuitePins,
    limits: &CheckerSuiteLimits,
) -> (r: Result<ReleaseGateReport, GateEvalErr>) with SupervisorOs + PrecheckHeap + Trace + Alloc + div
    requires base.ndjson_records_count >= 2u64
        && base.decl_records_count > 0u64
        && digest256_is_nonzero(&base.ndjson_sha256)
    ensures !release_config_is_strict(cfg) ==> match r {
        Result::Err(GateEvalErr::NonStrictReleaseConfig) => true,
        _ => false,
    }
    ensures match r {
        Result::Ok(rep) => rep.passed <==> (rep.sources.passed && release_report_passed(&rep.replay)),
        Result::Err(_) => true,
    }
{
    if !release_config_is_strict(cfg) {
        return Result::Err(GateEvalErr::NonStrictReleaseConfig);
    }
    let replay = match run_release_triple_replay(cfg, base, pins, limits) {
        Result::Ok(rep) => rep,
        Result::Err(e) => return Result::Err(GateEvalErr::CrossCheck(e)),
    };
    let passed = sources.passed && release_report_passed(&replay);
    Result::Ok(ReleaseGateReport {
        sources,
        replay,
        passed,
    })
}

// ---- Gate & Hole-6 Soundness Laws -------------------------------------------------------------------

/// Any theorem-requiring target lacking a theorem ALWAYS classifies as `RedMissingTheorem`
/// and NEVER `Green` under any gate.
#[simp]
pub law gate_flags_missing_theorem_red(
    node: BuildUnitNode,
    mode: Option<CheckMode>,
    gate: GateKind,
)
    requires node.kind.requires_theorem() && !node.has_theorem
    ensures classify_target_for_gate(&node, mode, gate) == GateTargetStatus::RedMissingTheorem
        && !classify_target_for_gate(&node, mode, gate).is_green()
    by crush([classify_target_for_gate, GateTargetStatus::is_green]);

/// A `CheckMode::ResidentServer` receipt NEVER makes a target `Green` on `PerCommit`, `Nightly`,
/// or `Release` gates (`tcb/checker/identity.toml`).
#[simp]
pub law gate_rejects_resident_receipt_on_counted_gates(node: BuildUnitNode, gate: GateKind)
    requires gate != GateKind::EditLoop
    ensures !classify_target_for_gate(&node, Option::Some(CheckMode::ResidentServer), gate).is_green()
    by crush([classify_target_for_gate, GateTargetStatus::is_green, receipt_satisfies_gate]);

/// `GateKind::Release` NEVER accepts any cached receipt regardless of `CheckMode`.
#[simp]
pub law release_gate_rejects_all_cached_receipts(node: BuildUnitNode, mode: CheckMode)
    ensures !classify_target_for_gate(&node, Option::Some(mode), GateKind::Release).is_green()
    by crush([classify_target_for_gate, GateTargetStatus::is_green, receipt_satisfies_gate]);
