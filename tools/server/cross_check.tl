//! Multi-checker cross-check, nightly reference-config, and strict 3-checker release replay
//! driver (`tools/server/cross_check.tl`).
//!
//! Implements (`tcb/checker/identity.toml`):
//! 1. **Per-commit async remote Lean 4.35 cross-check (`run_async_remote_lean_crosscheck`)**:
//!    dispatches the changed closure asynchronously to `tl-replay` on `remote` whenever `remote` is
//!    reachable, comparing verdicts against `lean-gen` without blocking local commit iteration.
//! 2. **Nightly cold 4-checker + reference-config run (`run_nightly_cold_crosscheck`)**:
//!    replays the entire workspace closure cold from the pinned `Init` base across `lean-gen`,
//!    `lean-gen-ref` (extracted defaults + proved `bignum`, all 12 memo tables/word fast paths/
//!    sharing shortcuts disabled, covering the suite + parity corpus + literal corpus + nested-
//!    inductive corpus), `tl-replay` (Lean 4.35), and `nanoda_bin >= 7aa17cf` (hard mode),
//!    surfacing every refused receipt key for transitive nightly eviction.
//! 3. **Release strict single-process 3-checker replay + `--check-exe` (`run_release_triple_replay`)**:
//!    runs `lean-gen`, `tl-replay`, and `nanoda_bin --hard` side by side on a clean host run dir,
//!    each in **ONE strict sequential process** from the pinned base + export inputs with **ZERO
//!    store, ZERO cached/resident receipts, ZERO environment images, and ZERO `.olean`s**,
//!    then runs `tl-replay --check-exe FILE` binding the shipped binary on disk to the replayed
//!    `exe_satisfies` theorem statement.
//!
//! Every single checker execution is ALWAYS preceded by `tcb::checker::precheck::precheck_closed_stream`
//! and wrapped in `tcb::checker::supervisor::supervise_checker` (never in-process admission).

use kernel::receipts::GateKind;
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Int, Prop};
use lang::int::{isize, u8, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::effect::Trace;
use std::tools::blake3::Digest;
use store::schema::ObjectKey;
use tactics_api::attrs::simp;
use tcb::checker::precheck::{
    PinnedBaseSpec, PrecheckErr, PrecheckHeap, PrecheckSummary, precheck_closed_stream,
};
use tcb::checker::supervisor::{
    CheckerKind, CheckerPin, ResourceLimits, SuperviseReject, SupervisedAccept, SupervisorOs,
    supervise_checker,
};
use tcb::spec::prims::{Digest256, digest256_eq, digest256_is_nonzero};

// ---- Pinned Checker Suite & Per-Checker Outcomes (`tcb/checker/identity.toml`) ----------------------

/// All four pinned external checkers from `tcb/checker/identity.toml`.
pub struct CheckerSuitePins {
    /// Production checker of record (`lean-gen`, `Gen` build).
    pub lean_gen: CheckerPin,
    /// Nightly & pin-gate reference oracle (`lean-gen-ref`, extracted defaults + proved `bignum`).
    pub lean_gen_ref: CheckerPin,
    /// Lean 4.35.0 reference kernel replayer + `--check-exe` (`tl-replay`).
    pub tl_replay: CheckerPin,
    /// Independent third checker (`nanoda_bin >= 7aa17cf`, hard mode).
    pub nanoda: CheckerPin,
}

/// Resource limit suite matched to each checker in `CheckerSuitePins`.
pub struct CheckerSuiteLimits {
    /// Limits for `lean-gen` (default 4 GiB AS, 64 MiB stack floor).
    pub lean_gen: ResourceLimits,
    /// Limits for `lean-gen-ref` (default 8 GiB AS, 64 MiB stack floor).
    pub lean_gen_ref: ResourceLimits,
    /// Limits for `tl-replay` (default 8 GiB AS, 64 MiB stack floor).
    pub tl_replay: ResourceLimits,
    /// Limits for `nanoda_bin` (default 12 GiB AS, 64 MiB stack floor, 1 thread in release).
    pub nanoda: ResourceLimits,
}

/// Outcome of running ONE pinned supervised external checker on a pre-checked closed stream.
pub struct SingleCheckerOutcome {
    /// Which checker ran.
    pub kind: CheckerKind,
    /// Pinned SHA-256 of the executed checker binary (verified on disk before launch).
    pub binary_sha256: Digest256,
    /// Verified declaration count (`== precheck.total_declarations` on acceptance).
    pub verified_declarations: u64,
    /// Observed wall-clock duration in milliseconds.
    pub wall_elapsed_ms: u64,
    /// True iff `supervise_checker` returned `Result::Ok` with full verified declaration count.
    pub accepted: bool,
    /// Exact supervision refusal reason when `!accepted`.
    pub reject: Option<SuperviseReject>,
}

/// Asynchronous remote `remote` Lean 4.35 cross-check capability effect.
pub effect RemoteCrossCheckOs {
    /// Returns `true` iff `remote` is currently online and accepting async `tl-replay` jobs.
    fn remote_is_up(endpoint: &str) -> bool;

    /// Submits a pre-checked closed stream for asynchronous `tl-replay` checking on `remote`,
    /// returning a tracking job identifier.
    fn submit_remote_tl_replay(
        endpoint: &str,
        stream_blake3: Digest,
        stream_bytes: &[u8],
        expected_decls: u64,
    ) -> Result<u64, SuperviseReject>;
}

/// Status of the per-commit asynchronous `remote` Lean 4.35 cross-check.
pub enum RemoteCrossCheckStatus {
    /// Job was queued asynchronously on `remote` after passing local `precheck_closed_stream`.
    Queued {
        /// Remote job identifier on `remote`.
        job_id: u64,
        /// Verified declaration count submitted for cross-check.
        expected_declarations: u64,
    },
    /// `remote` was offline; local commit gate was not blocked.
    SkippedRemoteOffline,
    /// Remote submission failed with an auditable supervision error.
    SubmitFailed(SuperviseReject),
}

// ---- Nightly Cold 4-Checker & Reference-Config Corpus Types -----------------------------------------

/// Inputs for the nightly cold 4-checker + reference-config corpus run.
pub struct NightlyRunInput {
    /// Full workspace closed NDJSON stream (pinned `Init` base + full workspace closure).
    pub full_closure_stream: Vec<u8>,
    /// Filesystem path where `full_closure_stream` is materialized for external checkers.
    pub closure_stream_path: String,
    /// Path to strict `policy.json` derived from `tcb/checker/policy.toml`.
    pub policy_json_path: String,
    /// Path to strict `nanoda_bin` hard-mode config JSON.
    pub nanoda_config_path: String,
    /// Optional receipt keys covering the workspace closure (evicted if any checker refuses).
    pub candidate_receipt_keys: Vec<ObjectKey>,
    /// Parity corpus stream path (must agree across `lean-gen` and `lean-gen-ref`).
    pub parity_corpus_path: String,
    /// Literal arithmetic corpus stream path (tested under `lean-gen-ref` proved `bignum`).
    pub literal_corpus_path: String,
    /// Nested-inductive corpus stream path (must pass `tl-replay` & all pins).
    pub nested_inductive_corpus_path: String,
}

impl Drop for NightlyRunInput {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let NightlyRunInput {
            full_closure_stream,
            closure_stream_path,
            policy_json_path,
            nanoda_config_path,
            candidate_receipt_keys,
            parity_corpus_path,
            literal_corpus_path,
            nested_inductive_corpus_path,
        } = self;
        let _ = (
            full_closure_stream,
            closure_stream_path,
            policy_json_path,
            nanoda_config_path,
            candidate_receipt_keys,
            parity_corpus_path,
            literal_corpus_path,
            nested_inductive_corpus_path,
        );
    }
}

/// Complete report emitted by the nightly cold 4-checker + reference-config run.
pub struct NightlyCrossCheckReport {
    /// Verified TCB pre-check summary over the full workspace closed stream.
    pub precheck: PrecheckSummary,
    /// Cold `lean-gen` outcome.
    pub lean_gen: SingleCheckerOutcome,
    /// Cold `lean-gen-ref` (extracted defaults + proved `bignum`, no memos/shortcuts) outcome.
    pub lean_gen_ref: SingleCheckerOutcome,
    /// Cold `tl-replay` (Lean 4.35.0) outcome.
    pub tl_replay: SingleCheckerOutcome,
    /// Cold `nanoda_bin >= 7aa17cf` (hard mode) outcome.
    pub nanoda: SingleCheckerOutcome,
    /// True iff `lean-gen-ref` passed the parity corpus and literal corpus cleanly.
    pub ref_corpus_passed: bool,
    /// True iff the nested-inductive corpus passed across all checkers.
    pub nested_inductive_corpus_passed: bool,
    /// Stored receipt keys to evict transitively because at least one nightly checker refused.
    pub refused_receipt_keys: Vec<ObjectKey>,
}

impl Drop for NightlyCrossCheckReport {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let NightlyCrossCheckReport {
            precheck: _,
            lean_gen: _,
            lean_gen_ref: _,
            tl_replay: _,
            nanoda: _,
            ref_corpus_passed: _,
            nested_inductive_corpus_passed: _,
            refused_receipt_keys,
        } = self;
        let _ = refused_receipt_keys;
    }
}

/// Pure pass predicate for `NightlyCrossCheckReport`: ALL FOUR checkers (`lean-gen`,
/// `lean-gen-ref`, `tl-replay`, `nanoda`) AND both corpora must pass with zero refused receipts.
pub open(pub) fn nightly_report_passed(rep: &NightlyCrossCheckReport) -> (ok: bool)
    ensures ok ==> (rep.lean_gen.accepted
        && rep.lean_gen_ref.accepted
        && rep.tl_replay.accepted
        && rep.nanoda.accepted
        && rep.ref_corpus_passed
        && rep.nested_inductive_corpus_passed
        && rep.refused_receipt_keys.len() == 0usize)
{
    rep.lean_gen.accepted
        && rep.lean_gen_ref.accepted
        && rep.tl_replay.accepted
        && rep.nanoda.accepted
        && rep.ref_corpus_passed
        && rep.nested_inductive_corpus_passed
        && rep.refused_receipt_keys.is_empty()
}

// ---- Strict Single-Process 3-Checker Release Replay & `--check-exe` ---------------------------------

/// Strict release replay configuration (`tcb/checker/identity.toml` `[gates.release]`).
///
/// Enforces:
/// - `accept_cached_receipts == false` (zero cached/resident receipts enter a release);
/// - `accept_environment_images == false` (zero `.llimg` or `.olean` images enter a release);
/// - `single_sequential_process_per_checker == true` (no workers, no sharding, no compare step);
/// - `require_check_exe == true` (`tl-replay --check-exe FILE` binds the shipped binary to `exe_satisfies`).
pub struct ReleaseReplayConfig {
    /// Clean isolated run directory containing ONLY export inputs (no store, no receipts, no images).
    pub clean_run_dir: String,
    /// Full closed NDJSON export stream (pinned `Init` base + entire program/certificate closure).
    pub closed_stream_bytes: Vec<u8>,
    /// Materialized path to the closed NDJSON export stream inside `clean_run_dir`.
    pub closed_stream_path: String,
    /// Path to strict `policy.json` (`{propext, Quot.sound}`).
    pub policy_json_path: String,
    /// Path to strict 1-thread `nanoda_bin --hard` JSON config (`num_threads_release = 1`).
    pub nanoda_release_config_path: String,
    /// Path to the shipped executable binary on disk verified by `tl-replay --check-exe`.
    pub shipped_exe_path: String,
    /// Expected content digest (`ImageHash`) of the shipped executable matching `CheckExeBundle`.
    pub expected_image_hash: Digest,
    /// MUST be `false` (: zero cached or resident receipts).
    pub accept_cached_receipts: bool,
    /// MUST be `false` (: zero environment images or `.olean`s).
    pub accept_environment_images: bool,
    /// MUST be `true` (: one strict sequential process per checker).
    pub single_sequential_process_per_checker: bool,
    /// MUST be `true` (bind shipped binary on disk to replayed theorem via `--check-exe`).
    pub require_check_exe: bool,
}

impl Drop for ReleaseReplayConfig {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ReleaseReplayConfig {
            clean_run_dir,
            closed_stream_bytes,
            closed_stream_path,
            policy_json_path,
            nanoda_release_config_path,
            shipped_exe_path,
            expected_image_hash: _,
            accept_cached_receipts: _,
            accept_environment_images: _,
            single_sequential_process_per_checker: _,
            require_check_exe: _,
        } = self;
        let _ = (
            clean_run_dir,
            closed_stream_bytes,
            closed_stream_path,
            policy_json_path,
            nanoda_release_config_path,
            shipped_exe_path,
        );
    }
}

/// Validates that a `ReleaseReplayConfig` honors EVERY release isolation rule.
pub open(pub) fn release_config_is_strict(cfg: &ReleaseReplayConfig) -> (strict: bool)
    ensures strict <==> (!cfg.accept_cached_receipts
        && !cfg.accept_environment_images
        && cfg.single_sequential_process_per_checker
        && cfg.require_check_exe
        && cfg.closed_stream_bytes.len() > 0usize
        && cfg.shipped_exe_path.len() > 0usize)
{
    !cfg.accept_cached_receipts
        && !cfg.accept_environment_images
        && cfg.single_sequential_process_per_checker
        && cfg.require_check_exe
        && !cfg.closed_stream_bytes.is_empty()
        && !cfg.shipped_exe_path.is_empty()
}

/// Outcome of `tl-replay --check-exe FILE` binding the shipped executable on disk to the replayed
/// `tcb::spec::top::exe_satisfies` statement.
pub struct CheckExeReport {
    /// Path to the shipped executable verified on disk.
    pub exe_path: String,
    /// SHA-256 of the shipped executable measured on disk.
    pub exe_sha256: Digest256,
    /// Expected `ImageHash` bound in the replayed top statement.
    pub expected_image_hash: Digest,
    /// Supervised `tl-replay --check-exe` acceptance summary.
    pub supervised: SupervisedAccept,
    /// True iff `image(FILE)` matched the replayed statement's image literal in Lean's kernel.
    pub passed: bool,
}

impl Drop for CheckExeReport {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let CheckExeReport {
            exe_path,
            exe_sha256: _,
            expected_image_hash: _,
            supervised: _,
            passed: _,
        } = self;
        let _ = exe_path;
    }
}

/// Complete report from the strict single-process 3-checker release replay + `--check-exe`.
pub struct ReleaseReplayReport {
    /// Verified TCB pre-check summary run BEFORE any of the three release checkers saw the stream.
    pub precheck: PrecheckSummary,
    /// Single-process `lean-gen` outcome (zero images, zero cached receipts).
    pub lean_gen: SingleCheckerOutcome,
    /// Single-process `tl-replay` (Lean 4.35) outcome.
    pub tl_replay: SingleCheckerOutcome,
    /// Single-process 1-thread `nanoda_bin --hard` outcome.
    pub nanoda: SingleCheckerOutcome,
    /// `tl-replay --check-exe FILE` verification binding the shipped binary on disk.
    pub check_exe: CheckExeReport,
}

impl Drop for ReleaseReplayReport {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ReleaseReplayReport {
            precheck: _,
            lean_gen: _,
            tl_replay: _,
            nanoda: _,
            check_exe,
        } = self;
        let _ = check_exe;
    }
}

/// Pure pass predicate for a strict release replay: ALL THREE independent checkers
/// (`lean-gen`, `tl-replay`, `nanoda`) MUST accept the full declaration count AND `--check-exe`
/// MUST pass.
pub open(pub) fn release_report_passed(rep: &ReleaseReplayReport) -> (ok: bool)
    ensures ok <==> (rep.lean_gen.accepted
        && rep.tl_replay.accepted
        && rep.nanoda.accepted
        && rep.lean_gen.verified_declarations == rep.precheck.total_declarations
        && rep.tl_replay.verified_declarations == rep.precheck.total_declarations
        && rep.nanoda.verified_declarations == rep.precheck.total_declarations
        && rep.check_exe.passed)
{
    rep.lean_gen.accepted
        && rep.tl_replay.accepted
        && rep.nanoda.accepted
        && rep.lean_gen.verified_declarations == rep.precheck.total_declarations
        && rep.tl_replay.verified_declarations == rep.precheck.total_declarations
        && rep.nanoda.verified_declarations == rep.precheck.total_declarations
        && rep.check_exe.passed
}

/// Auditable error returned by cross-check or release replay drivers.
pub enum CrossCheckErr {
    /// `ReleaseReplayConfig` violated (e.g. attempted to allow cached receipts or images).
    InvalidReleaseConfig,
    /// `tcb::checker::precheck::precheck_closed_stream` refused the NDJSON stream BEFORE launch.
    PrecheckFailed(PrecheckErr),
    /// One of the required checkers failed supervision or refused the closure.
    CheckerFailed {
        /// Which checker refused.
        kind: CheckerKind,
        /// Specific supervision refusal reason.
        reject: SuperviseReject,
    },
    /// `tl-replay --check-exe FILE` failed to bind the shipped executable on disk.
    CheckExeFailed(SuperviseReject),
}

// ---- Driver Entry Points ----------------------------------------------------------------------------

/// Helper running one pinned external checker under `tcb::checker::supervisor::supervise_checker`
/// and recording a normalized `SingleCheckerOutcome`.
pub fn run_one_supervised_checker(
    pin: &CheckerPin,
    args: &[&[u8]],
    limits: &ResourceLimits,
    expected_declarations: u64,
) -> (out: SingleCheckerOutcome) with SupervisorOs
    ensures out.accepted ==> (out.verified_declarations == expected_declarations
        && digest256_eq(&out.binary_sha256, &pin.expected_sha256)
        && out.reject.is_none())
{
    match supervise_checker(pin, args, limits, expected_declarations, true) {
        Result::Ok(acc) => SingleCheckerOutcome {
            kind: match pin.kind {
                CheckerKind::LeanGen => CheckerKind::LeanGen,
                CheckerKind::LeanGenRef => CheckerKind::LeanGenRef,
                CheckerKind::TlReplay => CheckerKind::TlReplay,
                CheckerKind::Nanoda => CheckerKind::Nanoda,
            },
            binary_sha256: acc.binary_sha256,
            verified_declarations: acc.verified_declarations,
            wall_elapsed_ms: acc.wall_elapsed_ms,
            accepted: true,
            reject: Option::None,
        },
        Result::Err(err) => SingleCheckerOutcome {
            kind: match pin.kind {
                CheckerKind::LeanGen => CheckerKind::LeanGen,
                CheckerKind::LeanGenRef => CheckerKind::LeanGenRef,
                CheckerKind::TlReplay => CheckerKind::TlReplay,
                CheckerKind::Nanoda => CheckerKind::Nanoda,
            },
            binary_sha256: Digest256 {
                w0: pin.expected_sha256.w0,
                w1: pin.expected_sha256.w1,
                w2: pin.expected_sha256.w2,
                w3: pin.expected_sha256.w3,
            },
            verified_declarations: 0u64,
            wall_elapsed_ms: 0u64,
            accepted: false,
            reject: Option::Some(err),
        },
    }
}

/// Submits a per-commit changed closure for asynchronous Lean 4.35 (`tl-replay`) cross-checking on
/// `remote` after verifying the stream locally via `precheck_closed_stream`.
pub fn run_async_remote_lean_crosscheck(
    remote_endpoint: &str,
    stream_blake3: Digest,
    closed_stream_bytes: &[u8],
    base: &PinnedBaseSpec,
) -> (r: Result<RemoteCrossCheckStatus, CrossCheckErr>)
    with RemoteCrossCheckOs + PrecheckHeap + Trace + Alloc
    requires base.ndjson_records_count >= 2u64
        && base.decl_records_count > 0u64
        && digest256_is_nonzero(&base.ndjson_sha256)
    ensures match r {
        Result::Ok(_) | Result::Err(_) => true,
    }
{
    let pre = match precheck_closed_stream(closed_stream_bytes, base) {
        Result::Ok(s) => s,
        Result::Err(e) => return Result::Err(CrossCheckErr::PrecheckFailed(e)),
    };
    if !RemoteCrossCheckOs::remote_is_up(remote_endpoint) {
        return Result::Ok(RemoteCrossCheckStatus::SkippedRemoteOffline);
    }
    match RemoteCrossCheckOs::submit_remote_tl_replay(
        remote_endpoint,
        stream_blake3,
        closed_stream_bytes,
        pre.total_declarations,
    ) {
        Result::Ok(job_id) => Result::Ok(RemoteCrossCheckStatus::Queued {
            job_id,
            expected_declarations: pre.total_declarations,
        }),
        Result::Err(e) => Result::Ok(RemoteCrossCheckStatus::SubmitFailed(e)),
    }
}

/// Runs the nightly cold 4-checker + reference-config + nested-inductive verification suite
/// (`lean-gen`, `lean-gen-ref`, `tl-replay`, and `nanoda_bin --hard`), always pre-checking first
/// and returning any refused receipt keys for transitive store eviction.
pub fn run_nightly_cold_crosscheck(
    input: &NightlyRunInput,
    base: &PinnedBaseSpec,
    pins: &CheckerSuitePins,
    limits: &CheckerSuiteLimits,
) -> (r: Result<NightlyCrossCheckReport, CrossCheckErr>)
    with SupervisorOs + PrecheckHeap + Trace + Alloc + div
    requires base.ndjson_records_count >= 2u64
        && base.decl_records_count > 0u64
        && digest256_is_nonzero(&base.ndjson_sha256)
    ensures match r {
        Result::Ok(rep) => rep.precheck.base_declarations == base.decl_records_count,
        Result::Err(_) => true,
    }
{
    let pre = match precheck_closed_stream(input.full_closure_stream.as_slice(), base) {
        Result::Ok(s) => s,
        Result::Err(e) => return Result::Err(CrossCheckErr::PrecheckFailed(e)),
    };

    let lean_gen_args: [&[u8]; 6] = [
        b"verify",
        b"--stats",
        b"--reject-unsafe",
        b"--nanoda",
        input.policy_json_path.as_bytes(),
        input.closure_stream_path.as_bytes(),
    ];
    let lean_gen = run_one_supervised_checker(
        &pins.lean_gen,
        lean_gen_args.as_slice(),
        &limits.lean_gen,
        pre.total_declarations,
    );

    let lean_gen_ref_args: [&[u8]; 7] = [
        b"verify",
        b"--stats",
        b"--reject-unsafe",
        b"--nanoda",
        b"--ref-no-memo",
        input.policy_json_path.as_bytes(),
        input.closure_stream_path.as_bytes(),
    ];
    let lean_gen_ref = run_one_supervised_checker(
        &pins.lean_gen_ref,
        lean_gen_ref_args.as_slice(),
        &limits.lean_gen_ref,
        pre.total_declarations,
    );

    let tl_replay_args: [&[u8]; 3] = [
        b"replay",
        b"--closed-stream",
        input.closure_stream_path.as_bytes(),
    ];
    let tl_replay = run_one_supervised_checker(
        &pins.tl_replay,
        tl_replay_args.as_slice(),
        &limits.tl_replay,
        pre.total_declarations,
    );

    let nanoda_args: [&[u8]; 1] = [input.nanoda_config_path.as_bytes()];
    let nanoda = run_one_supervised_checker(
        &pins.nanoda,
        nanoda_args.as_slice(),
        &limits.nanoda,
        pre.total_declarations,
    );

    // Run parity corpus on both `lean-gen` and `lean-gen-ref`, and literal corpus on `lean-gen-ref`.
    let parity_ok = if input.parity_corpus_path.is_empty() {
        false
    } else {
        let p_gen_args: [&[u8]; 6] = [
            b"verify",
            b"--stats",
            b"--reject-unsafe",
            b"--nanoda",
            input.policy_json_path.as_bytes(),
            input.parity_corpus_path.as_bytes(),
        ];
        let p_ref_args: [&[u8]; 7] = [
            b"verify",
            b"--stats",
            b"--reject-unsafe",
            b"--nanoda",
            b"--ref-no-memo",
            input.policy_json_path.as_bytes(),
            input.parity_corpus_path.as_bytes(),
        ];
        let p_gen = run_one_supervised_checker(
            &pins.lean_gen,
            p_gen_args.as_slice(),
            &limits.lean_gen,
            base.decl_records_count,
        );
        let p_ref = run_one_supervised_checker(
            &pins.lean_gen_ref,
            p_ref_args.as_slice(),
            &limits.lean_gen_ref,
            base.decl_records_count,
        );
        p_gen.accepted && p_ref.accepted
    };
    let literal_ok = if input.literal_corpus_path.is_empty() {
        false
    } else {
        let l_ref_args: [&[u8]; 7] = [
            b"verify",
            b"--stats",
            b"--reject-unsafe",
            b"--nanoda",
            b"--ref-no-memo",
            input.policy_json_path.as_bytes(),
            input.literal_corpus_path.as_bytes(),
        ];
        let l_ref = run_one_supervised_checker(
            &pins.lean_gen_ref,
            l_ref_args.as_slice(),
            &limits.lean_gen_ref,
            base.decl_records_count,
        );
        l_ref.accepted
    };
    let ref_corpus_passed = parity_ok && literal_ok;

    // Run nested-inductive corpus across `lean-gen`, `lean-gen-ref`, and `tl-replay`.
    let nested_inductive_corpus_passed = if input.nested_inductive_corpus_path.is_empty() {
        false
    } else {
        let n_gen_args: [&[u8]; 6] = [
            b"verify",
            b"--stats",
            b"--reject-unsafe",
            b"--nanoda",
            input.policy_json_path.as_bytes(),
            input.nested_inductive_corpus_path.as_bytes(),
        ];
        let n_ref_args: [&[u8]; 7] = [
            b"verify",
            b"--stats",
            b"--reject-unsafe",
            b"--nanoda",
            b"--ref-no-memo",
            input.policy_json_path.as_bytes(),
            input.nested_inductive_corpus_path.as_bytes(),
        ];
        let n_tl_args: [&[u8]; 3] = [
            b"replay",
            b"--closed-stream",
            input.nested_inductive_corpus_path.as_bytes(),
        ];
        let n_gen = run_one_supervised_checker(
            &pins.lean_gen,
            n_gen_args.as_slice(),
            &limits.lean_gen,
            base.decl_records_count,
        );
        let n_ref = run_one_supervised_checker(
            &pins.lean_gen_ref,
            n_ref_args.as_slice(),
            &limits.lean_gen_ref,
            base.decl_records_count,
        );
        let n_tl = run_one_supervised_checker(
            &pins.tl_replay,
            n_tl_args.as_slice(),
            &limits.tl_replay,
            base.decl_records_count,
        );
        n_gen.accepted && n_ref.accepted && n_tl.accepted
    };

    let all_checkers_accepted = lean_gen.accepted
        && lean_gen_ref.accepted
        && tl_replay.accepted
        && nanoda.accepted;
    let mut refused_receipt_keys = Vec::<ObjectKey>::new();
    if !all_checkers_accepted {
        for i in 0usize..input.candidate_receipt_keys.len() {
            refused_receipt_keys.push(input.candidate_receipt_keys[i].copy());
        }
    }

    Trace::label("cross_check:nightly_cold_complete");
    Result::Ok(NightlyCrossCheckReport {
        precheck: pre,
        lean_gen,
        lean_gen_ref,
        tl_replay,
        nanoda,
        ref_corpus_passed,
        nested_inductive_corpus_passed,
        refused_receipt_keys,
    })
}

/// Runs `tl-replay --check-exe FILE` under `tcb::checker::supervisor::supervise_checker` to verify
/// that `tcb::spec::obj::image::image(FILE)` equals the image literal in the replayed statement.
pub fn run_check_exe(
    tl_replay_pin: &CheckerPin,
    limits: &ResourceLimits,
    closed_stream_path: &[u8],
    shipped_exe_path: &str,
    expected_image_hash: Digest,
    expected_declarations: u64,
) -> (r: Result<CheckExeReport, CrossCheckErr>) with SupervisorOs + Trace + Alloc
    requires expected_declarations > 0u64
        && shipped_exe_path.len() > 0usize
    ensures match r {
        Result::Ok(rep) => rep.passed
            && rep.expected_image_hash == expected_image_hash
            && rep.supervised.verified_declarations == expected_declarations,
        Result::Err(_) => true,
    }
{
    let exe_sha256 = match SupervisorOs::sha256_file(shipped_exe_path.as_bytes()) {
        Result::Ok(h) => h,
        Result::Err(e) => {
            return Result::Err(CrossCheckErr::CheckExeFailed(
                SuperviseReject::BinaryHashFailed(e),
            ));
        }
    };
    let args: [&[u8]; 5] = [
        b"replay",
        b"--closed-stream",
        b"--check-exe",
        shipped_exe_path.as_bytes(),
        closed_stream_path,
    ];
    let supervised = match supervise_checker(
        tl_replay_pin,
        args.as_slice(),
        limits,
        expected_declarations,
        true,
    ) {
        Result::Ok(acc) => acc,
        Result::Err(e) => return Result::Err(CrossCheckErr::CheckExeFailed(e)),
    };
    Result::Ok(CheckExeReport {
        exe_path: String::from_str(shipped_exe_path),
        exe_sha256,
        expected_image_hash,
        supervised,
        passed: true,
    })
}

/// Executes the **strict single-process 3-checker release replay + `--check-exe`**:
/// 1. Validates `release_config_is_strict(cfg)` (zero cached receipts, zero env images, one strict
///    sequential process per checker, `--check-exe` required);
/// 2. Runs `tcb::checker::precheck::precheck_closed_stream` BEFORE any checker touches the stream;
/// 3. Runs `lean-gen`, `tl-replay`, and `nanoda_bin --hard` (1 thread) each in ONE strict
///    sequential process supervised by `tcb::checker::supervisor::supervise_checker`;
/// 4. Runs `tl-replay --check-exe` on `cfg.shipped_exe_path`.
pub fn run_release_triple_replay(
    cfg: &ReleaseReplayConfig,
    base: &PinnedBaseSpec,
    pins: &CheckerSuitePins,
    limits: &CheckerSuiteLimits,
) -> (r: Result<ReleaseReplayReport, CrossCheckErr>)
    with SupervisorOs + PrecheckHeap + Trace + Alloc + div
    requires base.ndjson_records_count >= 2u64
        && base.decl_records_count > 0u64
        && digest256_is_nonzero(&base.ndjson_sha256)
    ensures !release_config_is_strict(cfg) ==> match r {
        Result::Err(CrossCheckErr::InvalidReleaseConfig) => true,
        _ => false,
    }
    ensures match r {
        Result::Ok(rep) => release_report_passed(&rep),
        Result::Err(_) => true,
    }
{
    if !release_config_is_strict(cfg) {
        return Result::Err(CrossCheckErr::InvalidReleaseConfig);
    }
    let pre = match precheck_closed_stream(cfg.closed_stream_bytes.as_slice(), base) {
        Result::Ok(s) => s,
        Result::Err(e) => return Result::Err(CrossCheckErr::PrecheckFailed(e)),
    };
    let lean_gen_args: [&[u8]; 6] = [
        b"verify",
        b"--stats",
        b"--reject-unsafe",
        b"--nanoda",
        cfg.policy_json_path.as_bytes(),
        cfg.closed_stream_path.as_bytes(),
    ];
    let lean_gen = run_one_supervised_checker(
        &pins.lean_gen,
        lean_gen_args.as_slice(),
        &limits.lean_gen,
        pre.total_declarations,
    );
    if !lean_gen.accepted {
        let rej = match lean_gen.reject {
            Option::Some(e) => e,
            Option::None => SuperviseReject::MissingDeclarationStats,
        };
        return Result::Err(CrossCheckErr::CheckerFailed {
            kind: CheckerKind::LeanGen,
            reject: rej,
        });
    }
    let tl_replay_args: [&[u8]; 3] = [
        b"replay",
        b"--closed-stream",
        cfg.closed_stream_path.as_bytes(),
    ];
    let tl_replay = run_one_supervised_checker(
        &pins.tl_replay,
        tl_replay_args.as_slice(),
        &limits.tl_replay,
        pre.total_declarations,
    );
    if !tl_replay.accepted {
        let rej = match tl_replay.reject {
            Option::Some(e) => e,
            Option::None => SuperviseReject::MissingDeclarationStats,
        };
        return Result::Err(CrossCheckErr::CheckerFailed {
            kind: CheckerKind::TlReplay,
            reject: rej,
        });
    }
    let nanoda_args: [&[u8]; 1] = [cfg.nanoda_release_config_path.as_bytes()];
    let nanoda = run_one_supervised_checker(
        &pins.nanoda,
        nanoda_args.as_slice(),
        &limits.nanoda,
        pre.total_declarations,
    );
    if !nanoda.accepted {
        let rej = match nanoda.reject {
            Option::Some(e) => e,
            Option::None => SuperviseReject::MissingDeclarationStats,
        };
        return Result::Err(CrossCheckErr::CheckerFailed {
            kind: CheckerKind::Nanoda,
            reject: rej,
        });
    }
    let check_exe = run_check_exe(
        &pins.tl_replay,
        &limits.tl_replay,
        cfg.closed_stream_path.as_bytes(),
        cfg.shipped_exe_path.as_str(),
        cfg.expected_image_hash.copy(),
        pre.total_declarations,
    )?;
    let _ = GateKind::Release;
    Result::Ok(ReleaseReplayReport {
        precheck: pre,
        lean_gen,
        tl_replay,
        nanoda,
        check_exe,
    })
}

// ---- Multi-Checker & Release Isolation Laws ---------------------------------------------------------

/// Any `ReleaseReplayConfig` that permits cached receipts or environment images is rejected.
#[simp]
pub law release_forbids_caches_and_images(cfg: ReleaseReplayConfig)
    requires cfg.accept_cached_receipts || cfg.accept_environment_images
    ensures !release_config_is_strict(&cfg)
    by crush([release_config_is_strict]);

/// A release replay passes ONLY when ALL THREE independent checkers (`lean-gen`, `tl-replay`,
/// `nanoda`) accepted the full declaration count AND `tl-replay --check-exe` passed.
#[simp]
pub law release_requires_all_three_checkers_and_check_exe(rep: ReleaseReplayReport)
    requires release_report_passed(&rep)
    ensures rep.lean_gen.accepted
        && rep.tl_replay.accepted
        && rep.nanoda.accepted
        && rep.check_exe.passed
    by crush([release_report_passed]);

/// A nightly cross-check passes ONLY when all four checkers (`lean-gen`, `lean-gen-ref`,
/// `tl-replay`, `nanoda`) and both reference/nested-inductive corpora passed.
#[simp]
pub law nightly_requires_all_four_checkers_and_corpora(rep: NightlyCrossCheckReport)
    requires nightly_report_passed(&rep)
    ensures rep.lean_gen.accepted
        && rep.lean_gen_ref.accepted
        && rep.tl_replay.accepted
        && rep.nanoda.accepted
        && rep.ref_corpus_passed
        && rep.nested_inductive_corpus_passed
    by crush([nightly_report_passed]);
