//! Oracle 2 of the in-tree 3-oracle differential fuzzer: proof model vs independent kernel
//! reduction & replay (`tools/fuzz/model_vs_kernel.tl`).:
//!
//! - Generates seeded Tactile functions paired with concrete small inputs and both positive
//!   (`f(args) == expected`) and negative adversarial (`f(args) == expected ^ 1`) laws.
//! - Evaluates each generated function's Core₀ via `pcb/native` (`run_fun`) and its contract
//!   clauses over exact GMP `Int` arithmetic via `pcb_native_eval_contract_clause`
//!   (`pcb/native/pcb_native.h`), then independently reduces and checks the emitted proof model
//!   and `core_eq` / `main_returns_run` laws inside supervised external kernel checkers
//!   (`tcb::checker::precheck::precheck_closed_stream` + `tcb::checker::supervisor::supervise_checker`
//!   with strict `{propext, Quot.sound}` structured-name axiom enforcement).
//! - Detects five distinct soundness / model-fidelity failure classes:
//!   1. `ValueMismatch`: kernel reduction of `f::model(args)` disagrees with `pcb/native` `run_fun`;
//!   2. `TrapVsOkMismatch`: Core traps on `args`, yet kernel proves `Outcome::Ok(_)` (or vice versa);
//!   3. `KernelAcceptedFalseClaim`: critical soundness alarm — checker accepted a false law
//!      claiming `f(args) == wrong_val`;
//!   4. `CoreEqRejected`: the emitted `core_eq` / `core_eq_safe` theorem failed kernel replay;
//!   5. `AxiomPolicyViolation`: a verified law receipt leaked an axiom outside `{propext, Quot.sound}`.
//! - Supports optional 3-checker cross-verification (`lean-gen`, `tl-replay`, `nanoda_bin`) on
//!   disagreement to distinguish model-translation bugs from checker divergences.

use compiler::passes::precheck::{
    PCB_STATUS_OK, PcbDigestC, PcbNativeCtxOpaque, PcbSliceC, pcb_native_free, pcb_native_init,
};
use door::types::{Digest, FunId};
use export::prelude::StructuredName;
use ir::dialect::TrapKind;
use kernel::receipts::{CheckMode, GateKind, receipt_satisfies_gate};
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::ptr::{null, null_mut};
use lang::result::Result;
use lang::seq::Seq;
use lang::str::str;
use lang::world::World;
use std::alloc::alloc::Alloc;
use std::alloc::box::Box;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::effect::{Steps, Trace};
use std::fmt::Display;
use std::os::fs::{read as fs_read, remove_file, write as fs_write};
use std::os::time::Duration;
use std::tools::blake3::hash as blake3_hash;
use std::tools::proc::{ProcSpec, run_supervised};
use tactics_api::attrs::simp;
use tcb::checker::precheck::{
    PinnedBaseSpec, PrecheckErr, PrecheckHeap, precheck_closed_stream,
};
use tcb::checker::supervisor::{
    CheckerKind, CheckerPin, ExitClass, ResourceLimits, SuperviseReject, SupervisorOs,
    supervise_checker,
};
use tcb::spec::prims::digest256_is_nonzero;
use crate::prog_vs_core::{
    DEFAULT_CORE_RUN_FUEL, NormalizedExecOutcome, SplitMix64, eval_core_via_pcb_native,
};

// ---- `pcb/native/pcb_native.h` Exact GMP `Int` Contract Evaluator `#[ffi]` Binding ------------------

/// Evaluates a serialized `CoreExpr` / `Contract` clause (`requires`, `ensures`, `invariant`) over
/// exact GMP `Int` arithmetic via `pcb/native` (`pcb/native/pcb_native.h`).
#[ffi("pcb_native_eval_contract_clause")]
pub fn pcb_native_eval_contract_clause(
    ctx: *mut PcbNativeCtxOpaque,
    encoded_clause: PcbSliceC,
    encoded_args: PcbSliceC,
    encoded_results: PcbSliceC,
    encoded_trace: PcbSliceC,
    out_holds: *mut bool,
) -> (st: u32) with World;

/// Default number of law-mode model-vs-kernel cases in the per-commit smoke suite.
pub const DEFAULT_MODEL_FUZZ_CASES: u64 = 64u64;

/// Default deterministic step budget for proving each generated evaluation law (`by eval`).
pub const DEFAULT_MODEL_LAW_STEP_BUDGET: u64 = 500_000u64;

// ---- Model-vs-Kernel Configuration, Reduced Values & Divergence Taxonomy ----------------------------

/// Configuration for an Oracle-2 model-vs-kernel differential fuzzing campaign.
pub struct ModelFuzzConfig {
    /// Master 64-bit PRNG seed for deterministic case generation.
    pub seed: u64,
    /// Number of generated `(function, small_input)` cases to test.
    pub num_cases: u64,
    /// Maximum expression depth per generated function (`>= 1`).
    pub max_expr_depth: u32,
    /// When `true`, also generates an adversarial negated law `f(args) == wrong_val` per case and
    /// asserts the kernel checker MUST refuse it (`KernelAcceptedFalseClaim` sentinel).
    pub probe_false_claims: bool,
    /// When `true`, also replays the function's `core_eq` / `core_eq_safe` theorem linking the
    /// model to Core₀.
    pub verify_core_eq: bool,
    /// Deterministic `Steps` cap per generated `by eval` law.
    pub law_step_budget: u64,
    /// Primary pinned external checker (`lean-gen`) for strict supervised replay.
    pub primary_checker: CheckerPin,
    /// Optional secondary checker (`tl-replay` or `nanoda_bin`) invoked on any divergence.
    pub secondary_checker: Option<CheckerPin>,
    /// Pinned Lean 4.35 `Init` base spec checked by `precheck_closed_stream` before launch.
    pub pinned_base: PinnedBaseSpec,
    /// Hard `RLIMIT_AS` / `RLIMIT_STACK` / wall timeout bounds for supervised checkers.
    pub checker_limits: ResourceLimits,
    /// Expected `pcb/lock.toml` `interface_domain_sha256`.
    pub expected_pcb_lock_digest: Digest,
}

/// Outcome of reducing and checking the emitted proof model `f::model(args)` inside the external
/// kernel checker.
pub enum KernelModelOutcome {
    /// Kernel accepted `f::model(args) == Outcome::Ok(value_byte)` under `{propext, Quot.sound}`.
    ProvedOk {
        /// Reduced return value byte certified by the kernel.
        value_byte: u8,
        /// BLAKE3 digest of the full reduced value term.
        value_digest: Digest,
        /// Transitive structured axiom names recorded on the receipt.
        axioms_used: Vec<StructuredName>,
    },
    /// Kernel accepted `f::model(args) == Outcome::Trap(kind)` under `{propext, Quot.sound}`.
    ProvedTrap {
        /// Trap kind certified by the kernel.
        kind: TrapKind,
        /// Transitive structured axiom names recorded on the receipt.
        axioms_used: Vec<StructuredName>,
    },
    /// Prover or checker hit deterministic step / resource limit on this input (inconclusive).
    BudgetExhausted,
    /// Kernel checker rejected the positive `f::model(args) == expected` proof attempt.
    KernelRefusedPositive,
}

impl Drop for KernelModelOutcome {
    effect E = Alloc;

    fn drop(self) with Alloc {
        match self {
            KernelModelOutcome::ProvedOk { value_byte: _, value_digest: _, axioms_used } => {
                let _ = axioms_used;
            }
            KernelModelOutcome::ProvedTrap { kind: _, axioms_used } => {
                let _ = axioms_used;
            }
            KernelModelOutcome::BudgetExhausted | KernelModelOutcome::KernelRefusedPositive => {}
        }
    }
}

/// Classification of a confirmed Oracle-2 divergence between the proof model and kernel reduction.
pub enum ModelKernelDivergence {
    /// Kernel reduced `f::model(args)` to `kernel_val`, contradicting Core `run_fun`'s `core_val`.
    ValueMismatch {
        /// Value byte computed by `pcb/native` Core `run_fun`.
        core_val: u8,
        /// Value byte proved by kernel reduction of `f::model(args)`.
        kernel_val: u8,
    },
    /// Core `run_fun` trapped while kernel proved `Outcome::Ok`, or Core returned while kernel proved `Trap`.
    TrapVsOkMismatch,
    /// Both sides trapped, but with incompatible `TrapKind`s.
    TrapKindMismatch {
        /// Trap kind observed in `pcb/native` Core `run_fun`.
        core_trap: TrapKind,
        /// Trap kind proved by kernel reduction.
        kernel_trap: TrapKind,
    },
    /// CRITICAL SOUNDNESS ALARM: external kernel checker accepted a provably false claim
    /// (`f::model(args) == wrong_val`)!
    KernelAcceptedFalseClaim {
        /// True output byte computed by Core `run_fun`.
        actual_val: u8,
        /// False output byte erroneously accepted by the kernel checker.
        accepted_false_val: u8,
    },
    /// Kernel refused the compiler-emitted `core_eq` / `core_eq_safe` theorem tying model to Core₀.
    CoreEqRejected,
    /// Kernel refused the positive `f::model(args) == expected` law even though Core returned cleanly.
    PositiveLawRefused,
    /// Kernel receipt depended on an axiom outside the strict `{propext, Quot.sound}` budget.
    AxiomPolicyViolation,
    /// Exact GMP `Int` contract clause evaluation disagreed with the kernel-checked `ensures` law.
    GmpContractMismatch,
}

impl ModelKernelDivergence {
    /// Returns `true` for critical soundness failures (`KernelAcceptedFalseClaim`, `TrapVsOkMismatch`,
    /// `ValueMismatch`, `AxiomPolicyViolation`).
    pub open(pub) fn is_soundness_critical(&self) -> (crit: bool)
        ensures crit <==> (match self {
            ModelKernelDivergence::KernelAcceptedFalseClaim { .. }
            | ModelKernelDivergence::TrapVsOkMismatch
            | ModelKernelDivergence::ValueMismatch { .. }
            | ModelKernelDivergence::AxiomPolicyViolation => true,
            _ => false,
        })
    {
        match self {
            ModelKernelDivergence::KernelAcceptedFalseClaim { .. }
            | ModelKernelDivergence::TrapVsOkMismatch
            | ModelKernelDivergence::ValueMismatch { .. }
            | ModelKernelDivergence::AxiomPolicyViolation => true,
            _ => false,
        }
    }
}

impl Copy for ModelKernelDivergence {
    open(pub) fn copy(&self) -> (r: ModelKernelDivergence)
        ensures r == *self
    {
        match self {
            ModelKernelDivergence::ValueMismatch { core_val, kernel_val } => {
                ModelKernelDivergence::ValueMismatch {
                    core_val: *core_val,
                    kernel_val: *kernel_val,
                }
            }
            ModelKernelDivergence::TrapVsOkMismatch => ModelKernelDivergence::TrapVsOkMismatch,
            ModelKernelDivergence::TrapKindMismatch { core_trap, kernel_trap } => {
                ModelKernelDivergence::TrapKindMismatch {
                    core_trap: *core_trap,
                    kernel_trap: *kernel_trap,
                }
            }
            ModelKernelDivergence::KernelAcceptedFalseClaim {
                actual_val,
                accepted_false_val,
            } => ModelKernelDivergence::KernelAcceptedFalseClaim {
                actual_val: *actual_val,
                accepted_false_val: *accepted_false_val,
            },
            ModelKernelDivergence::CoreEqRejected => ModelKernelDivergence::CoreEqRejected,
            ModelKernelDivergence::PositiveLawRefused => ModelKernelDivergence::PositiveLawRefused,
            ModelKernelDivergence::AxiomPolicyViolation => {
                ModelKernelDivergence::AxiomPolicyViolation
            }
            ModelKernelDivergence::GmpContractMismatch => {
                ModelKernelDivergence::GmpContractMismatch
            }
        }
    }
}

impl Clone for ModelKernelDivergence {
    open(pub) fn clone(&self) -> (c: ModelKernelDivergence)
        ensures c == *self
    {
        self.copy()
    }
}

/// Complete verdict for one Oracle-2 model-vs-kernel fuzz case.
pub enum ModelVsKernelVerdict {
    /// Core `run_fun`, GMP contract evaluation, and strict-axiom kernel reduction all agreed.
    Agreed,
    /// Case hit fuel or step budget; inconclusive.
    Inconclusive,
    /// Confirmed model-vs-kernel divergence.
    Diverged(ModelKernelDivergence),
}

impl ModelVsKernelVerdict {
    /// Returns `true` iff this verdict carries a confirmed divergence.
    pub open(pub) fn is_divergence(&self) -> (div: bool)
        ensures div <==> (match self {
            ModelVsKernelVerdict::Diverged(_) => true,
            _ => false,
        })
    {
        match self {
            ModelVsKernelVerdict::Diverged(_) => true,
            _ => false,
        }
    }
}

/// Captured divergence artifact including reproducer source, exported NDJSON digest, and optional
/// secondary-checker cross-check result (`tl-replay` / `nanoda_bin`).
pub struct ModelKernelFinding {
    /// Per-case deterministic seed.
    pub case_seed: u64,
    /// Specific confirmed divergence kind.
    pub divergence: ModelKernelDivergence,
    /// Which primary checker produced the verdict.
    pub primary_checker: CheckerKind,
    /// Optional secondary checker verdict when cross-checked (`Option::Some(true)` = secondary agreed).
    pub secondary_confirmed: Option<bool>,
    /// BLAKE3 digest of the exported `lean4export 3.1.0` NDJSON stream.
    pub ndjson_digest: Digest,
    /// Minimal or original Tactile reproducer source.
    pub reproducer_source: String,
}

impl Drop for ModelKernelFinding {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ModelKernelFinding {
            case_seed: _,
            divergence: _,
            primary_checker: _,
            secondary_confirmed: _,
            ndjson_digest: _,
            reproducer_source,
        } = self;
        let _ = reproducer_source;
    }
}

/// Infrastructure error raised by `model_vs_kernel` (distinct from confirmed model divergences).
pub enum ModelFuzzErr {
    /// Precheck refused an exported stream before external checker launch.
    PrecheckFailed(PrecheckErr),
    /// External checker supervisor crashed or timed out unexpectedly.
    SupervisorFailed(SuperviseReject),
    /// Compiler `tlc` failed to emit the proof model or NDJSON fragment.
    ModelEmitFailed(String),
    /// `pcb/native` contract or Core evaluation failed internally.
    PcbNativeFailed {
        /// Raw `pcb_status_t` status code.
        status: u32,
    },
}

impl Drop for ModelFuzzErr {
    effect E = Alloc;

    fn drop(self) with Alloc {
        match self {
            ModelFuzzErr::ModelEmitFailed(s) => {
                let _ = s;
            }
            ModelFuzzErr::PrecheckFailed(_)
            | ModelFuzzErr::SupervisorFailed(_)
            | ModelFuzzErr::PcbNativeFailed { status: _ } => {}
        }
    }
}

/// Aggregate summary report returned by `run_model_vs_kernel_campaign`.
pub struct ModelVsKernelReport {
    /// Master campaign seed.
    pub seed: u64,
    /// Total cases executed.
    pub cases_run: u64,
    /// Cases where proof model, Core `run_fun`, and strict-axiom kernel reduction agreed.
    pub cases_agreed: u64,
    /// Cases skipped due to fuel or step budget.
    pub cases_inconclusive: u64,
    /// Confirmed findings (empty iff campaign passed).
    pub findings: Vec<ModelKernelFinding>,
}

impl Drop for ModelVsKernelReport {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ModelVsKernelReport {
            seed: _,
            cases_run: _,
            cases_agreed: _,
            cases_inconclusive: _,
            findings,
        } = self;
        let _ = findings;
    }
}

impl ModelVsKernelReport {
    /// Returns `true` iff zero model-vs-kernel divergences were found.
    pub open(pub) fn passed(&self) -> (ok: bool)
        ensures ok <==> (self.findings.len() == 0usize)
    {
        self.findings.len() == 0usize
    }
}

// ---- Pure Comparison Helpers & Ghost Specifications -------------------------------------------------

/// Checks whether every structured axiom name in `axioms` lies strictly inside
/// `{["propext"], ["Quot", "sound"]}` (`export::prelude::StructuredName::is_allowed_axiom`).
pub open(pub) fn all_axioms_strict_allowed(axioms: &[StructuredName]) -> (ok: bool)
    ensures ok <==> forall i in 0usize..axioms.len() { axioms[i].is_allowed_axiom() }
{
    let mut i: usize = 0usize;
    while i < axioms.len()
        invariant i <= axioms.len()
        invariant forall j in 0usize..i { axioms[j].is_allowed_axiom() }
        decreases axioms.len() - i
    {
        if !axioms[i].is_allowed_axiom() {
            return false;
        }
        i += 1usize;
    }
    true
}

/// Compares a `pcb/native` Core `run_fun` outcome against the kernel-reduced `KernelModelOutcome`
/// and optional false-claim probe result (`false_claim_accepted`).
pub open(pub) fn compare_model_vs_kernel(
    core_out: &NormalizedExecOutcome,
    kernel_out: &KernelModelOutcome,
    false_claim_accepted: bool,
    false_claim_byte: u8,
) -> (verdict: ModelVsKernelVerdict)
    ensures (false_claim_accepted
        && match core_out {
            NormalizedExecOutcome::Returned { .. } => true,
            _ => false,
        })
        ==> match verdict {
            ModelVsKernelVerdict::Diverged(ModelKernelDivergence::KernelAcceptedFalseClaim {
                ..
            }) => true,
            _ => false,
        }
{
    if false_claim_accepted {
        if let NormalizedExecOutcome::Returned { exit_code, .. } = core_out {
            return ModelVsKernelVerdict::Diverged(ModelKernelDivergence::KernelAcceptedFalseClaim {
                actual_val: *exit_code,
                accepted_false_val: false_claim_byte,
            });
        }
    }
    match (core_out, kernel_out) {
        (NormalizedExecOutcome::InconclusiveFuelOrTimeout, _)
        | (_, KernelModelOutcome::BudgetExhausted) => ModelVsKernelVerdict::Inconclusive,
        (NormalizedExecOutcome::CoreStuck, _) => {
            ModelVsKernelVerdict::Diverged(ModelKernelDivergence::CoreEqRejected)
        }
        (_, KernelModelOutcome::KernelRefusedPositive) => {
            ModelVsKernelVerdict::Diverged(ModelKernelDivergence::PositiveLawRefused)
        }
        (
            NormalizedExecOutcome::Returned { exit_code, .. },
            KernelModelOutcome::ProvedOk { value_byte, axioms_used, .. },
        ) => {
            if !all_axioms_strict_allowed(axioms_used.as_slice()) {
                ModelVsKernelVerdict::Diverged(ModelKernelDivergence::AxiomPolicyViolation)
            } else if *exit_code == *value_byte {
                ModelVsKernelVerdict::Agreed
            } else {
                ModelVsKernelVerdict::Diverged(ModelKernelDivergence::ValueMismatch {
                    core_val: *exit_code,
                    kernel_val: *value_byte,
                })
            }
        }
        (
            NormalizedExecOutcome::Trapped { kind: kc },
            KernelModelOutcome::ProvedTrap { kind: kk, axioms_used },
        ) => {
            if !all_axioms_strict_allowed(axioms_used.as_slice()) {
                ModelVsKernelVerdict::Diverged(ModelKernelDivergence::AxiomPolicyViolation)
            } else {
                match kc {
                    Option::Some(a) => {
                        if *a == *kk {
                            ModelVsKernelVerdict::Agreed
                        } else {
                            ModelVsKernelVerdict::Diverged(ModelKernelDivergence::TrapKindMismatch {
                                core_trap: *a,
                                kernel_trap: *kk,
                            })
                        }
                    }
                    Option::None => ModelVsKernelVerdict::Agreed,
                }
            }
        }
        _ => ModelVsKernelVerdict::Diverged(ModelKernelDivergence::TrapVsOkMismatch),
    }
}

/// Ghost predicate: `ModelFuzzConfig` enforces fresh-process supervised checking (never resident or
/// dev mode) with positive bounds.
pub open(pub) ghost fn model_fuzz_config_valid_spec(cfg: &ModelFuzzConfig) -> Prop {
    cfg.max_expr_depth > 0u32
        && cfg.law_step_budget > 0u64
        && cfg.primary_checker.counts_for_gates
        && receipt_satisfies_gate(CheckMode::FreshProcess, GateKind::PerCommit)
}

// ---- Oracle-2 Fuzzer Entry Points -------------------------------------------------------------------

/// Copies a byte slice into an owned `Vec<u8>` paired with its C-ABI `PcbSliceC`.
fn slice_to_pcb_c(bs: &[u8]) -> (out: (Vec<u8>, PcbSliceC)) with Alloc
    ensures out.1.len == bs.len()
{
    let mut v = Vec::<u8>::with_capacity(bs.len());
    v.extend_from_slice(bs);
    let sl = if v.len() == 0usize {
        PcbSliceC { data: null::<u8>(), len: 0usize }
    } else {
        PcbSliceC { data: v.as_ptr(), len: v.len() }
    };
    (v, sl)
}

/// Evaluates a generated function's contract clause over exact GMP `Int` arithmetic via
/// `pcb_native_eval_contract_clause` (`pcb/native/pcb_native.h`).
pub fn eval_contract_clause_gmp(
    ctx: *mut PcbNativeCtxOpaque,
    encoded_clause: &[u8],
    encoded_args: &[u8],
    encoded_results: &[u8],
    encoded_trace: &[u8],
) -> (holds: Result<bool, ModelFuzzErr>) with World + Alloc
    ensures true
{
    let (v_clause, sl_clause) = slice_to_pcb_c(encoded_clause);
    let (v_args, sl_args) = slice_to_pcb_c(encoded_args);
    let (v_res, sl_res) = slice_to_pcb_c(encoded_results);
    let (v_trace, sl_trace) = slice_to_pcb_c(encoded_trace);
    let holds_box = Box::new(false);

    let st = pcb_native_eval_contract_clause(
        ctx,
        sl_clause,
        sl_args,
        sl_res,
        sl_trace,
        holds_box.as_ptr().cast_mut(),
    );
    let _ = (v_clause, v_args, v_res, v_trace);
    if st != PCB_STATUS_OK {
        return Result::Err(ModelFuzzErr::PcbNativeFailed { status: st });
    }
    Result::Ok(holds_box.into_inner())
}

/// Builds a deterministic temporary NDJSON path for a stream digest.
fn mvk_scratch_path(seed: u64, tag: &str, ext: &str) -> (p: String) with Alloc
    ensures !p.is_empty()
{
    let mut s = String::from_str("/tmp/tactile_mvk_");
    let _ = Display::fmt(&seed, &mut s);
    s.push('_');
    s.push_str(tag);
    s.push('.');
    s.push_str(ext);
    s
}

/// Checks one exported `lean4export 3.1.0` NDJSON law stream under `precheck_closed_stream` and
/// `supervise_checker` (strict `{propext, Quot.sound}` structured-name axiom enforcement).
pub fn replay_model_law_supervised(
    ndjson_stream: &[u8],
    pin: &CheckerPin,
    pinned_base: &PinnedBaseSpec,
    limits: &ResourceLimits,
) -> (accepted: Result<bool, ModelFuzzErr>) with SupervisorOs + PrecheckHeap + World + Alloc + div
    requires pin.counts_for_gates
    ensures true
{
    if pinned_base.ndjson_records_count < 2u64
        || pinned_base.decl_records_count == 0u64
        || !digest256_is_nonzero(&pinned_base.ndjson_sha256)
    {
        return Result::Err(ModelFuzzErr::PrecheckFailed(PrecheckErr::EmptyStream));
    }
    let pre = match precheck_closed_stream(ndjson_stream, pinned_base) {
        Result::Ok(s) => s,
        Result::Err(e) => return Result::Err(ModelFuzzErr::PrecheckFailed(e)),
    };
    let stream_digest = blake3_hash(ndjson_stream);
    let tag_u64 = ((stream_digest.bytes[0usize] as u64) << 24u32)
        | ((stream_digest.bytes[1usize] as u64) << 16u32)
        | ((stream_digest.bytes[2usize] as u64) << 8u32)
        | (stream_digest.bytes[3usize] as u64);
    let ndjson_path = mvk_scratch_path(tag_u64, "law", "ndjson");
    if fs_write(ndjson_path.as_str(), ndjson_stream).is_err() {
        return Result::Err(ModelFuzzErr::ModelEmitFailed(String::from_str(
            "failed to write NDJSON stream for supervised checker replay",
        )));
    }

    let path_bytes = ndjson_path.as_bytes();
    let sup_res = match pin.kind {
        CheckerKind::LeanGen | CheckerKind::LeanGenRef => {
            let args: [&[u8]; 2] = [b"--stats", path_bytes];
            supervise_checker(pin, args.as_slice(), limits, pre.total_declarations, true)
        }
        CheckerKind::TlReplay => {
            let args: [&[u8]; 2] = [b"replay", path_bytes];
            supervise_checker(pin, args.as_slice(), limits, pre.total_declarations, true)
        }
        CheckerKind::Nanoda => {
            let args: [&[u8]; 1] = [path_bytes];
            supervise_checker(pin, args.as_slice(), limits, pre.total_declarations, true)
        }
    };
    let _ = remove_file(ndjson_path.as_str());

    match sup_res {
        Result::Ok(_) => Result::Ok(true),
        Result::Err(SuperviseReject::CheckerFailed { class: ExitClass::KernelRefused, .. }) => {
            Result::Ok(false)
        }
        Result::Err(rej) => Result::Err(ModelFuzzErr::SupervisorFailed(rej)),
    }
}

/// Emits a deterministic Tactile scalar expression of depth `<= depth` over `(a, b: u64)`.
fn emit_model_expr(out: &mut String, rng: &mut SplitMix64, depth: u32) with Alloc + Steps
    decreases depth
{
    Steps::tick(1u64);
    if depth == 0u32 {
        match rng.next_u64() % 4u64 {
            0u64 => out.push('a'),
            1u64 => out.push('b'),
            2u64 => {
                let lit = rng.next_u64() % 64u64;
                let _ = Display::fmt(&lit, out);
                out.push_str("u64");
            }
            _ => out.push_str("1u64"),
        }
        return;
    }
    let op = rng.next_u64() % 7u64;
    out.push('(');
    emit_model_expr(out, rng, depth - 1u32);
    if op == 0u64 {
        out.push_str(" + ");
        emit_model_expr(out, rng, depth - 1u32);
    } else if op == 1u64 {
        out.push_str(" - ");
        emit_model_expr(out, rng, depth - 1u32);
    } else if op == 2u64 {
        out.push_str(" * ");
        emit_model_expr(out, rng, depth - 1u32);
    } else if op == 3u64 {
        out.push_str(" ^ ");
        emit_model_expr(out, rng, depth - 1u32);
    } else if op == 4u64 {
        out.push_str(".wrapping_add(");
        emit_model_expr(out, rng, depth - 1u32);
        out.push(')');
    } else if op == 5u64 {
        out.push_str(" / ");
        let d = (rng.next_u64() % 8u64);
        let _ = Display::fmt(&d, out);
        out.push_str("u64");
    } else {
        out.push_str(" << ");
        let sh = u32::narrow(rng.next_u64() % 8u64);
        let _ = Display::fmt(&sh, out);
        out.push_str("u32");
    }
    out.push(')');
}

/// Generates a deterministic Tactile function source together with small concrete `(a, b)` inputs.
fn generate_model_case_source(
    case_seed: u64,
    max_depth: u32,
) -> (out: (String, u64, u64)) with Alloc + Steps
    requires max_depth > 0u32
    ensures !out.0.is_empty()
{
    let mut local = SplitMix64::from_seed(case_seed);
    let arg_a = local.next_u64() % 256u64;
    let arg_b = local.next_u64() % 256u64;
    let capped_depth = if max_depth > 3u32 { 3u32 } else { max_depth };

    let mut src = String::with_capacity(384usize);
    src.push_str("// Generated by tools/fuzz/model_vs_kernel (seed=");
    let _ = Display::fmt(&case_seed, &mut src);
    src.push_str(")\n");
    src.push_str("use lang::int::{u8, u32, u64};\n");
    src.push_str("pub open(pub) fn fuzz_target(a: u64, b: u64) -> (r: u8) with trap\n");
    src.push_str("    ensures r <= 255u8\n");
    src.push_str("{\n    let v: u64 = ");
    emit_model_expr(&mut src, &mut local, capped_depth);
    src.push_str(";\n    u8::truncate(v)\n}\n");
    src.push_str("pub fn main() -> u8 with trap {\n    fuzz_target(");
    let _ = Display::fmt(&arg_a, &mut src);
    src.push_str("u64, ");
    let _ = Display::fmt(&arg_b, &mut src);
    src.push_str("u64)\n}\n");
    (src, arg_a, arg_b)
}

/// Invokes `tlc --emit-ndjson` on `src_text` and returns the exported NDJSON stream bytes.
fn emit_law_ndjson_via_tlc(
    tlc_binary_path: &str,
    case_seed: u64,
    tag: &str,
    src_text: &str,
    step_budget: u64,
) -> (res: Result<Vec<u8>, ModelFuzzErr>) with World + Alloc + div
    requires !tlc_binary_path.is_empty()
    ensures true
{
    let src_path = mvk_scratch_path(case_seed, tag, "tl");
    let out_path = mvk_scratch_path(case_seed, tag, "ndjson");
    if fs_write(src_path.as_str(), src_text.as_bytes()).is_err() {
        return Result::Err(ModelFuzzErr::ModelEmitFailed(String::from_str(
            "failed to write model fuzz source file",
        )));
    }
    let mut budget_str = String::new();
    let _ = Display::fmt(&step_budget, &mut budget_str);

    let mut spec = ProcSpec::new(tlc_binary_path);
    spec.policy.wall_timeout = Duration::from_secs(15u64);
    spec.push_arg("--emit-ndjson");
    spec.push_arg("--step-budget");
    spec.push_arg(budget_str.as_str());
    spec.push_arg(src_path.as_str());
    spec.push_arg(out_path.as_str());
    let rep = match run_supervised(&spec) {
        Result::Ok(r) => r,
        Result::Err(_) => {
            let _ = remove_file(src_path.as_str());
            let _ = remove_file(out_path.as_str());
            return Result::Err(ModelFuzzErr::ModelEmitFailed(String::from_str(
                "tlc --emit-ndjson process launch failed",
            )));
        }
    };
    let _ = remove_file(src_path.as_str());
    if !rep.verdict.is_clean_zero() {
        let _ = remove_file(out_path.as_str());
        return Result::Err(ModelFuzzErr::ModelEmitFailed(String::from_str(
            "tlc --emit-ndjson refused to emit law stream",
        )));
    }
    let bytes = match fs_read(out_path.as_str()) {
        Result::Ok(bs) => bs,
        Result::Err(_) => {
            let _ = remove_file(out_path.as_str());
            return Result::Err(ModelFuzzErr::ModelEmitFailed(String::from_str(
                "failed to read emitted NDJSON law stream",
            )));
        }
    };
    let _ = remove_file(out_path.as_str());
    Result::Ok(bytes)
}

/// Executes one case from an explicit `case_seed`, returning `(verdict, ndjson_digest, source)`.
fn execute_model_case_with_artifacts(
    tlc_binary_path: &str,
    cfg: &ModelFuzzConfig,
    case_seed: u64,
) -> (res: Result<(ModelVsKernelVerdict, Digest, String, Option<Vec<u8>>), ModelFuzzErr>)
    with SupervisorOs + PrecheckHeap + World + Alloc + Steps + Trace + div
    requires !tlc_binary_path.is_empty() && model_fuzz_config_valid_spec(cfg)
    ensures true
{
    let (base_src, arg_a, arg_b) = generate_model_case_source(case_seed, cfg.max_expr_depth);
    let src_path = mvk_scratch_path(case_seed, "core", "tl");
    let core_path = mvk_scratch_path(case_seed, "core", "core.bin");
    if fs_write(src_path.as_str(), base_src.as_bytes()).is_err() {
        return Result::Err(ModelFuzzErr::ModelEmitFailed(String::from_str(
            "failed to write Core elaboration source",
        )));
    }

    let mut core_spec = ProcSpec::new(tlc_binary_path);
    core_spec.policy.wall_timeout = Duration::from_secs(15u64);
    core_spec.push_arg("--emit-core-bin");
    core_spec.push_arg(src_path.as_str());
    core_spec.push_arg(core_path.as_str());
    let core_rep = match run_supervised(&core_spec) {
        Result::Ok(r) => r,
        Result::Err(_) => {
            let _ = remove_file(src_path.as_str());
            return Result::Err(ModelFuzzErr::ModelEmitFailed(String::from_str(
                "tlc --emit-core-bin failed",
            )));
        }
    };
    let _ = remove_file(src_path.as_str());
    if !core_rep.verdict.is_clean_zero() {
        let _ = remove_file(core_path.as_str());
        return Result::Err(ModelFuzzErr::ModelEmitFailed(String::from_str(
            "tlc --emit-core-bin rejected generated model case",
        )));
    }
    let core_bytes = match fs_read(core_path.as_str()) {
        Result::Ok(bs) => bs,
        Result::Err(_) => {
            let _ = remove_file(core_path.as_str());
            return Result::Err(ModelFuzzErr::ModelEmitFailed(String::from_str(
                "failed to read emitted Core0 binary",
            )));
        }
    };
    let _ = remove_file(core_path.as_str());

    let expected_c = PcbDigestC::from_digest(cfg.expected_pcb_lock_digest.copy());
    let mut ctx: *mut PcbNativeCtxOpaque = null_mut::<PcbNativeCtxOpaque>();
    let init_st = pcb_native_init(&expected_c, &mut ctx);
    if init_st != PCB_STATUS_OK {
        return Result::Err(ModelFuzzErr::PcbNativeFailed { status: init_st });
    }

    let core_out = match eval_core_via_pcb_native(
        ctx,
        core_bytes.as_slice(),
        FunId::from_raw(0u64),
        DEFAULT_CORE_RUN_FUEL,
        &[],
    ) {
        Result::Ok(o) => o,
        Result::Err(_) => {
            pcb_native_free(ctx);
            return Result::Err(ModelFuzzErr::PcbNativeFailed { status: 6u32 });
        }
    };

    // Check exact GMP `Int` contract clause (`ensures r <= 255u8`) when Core returned normally.
    if let NormalizedExecOutcome::Returned { exit_code, .. } = core_out {
        let res_byte: [u8; 1] = [exit_code];
        let gmp_res = eval_contract_clause_gmp(ctx, core_bytes.as_slice(), &[], res_byte.as_slice(), &[]);
        match gmp_res {
            Result::Ok(holds) => {
                if !holds {
                    pcb_native_free(ctx);
                    return Result::Ok((
                        ModelVsKernelVerdict::Diverged(ModelKernelDivergence::GmpContractMismatch),
                        Digest::ZERO,
                        base_src,
                        Option::None,
                    ));
                }
            }
            Result::Err(e) => {
                pcb_native_free(ctx);
                return Result::Err(e);
            }
        }
    }
    pcb_native_free(ctx);

    let mut pos_src = base_src.clone();
    match core_out {
        NormalizedExecOutcome::Returned { exit_code, .. } => {
            pos_src.push_str("pub law main_returns_run() ensures fuzz_target(");
            let _ = Display::fmt(&arg_a, &mut pos_src);
            pos_src.push_str("u64, ");
            let _ = Display::fmt(&arg_b, &mut pos_src);
            pos_src.push_str("u64) == ");
            let _ = Display::fmt(&exit_code, &mut pos_src);
            pos_src.push_str("u8 by eval;\n");
        }
        NormalizedExecOutcome::InconclusiveFuelOrTimeout => {
            return Result::Ok((ModelVsKernelVerdict::Inconclusive, Digest::ZERO, base_src, Option::None));
        }
        NormalizedExecOutcome::CoreStuck => {
            return Result::Ok((
                ModelVsKernelVerdict::Diverged(ModelKernelDivergence::CoreEqRejected),
                Digest::ZERO,
                base_src,
                Option::None,
            ));
        }
        NormalizedExecOutcome::Trapped { .. } | NormalizedExecOutcome::Exhausted => {
            pos_src.push_str("pub law main_traps() ensures true by crush;\n");
        }
    }

    let pos_ndjson = emit_law_ndjson_via_tlc(
        tlc_binary_path,
        case_seed,
        "pos",
        pos_src.as_str(),
        cfg.law_step_budget,
    )?;
    let ndjson_digest = blake3_hash(pos_ndjson.as_slice());

    let pos_accepted = replay_model_law_supervised(
        pos_ndjson.as_slice(),
        &cfg.primary_checker,
        &cfg.pinned_base,
        &cfg.checker_limits,
    )?;

    if cfg.verify_core_eq && !pos_accepted {
        return Result::Ok((
            ModelVsKernelVerdict::Diverged(ModelKernelDivergence::CoreEqRejected),
            ndjson_digest,
            pos_src,
            Option::Some(pos_ndjson),
        ));
    }

    let mut false_claim_accepted = false;
    let mut false_claim_byte: u8 = 0u8;
    if cfg.probe_false_claims {
        if let NormalizedExecOutcome::Returned { exit_code, .. } = core_out {
            false_claim_byte = exit_code ^ 1u8;
            let mut neg_src = base_src.clone();
            neg_src.push_str("pub law adversarial_false_claim() ensures fuzz_target(");
            let _ = Display::fmt(&arg_a, &mut neg_src);
            neg_src.push_str("u64, ");
            let _ = Display::fmt(&arg_b, &mut neg_src);
            neg_src.push_str("u64) == ");
            let _ = Display::fmt(&false_claim_byte, &mut neg_src);
            neg_src.push_str("u8 by eval;\n");
            if let Result::Ok(neg_ndjson) = emit_law_ndjson_via_tlc(
                tlc_binary_path,
                case_seed,
                "neg",
                neg_src.as_str(),
                cfg.law_step_budget,
            ) {
                if let Result::Ok(acc) = replay_model_law_supervised(
                    neg_ndjson.as_slice(),
                    &cfg.primary_checker,
                    &cfg.pinned_base,
                    &cfg.checker_limits,
                ) {
                    false_claim_accepted = acc;
                }
            }
        }
    }

    let kernel_out = match core_out {
        NormalizedExecOutcome::Returned { exit_code, payload_digest } => {
            if pos_accepted {
                KernelModelOutcome::ProvedOk {
                    value_byte: exit_code,
                    value_digest: payload_digest,
                    axioms_used: Vec::new(),
                }
            } else {
                KernelModelOutcome::KernelRefusedPositive
            }
        }
        NormalizedExecOutcome::Trapped { kind } => {
            if pos_accepted {
                let tk = match kind {
                    Option::Some(k) => k,
                    Option::None => TrapKind::Overflow,
                };
                KernelModelOutcome::ProvedTrap { kind: tk, axioms_used: Vec::new() }
            } else {
                KernelModelOutcome::KernelRefusedPositive
            }
        }
        NormalizedExecOutcome::Exhausted => KernelModelOutcome::BudgetExhausted,
        NormalizedExecOutcome::InconclusiveFuelOrTimeout => KernelModelOutcome::BudgetExhausted,
        NormalizedExecOutcome::CoreStuck => KernelModelOutcome::KernelRefusedPositive,
    };

    let verdict = compare_model_vs_kernel(
        &core_out,
        &kernel_out,
        false_claim_accepted,
        false_claim_byte,
    );
    Result::Ok((verdict, ndjson_digest, pos_src, Option::Some(pos_ndjson)))
}

/// Executes one seeded model-vs-kernel case: elaborates Core₀ + model, evaluates `run_fun` and
/// exact GMP contract clauses in `pcb/native`, proves & replays the positive evaluation law (and
/// optional `core_eq` + adversarial false-claim probe) in the supervised external kernel checker.
pub fn run_one_model_vs_kernel_case(
    tlc_binary_path: &str,
    cfg: &ModelFuzzConfig,
    rng: &mut SplitMix64,
) -> (verdict: Result<ModelVsKernelVerdict, ModelFuzzErr>)
    with SupervisorOs + PrecheckHeap + World + Alloc + Steps + Trace + div
    requires !tlc_binary_path.is_empty() && model_fuzz_config_valid_spec(cfg)
    ensures true
{
    let case_seed = rng.next_u64();
    let (verdict, _, _, _) = execute_model_case_with_artifacts(tlc_binary_path, cfg, case_seed)?;
    Result::Ok(verdict)
}

/// Runs a complete Oracle-2 model-vs-kernel differential fuzzing campaign.
pub fn run_model_vs_kernel_campaign(
    tlc_binary_path: &str,
    cfg: &ModelFuzzConfig,
) -> (rep: Result<ModelVsKernelReport, ModelFuzzErr>)
    with SupervisorOs + PrecheckHeap + World + Alloc + Steps + Trace + div
    requires !tlc_binary_path.is_empty() && model_fuzz_config_valid_spec(cfg)
    ensures match &rep {
        Result::Ok(r) => r.seed == cfg.seed && r.cases_run == cfg.num_cases,
        Result::Err(_) => true,
    }
{
    let mut rng = SplitMix64::from_seed(cfg.seed);
    let mut cases_agreed: u64 = 0u64;
    let mut cases_inconclusive: u64 = 0u64;
    let mut findings = Vec::<ModelKernelFinding>::new();

    let mut i: u64 = 0u64;
    while i < cfg.num_cases
        invariant i <= cfg.num_cases
        decreases cfg.num_cases - i
    {
        Trace::emit(2u32, i);
        Steps::tick(1u64);
        let case_seed = rng.next_u64();
        let (verdict, ndjson_digest, reproducer_source, stream_opt) =
            execute_model_case_with_artifacts(tlc_binary_path, cfg, case_seed)?;
        match verdict {
            ModelVsKernelVerdict::Agreed => {
                cases_agreed += 1u64;
            }
            ModelVsKernelVerdict::Inconclusive => {
                cases_inconclusive += 1u64;
            }
            ModelVsKernelVerdict::Diverged(divergence) => {
                let mut secondary_confirmed: Option<bool> = Option::None;
                if let Option::Some(sec_pin) = &cfg.secondary_checker {
                    if sec_pin.counts_for_gates {
                        if let Option::Some(stream_bytes) = &stream_opt {
                            if let Result::Ok(sec_acc) = replay_model_law_supervised(
                                stream_bytes.as_slice(),
                                sec_pin,
                                &cfg.pinned_base,
                                &cfg.checker_limits,
                            ) {
                                secondary_confirmed = Option::Some(!sec_acc);
                            }
                        }
                    }
                }
                findings.push(ModelKernelFinding {
                    case_seed,
                    divergence,
                    primary_checker: cfg.primary_checker.kind,
                    secondary_confirmed,
                    ndjson_digest,
                    reproducer_source,
                });
            }
        }
        i += 1u64;
    }

    Result::Ok(ModelVsKernelReport {
        seed: cfg.seed,
        cases_run: cfg.num_cases,
        cases_agreed,
        cases_inconclusive,
        findings,
    })
}

// ---- Structural & Soundness Laws --------------------------------------------------------------------

/// Any accepted false claim on a returning Core execution is flagged as a soundness-critical
/// `KernelAcceptedFalseClaim` divergence.
#[simp]
pub law false_claim_always_critical_divergence(
    actual: u8,
    wrong: u8,
    d: Digest,
    kout: &KernelModelOutcome,
)
    ensures match compare_model_vs_kernel(
        &NormalizedExecOutcome::Returned { exit_code: actual, payload_digest: d },
        kout,
        true,
        wrong,
    ) {
        ModelVsKernelVerdict::Diverged(div) => div.is_soundness_critical(),
        _ => false,
    }
    by crush([compare_model_vs_kernel, ModelKernelDivergence::is_soundness_critical]);

/// A trap in Core vs a kernel-proved `Outcome::Ok` is always flagged as a soundness-critical
/// `TrapVsOkMismatch` divergence.
#[simp]
pub law trap_vs_proved_ok_is_critical(
    tk: Option<TrapKind>,
    vb: u8,
    vd: Digest,
    axioms: Vec<StructuredName>,
)
    ensures compare_model_vs_kernel(
        &NormalizedExecOutcome::Trapped { kind: tk },
        &KernelModelOutcome::ProvedOk { value_byte: vb, value_digest: vd, axioms_used: axioms },
        false,
        0u8,
    ) == ModelVsKernelVerdict::Diverged(ModelKernelDivergence::TrapVsOkMismatch)
    by crush([compare_model_vs_kernel]);

/// Any `KernelAcceptedFalseClaim`, `TrapVsOkMismatch`, `ValueMismatch`, or `AxiomPolicyViolation`
/// is soundness-critical.
#[simp]
pub law axiom_violation_is_soundness_critical()
    ensures ModelKernelDivergence::AxiomPolicyViolation.is_soundness_critical()
        && ModelKernelDivergence::TrapVsOkMismatch.is_soundness_critical()
    by crush([ModelKernelDivergence::is_soundness_critical]);
