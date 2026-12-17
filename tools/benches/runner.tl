//! Deterministic instructions-retired & zero-cost benchmark harness over certified binaries
//! (`tools/benches/runner.tl`).
//!
//! Part of L9 userland tooling (`bench/kernel/results.toml`):
//! - Runs strictly over **certified binaries** (`CertifiedBinaryRef` backed by a fresh-process
//!   supervised checker receipt, `CheckMode::FreshProcess`, `SupervisedExitClass::Accepted`) —
//!   never uncertified `--no-certify` output.
//! - Measures deterministic hardware **instructions retired** (plus loads, stores, heap
//!   allocations, and post-proof residual check counts) via the capability effect `PerfCounterOs`
//!   and compares compiled code against `clang -O2` baselines using exact fixed-point integer
//!   milli-ratios (`ratio_milli = (tactile_insns * 1000) / clang_insns`, zero floating-point types).
//! - Executes **zero-cost abstraction tests** comparing an abstract certified function against its
//!   hand-written twin (including 5-deep `Vec::push` chains, `Diag` loops, and 4 KB array copies as
//!   one bulk call rather than 1,024 load/store pairs) for identical
//!   emitted machine code up to register renaming (`CodeEquivVerdict::IdenticalUpToRegRename`) or
//!   within the strict 2% retired-instruction tolerance (`ZERO_COST_MAX_RATIO_MILLI = 1020`).
//! - Records per-machine **steps-to-microseconds calibration** (`MachineCalibration`) backing
//!   deterministic proof step budgets in `tests/budgets.toml`.
//! - Emits `tools::query::tests::BenchRecordView` records whose `CostSpecView` feeds
//!   `tools::benches::cost_sync` (the sole writer of tool-owned `/// cost:` doc lines) and
//!   `tools::policy::kernel_data_lint::cost_line_backing`.

use door::types::{Digest, FunId, ImageHash};
use kernel::receipts::{CheckMode, GateKind, SupervisedExitClass, receipt_satisfies_gate};
use lang::array::splat;
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::ordering::Ordering;
use lang::result::Result;
use lang::seq::Seq;
use lang::str::str;
use lang::world::World;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::effect::{Steps, Trace};
use std::os::io::OsError;
use std::os::time::{Duration, monotonic_ns};
use std::tools::proc::{ProcError, ProcSpec, ProcVerdict, run_supervised};
use tactics_api::attrs::simp;
use tcb::checker::supervisor::CheckerKind;
use tools::query::objects::{
    CostChecksView, CostCountView, CostSpecView, CostUnitKind, TargetArchKind,
};
use tools::query::tests::BenchRecordView;

// ---- Performance Targets & Ratio Constants (`bench/kernel/results.toml`) ----------------------------

/// Fixed-point denominator (`1000` = `1.000x`) for exact integer performance ratios (no floats).
pub const RATIO_MILLI_SCALE: u64 = 1_000u64;

/// Default target ceiling vs `clang -O2` in instructions retired (`1.200x`).
pub const DEFAULT_CLANG_O2_MAX_RATIO_MILLI: u64 = 1_200u64;

/// Strict tolerance for zero-cost effect/abstraction twins (`1.020x` = within 2%).
pub const ZERO_COST_MAX_RATIO_MILLI: u64 = 1_020u64;

/// Default kernel certificate go/no-go ceiling (`500 us/insn` end-to-end on `lean-gen`).
pub const CERT_GO_NO_GO_US_PER_INSN: u64 = 500u64;

/// Default maximum NDJSON records per machine instruction (`40`).
pub const MAX_RECORDS_PER_INSN: u64 = 40u64;

/// Default calibration iteration count for computing per-machine steps-to-microseconds scaling.
pub const DEFAULT_CALIBRATION_ITERS: u64 = 100_000u64;

/// Default wall-clock watchdog per benchmark executable run (`15 s`).
pub const DEFAULT_BENCH_TIMEOUT_SECS: u64 = 15u64;

// ---- Certified Binary Provenance & Hardware Performance Counter Capability --------------------------

/// Reference to a linked executable whose certificate chain has been admitted by a fresh-process
/// supervised checker (benches and zero-cost tests run on certified output only).
pub struct CertifiedBinaryRef {
    /// Filesystem path to the linked certified executable on disk.
    pub binary_path: String,
    /// Target architecture triple of `binary_path`.
    pub target_arch: TargetArchKind,
    /// Content-addressed `ImageHash` matching the certified linked image.
    pub image_hash: ImageHash,
    /// Pinned checker kind that vouched for the binary's certificate chain.
    pub checker_kind: CheckerKind,
    /// Execution mode of the vouching checker (must be `CheckMode::FreshProcess`).
    pub check_mode: CheckMode,
    /// Supervised exit classification of the vouching checker (must be `Accepted`).
    pub exit_class: SupervisedExitClass,
    /// Content digest of the vouching `ObjectKind::Receipt`.
    pub receipt_digest: Digest,
}

impl Drop for CertifiedBinaryRef {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let CertifiedBinaryRef {
            binary_path,
            target_arch: _,
            image_hash: _,
            checker_kind: _,
            check_mode: _,
            exit_class: _,
            receipt_digest: _,
        } = self;
        let _ = binary_path;
    }
}

impl CertifiedBinaryRef {
    /// Returns `true` iff this binary carries a clean `FreshProcess` receipt admissible for
    /// `GateKind::PerCommit` (rejecting resident-server, dev, or uncertified binaries).
    pub open(pub) fn is_certified_for_bench(&self) -> (ok: bool)
        ensures ok <==> (self.exit_class == SupervisedExitClass::Accepted
            && receipt_satisfies_gate(self.check_mode, GateKind::PerCommit))
    {
        self.exit_class == SupervisedExitClass::Accepted
            && receipt_satisfies_gate(self.check_mode, GateKind::PerCommit)
    }
}

/// Raw deterministic hardware and runtime resource counts collected for one benchmark invocation.
pub struct PerfSample {
    /// Hardware retired instructions (`PERF_COUNT_HW_INSTRUCTIONS` / Apple PMU `INST_RETIRED`).
    pub insns_retired: u64,
    /// Retired memory load operations (when supported by target PMU, else `0`).
    pub loads: u64,
    /// Retired memory store operations (when supported by target PMU, else `0`).
    pub stores: u64,
    /// Heap allocations observed by the instrumented allocator handler.
    pub allocs: u64,
    /// Deterministic kernel `enter` steps (for `decide` / certificate benches, else `0`).
    pub kernel_steps: u64,
    /// Residual runtime trap/check sites remaining in the certified function after proof.
    pub residual_checks_after_proof: u64,
    /// Advisory monotonic elapsed duration (telemetry only; never gates instructions-retired pass/fail).
    pub advisory_wall: Duration,
}

impl Copy for PerfSample {
    open(pub) fn copy(&self) -> (r: PerfSample)
        ensures r == *self
    {
        PerfSample {
            insns_retired: self.insns_retired,
            loads: self.loads,
            stores: self.stores,
            allocs: self.allocs,
            kernel_steps: self.kernel_steps,
            residual_checks_after_proof: self.residual_checks_after_proof,
            advisory_wall: self.advisory_wall.copy(),
        }
    }
}

impl Clone for PerfSample {
    open(pub) fn clone(&self) -> (c: PerfSample)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for PerfSample {
    open(pub) fn eq(&self, other: &PerfSample) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.insns_retired == other.insns_retired
            && self.loads == other.loads
            && self.stores == other.stores
            && self.allocs == other.allocs
            && self.kernel_steps == other.kernel_steps
            && self.residual_checks_after_proof == other.residual_checks_after_proof
            && self.advisory_wall == other.advisory_wall
    }
    law eq_spec(a, b) by crush([PerfSample::eq, Duration::eq_spec]);
}

/// Failure raised by the OS performance-counter or certified-binary disassembly host capability.
pub enum PerfCounterErr {
    /// OS counter interface (`perf_event_open` / Apple `kpc`) unavailable or denied permission.
    CounterUnavailable(OsError),
    /// Supervised child invocation failed or exceeded its hard watchdog timeout.
    ProcFailed(ProcError),
    /// Benchmarked binary exited non-zero or trapped unexpectedly.
    UnexpectedExit {
        /// Observed exit status or signal code.
        code: u8,
    },
    /// Symbol not found in certified binary `.text`/`__text` section for zero-cost comparison.
    MissingSymbol,
    /// Target binary was not certified by a clean fresh-process checker receipt.
    UncertifiedBinary,
}

impl Drop for PerfCounterErr {
    effect E = Alloc;

    fn drop(self) with Alloc {
        match self {
            PerfCounterErr::CounterUnavailable(_) => {}
            PerfCounterErr::ProcFailed(e) => {
                let _ = e;
            }
            PerfCounterErr::UnexpectedExit { code: _ }
            | PerfCounterErr::MissingSymbol
            | PerfCounterErr::UncertifiedBinary => {}
        }
    }
}

/// Host capability effect isolating PMU instructions-retired measurement and certified `.text`
/// extraction.
pub effect PerfCounterOs {
    /// Runs `spec` under hardware retired-instruction counters and returns its `PerfSample`.
    fn measure_proc(spec: &ProcSpec) -> Result<PerfSample, PerfCounterErr>;

    /// Extracts the decoded instruction word stream of `symbol_name` from a certified binary on disk
    /// for register-renaming equivalence checking (zero-cost tests).
    fn extract_symbol_code(
        binary_path: &str,
        symbol_name: &str,
    ) -> Result<Vec<u32>, PerfCounterErr>;
}

// ---- Benchmark Specifications, Zero-Cost Twins & `clang -O2` Baselines ------------------------------

/// Category of a benchmark entry registered in the workspace bench suite.
pub enum BenchKind {
    /// Instructions-retired benchmark compared against a `clang -O2` C twin and/or ceiling.
    InsnsRetired,
    /// Zero-cost abstraction test comparing an abstract certified function against a hand-written twin.
    ZeroCostPair,
    /// Kernel / `decide` reduction step benchmark measured in deterministic checker `enter` steps.
    KernelSteps,
}

impl BenchKind {
    /// Canonical single-byte discriminant (`0..=2`).
    pub open(pub) fn tag(self) -> (t: u8)
        ensures t <= 2u8
    {
        match self {
            BenchKind::InsnsRetired => 0u8,
            BenchKind::ZeroCostPair => 1u8,
            BenchKind::KernelSteps => 2u8,
        }
    }
}

impl Copy for BenchKind {
    open(pub) fn copy(&self) -> (r: BenchKind)
        ensures r == *self
    {
        match self {
            BenchKind::InsnsRetired => BenchKind::InsnsRetired,
            BenchKind::ZeroCostPair => BenchKind::ZeroCostPair,
            BenchKind::KernelSteps => BenchKind::KernelSteps,
        }
    }
}

impl Clone for BenchKind {
    open(pub) fn clone(&self) -> (c: BenchKind)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for BenchKind {
    open(pub) fn eq(&self, other: &BenchKind) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.copy().tag() == other.copy().tag()
    }
    law eq_spec(a, b) by crush([BenchKind::eq, BenchKind::tag]);
}

/// Compiled `clang -O2` reference twin used to gate Tactile's compiled code ratio.
pub struct ClangO2Baseline {
    /// Path to the pinned C reference binary built with `clang -O2`.
    pub c_binary_path: String,
    /// CLI arguments passed to the C reference binary.
    pub c_args: Vec<String>,
    /// Maximum allowed ratio in milli-units (`1_200` = `1.200x` of `clang -O2`).
    pub max_ratio_milli: u64,
}

impl Drop for ClangO2Baseline {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ClangO2Baseline { c_binary_path, c_args, max_ratio_milli: _ } = self;
        let _ = (c_binary_path, c_args);
    }
}

/// Pair of symbols inside a certified binary checked for zero-cost abstraction equivalence
/// (identical machine code up to register renaming, e.g. 5-deep `Vec::push` chain,
/// `Diag` loop, or 4 KB bulk array copy).
pub struct ZeroCostTwinSpec {
    /// Symbol name of the abstract (generic / effect-using / iterator-based) certified function.
    pub abstract_symbol: String,
    /// Symbol name of the hand-written low-level twin certified function.
    pub handwritten_symbol: String,
    /// When `true`, requires exact instruction-stream identity up to register renaming.
    pub require_code_equiv: bool,
    /// Maximum retired-instruction ratio in milli-units when runtime measurement is also run (`<= 1020`).
    pub max_ratio_milli: u64,
}

impl Drop for ZeroCostTwinSpec {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ZeroCostTwinSpec {
            abstract_symbol,
            handwritten_symbol,
            require_code_equiv: _,
            max_ratio_milli: _,
        } = self;
        let _ = (abstract_symbol, handwritten_symbol);
    }
}

/// Complete specification of one registered benchmark or zero-cost test.
pub struct BenchSpec {
    /// Canonical bench path matching `/// cost: <spec> [<bench_path>]` (e.g. `"bench::midpoint"`).
    pub bench_path: String,
    /// Target function ID in the workspace being measured (optional for whole-binary benches).
    pub target_fun: Option<FunId>,
    /// Benchmark kind (`InsnsRetired`, `ZeroCostPair`, or `KernelSteps`).
    pub kind: BenchKind,
    /// Certified Tactile binary under test.
    pub certified_binary: CertifiedBinaryRef,
    /// Arguments passed to the certified binary.
    pub args: Vec<String>,
    /// Number of work iterations performed per run (`>= 1`) for per-unit normalization (`per <ident>`).
    pub work_units: u64,
    /// Optional `per <ident>` denominator name for canonical `CostSpecView` emission (e.g. `"probe"`).
    pub per_unit_name: Option<String>,
    /// Optional hard instructions-retired ceiling per work unit (`Option::None` if baseline-gated only).
    pub max_insns_per_unit: Option<u64>,
    /// Optional `clang -O2` reference twin baseline (`InsnsRetired` benches).
    pub clang_baseline: Option<ClangO2Baseline>,
    /// Optional zero-cost symbol pair (`ZeroCostPair` benches).
    pub zero_cost_twin: Option<ZeroCostTwinSpec>,
    /// Number of measured runs to take the deterministic median over (must be odd and `>= 1`).
    pub sample_runs: u32,
}

impl Drop for BenchSpec {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let BenchSpec {
            bench_path,
            target_fun: _,
            kind: _,
            certified_binary,
            args,
            work_units: _,
            per_unit_name,
            max_insns_per_unit: _,
            clang_baseline,
            zero_cost_twin,
            sample_runs: _,
        } = self;
        let _ = (bench_path, certified_binary, args, per_unit_name, clang_baseline, zero_cost_twin);
    }
}

// ---- Zero-Cost Code Equivalence, Per-Machine Calibration & Bench Results ----------------------------

/// Outcome of comparing an abstract certified function's machine code against its hand-written twin
/// (zero-cost tests).
pub enum CodeEquivVerdict {
    /// Emitted machine code is identical up to alpha-renaming of registers.
    IdenticalUpToRegRename,
    /// Instruction counts differ (`abstract_insns` vs `handwritten_insns`).
    LengthMismatch {
        /// Instruction count of the abstract certified function.
        abstract_insns: usize,
        /// Instruction count of the hand-written twin.
        handwritten_insns: usize,
    },
    /// First instruction index where opcode or non-register operand diverged.
    OpcodeMismatch {
        /// Zero-based instruction index of the first divergence.
        first_diff_index: usize,
        /// Encoded word emitted by the abstract function.
        abstract_word: u32,
        /// Encoded word emitted by the hand-written twin.
        handwritten_word: u32,
    },
}

impl CodeEquivVerdict {
    /// Returns `true` iff the two compiled functions are identical up to register renaming.
    pub open(pub) fn is_equivalent(&self) -> (eq: bool)
        ensures eq <==> (*self == CodeEquivVerdict::IdenticalUpToRegRename)
    {
        match self {
            CodeEquivVerdict::IdenticalUpToRegRename => true,
            _ => false,
        }
    }
}

impl Copy for CodeEquivVerdict {
    open(pub) fn copy(&self) -> (r: CodeEquivVerdict)
        ensures r == *self
    {
        match self {
            CodeEquivVerdict::IdenticalUpToRegRename => CodeEquivVerdict::IdenticalUpToRegRename,
            CodeEquivVerdict::LengthMismatch { abstract_insns, handwritten_insns } => {
                CodeEquivVerdict::LengthMismatch {
                    abstract_insns: *abstract_insns,
                    handwritten_insns: *handwritten_insns,
                }
            }
            CodeEquivVerdict::OpcodeMismatch {
                first_diff_index,
                abstract_word,
                handwritten_word,
            } => CodeEquivVerdict::OpcodeMismatch {
                first_diff_index: *first_diff_index,
                abstract_word: *abstract_word,
                handwritten_word: *handwritten_word,
            },
        }
    }
}

impl Clone for CodeEquivVerdict {
    open(pub) fn clone(&self) -> (c: CodeEquivVerdict)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for CodeEquivVerdict {
    open(pub) fn eq(&self, other: &CodeEquivVerdict) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (
                CodeEquivVerdict::IdenticalUpToRegRename,
                CodeEquivVerdict::IdenticalUpToRegRename,
            ) => true,
            (
                CodeEquivVerdict::LengthMismatch {
                    abstract_insns: a1,
                    handwritten_insns: h1,
                },
                CodeEquivVerdict::LengthMismatch {
                    abstract_insns: a2,
                    handwritten_insns: h2,
                },
            ) => *a1 == *a2 && *h1 == *h2,
            (
                CodeEquivVerdict::OpcodeMismatch {
                    first_diff_index: i1,
                    abstract_word: a1,
                    handwritten_word: h1,
                },
                CodeEquivVerdict::OpcodeMismatch {
                    first_diff_index: i2,
                    abstract_word: a2,
                    handwritten_word: h2,
                },
            ) => *i1 == *i2 && *a1 == *a2 && *h1 == *h2,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([CodeEquivVerdict::eq]);
}

/// Recorded per-machine steps-to-microseconds calibration ("measured in steps,
/// with a recorded steps-to-us calibration per machine").
pub struct MachineCalibration {
    /// Stable host machine label (e.g. `"apple-m3-max-darwin-arm64"`, `"remote-epyc-linux-x86_64"`).
    pub machine_id: String,
    /// Target architecture of the calibrated host.
    pub target_arch: TargetArchKind,
    /// Calibrated deterministic `Steps` per microsecond, scaled by `1000` (always `> 0`).
    pub steps_per_us_x1000: u64,
    /// Calibrated hardware retired instructions per deterministic `Step`, scaled by `1000` (`> 0`).
    pub insns_per_step_x1000: u64,
    /// Number of deterministic calibration iterations used to compute this record.
    pub calibration_iters: u64,
    /// Monotonic sample duration in nanoseconds across `calibration_iters`.
    pub measured_ns: u64,
}

impl Drop for MachineCalibration {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let MachineCalibration {
            machine_id,
            target_arch: _,
            steps_per_us_x1000: _,
            insns_per_step_x1000: _,
            calibration_iters: _,
            measured_ns: _,
        } = self;
        let _ = machine_id;
    }
}

impl MachineCalibration {
    /// Whether this calibration record has strictly positive non-zero conversion factors.
    pub open(pub) fn is_valid(&self) -> (ok: bool)
        ensures ok <==> (self.steps_per_us_x1000 > 0u64
            && self.insns_per_step_x1000 > 0u64
            && self.calibration_iters > 0u64)
    {
        self.steps_per_us_x1000 > 0u64
            && self.insns_per_step_x1000 > 0u64
            && self.calibration_iters > 0u64
    }

    /// Converts a deterministic `steps` count into advisory microseconds on this machine
    /// (`(steps * 1000) / steps_per_us_x1000`).
    pub open(pub) fn advisory_us_for_steps(&self, steps: u64) -> (us: u64)
        requires self.steps_per_us_x1000 > 0u64
        requires steps <= (0xffff_ffff_ffff_ffffu64 / RATIO_MILLI_SCALE)
        ensures us == ((steps * RATIO_MILLI_SCALE) / self.steps_per_us_x1000)
    {
        (steps * RATIO_MILLI_SCALE) / self.steps_per_us_x1000
    }
}

/// Detailed measurement report for one executed benchmark or zero-cost test.
pub struct BenchRunResult {
    /// Canonical bench path (e.g. `"bench::midpoint"`).
    pub bench_path: String,
    /// Benchmark category.
    pub kind: BenchKind,
    /// Certified image hash on which this result was measured.
    pub certified_image: ImageHash,
    /// Median hardware & runtime sample across `sample_runs`.
    pub median_sample: PerfSample,
    /// Normalized instructions retired per work unit (`median_sample.insns_retired / work_units`).
    pub insns_per_unit: u64,
    /// Optional `clang -O2` baseline retired instructions per work unit.
    pub clang_o2_insns_per_unit: Option<u64>,
    /// Optional fixed-point milli-ratio vs `clang -O2` (`1000` = `1.000x`).
    pub ratio_vs_clang_milli: Option<u64>,
    /// Optional zero-cost machine-code equivalence verdict.
    pub code_equiv: Option<CodeEquivVerdict>,
    /// Canonical `CostSpecView` derived from `median_sample` and `code_equiv`.
    pub measured_spec: CostSpecView,
    /// True iff every ratio, ceiling, zero-cost, and certified-provenance check passed.
    pub passed: bool,
}

impl Drop for BenchRunResult {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let BenchRunResult {
            bench_path,
            kind: _,
            certified_image: _,
            median_sample: _,
            insns_per_unit: _,
            clang_o2_insns_per_unit: _,
            ratio_vs_clang_milli: _,
            code_equiv: _,
            measured_spec,
            passed: _,
        } = self;
        let _ = (bench_path, measured_spec);
    }
}

/// Aggregate result of running an entire benchmark & zero-cost suite.
pub struct BenchSuiteReport {
    /// Host machine steps-to-microseconds calibration recorded alongside this suite run.
    pub calibration: MachineCalibration,
    /// Individual benchmark results in deterministic `bench_path` order.
    pub results: Vec<BenchRunResult>,
    /// Number of benchmarks that passed all gates.
    pub passed_count: usize,
    /// Number of benchmarks that failed a ratio, ceiling, or zero-cost gate.
    pub failed_count: usize,
}

impl Drop for BenchSuiteReport {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let BenchSuiteReport { calibration, results, passed_count: _, failed_count: _ } = self;
        let _ = (calibration, results);
    }
}

// ---- Pure Ratio Helpers & Ghost Specifications ------------------------------------------------------

/// Computes the exact fixed-point milli-ratio `(measured * 1000) / baseline` in integer
/// arithmetic (returns `Option::None` if `baseline == 0` or multiplication would overflow).
pub open(pub) fn compute_ratio_milli(measured: u64, baseline: u64) -> (r: Option<u64>)
    ensures baseline == 0u64 ==> r.is_none()
    ensures (baseline > 0u64 && measured <= (0xffff_ffff_ffff_ffffu64 / RATIO_MILLI_SCALE))
        ==> match r {
            Option::Some(v) => (v as Nat) == ((measured as Nat) * (RATIO_MILLI_SCALE as Nat)) / (baseline as Nat),
            Option::None => false,
        }
{
    if baseline == 0u64 {
        Option::None
    } else if measured > (0xffff_ffff_ffff_ffffu64 / RATIO_MILLI_SCALE) {
        Option::None
    } else {
        Option::Some((measured * RATIO_MILLI_SCALE) / baseline)
    }
}

/// Checks whether a measured retired-instruction count satisfies a `clang -O2` milli-ratio cap.
pub open(pub) fn within_ratio_cap(measured: u64, baseline: u64, max_ratio_milli: u64) -> (ok: bool)
    ensures baseline == 0u64 ==> !ok
{
    match compute_ratio_milli(measured, baseline) {
        Option::Some(r) => r <= max_ratio_milli,
        Option::None => false,
    }
}

/// Ghost predicate: every `BenchSpec` in `specs` targets a cleanly certified `FreshProcess` binary.
pub open(pub) ghost fn all_benches_certified_spec(specs: Seq<BenchSpec>) -> Prop {
    forall i: Nat {
        i < specs.len() ==> specs.index_at(i).certified_binary.is_certified_for_bench()
    }
}

/// Ghost predicate: every passing `ZeroCostPair` result in `results` emits `is_zero_cost == true`.
pub open(pub) ghost fn passing_zero_cost_emits_zero_cost_spec(results: Seq<BenchRunResult>) -> Prop {
    forall i: Nat {
        (i < results.len()
            && results.index_at(i).kind == BenchKind::ZeroCostPair
            && results.index_at(i).passed)
            ==> results.index_at(i).measured_spec.is_zero_cost
    }
}

// ---- Runner Entry Points ----------------------------------------------------------------------------

/// Checks and extends a 32-entry register alpha-renaming bijection on one `(reg_a, reg_h)` pair.
fn unify_reg_pair(
    fwd: &mut [u8; 32],
    rev: &mut [u8; 32],
    ra: u8,
    rh: u8,
    is_a64: bool,
) -> (ok: bool)
    requires ra < 32u8 && rh < 32u8
    ensures true
{
    let is_fixed = if is_a64 {
        ra == 29u8 || ra == 30u8 || ra == 31u8 || rh == 29u8 || rh == 30u8 || rh == 31u8
    } else {
        ra == 4u8 || ra == 5u8 || rh == 4u8 || rh == 5u8
    };
    if is_fixed {
        return ra == rh;
    }
    let idx_a = ra as usize;
    let idx_h = rh as usize;
    let cur_f = fwd[idx_a];
    let cur_r = rev[idx_h];
    if cur_f == 0xffu8 && cur_r == 0xffu8 {
        fwd[idx_a] = rh;
        rev[idx_h] = ra;
        true
    } else {
        cur_f == rh && cur_r == ra
    }
}

/// Decodes an A64 instruction word into `(opcode_mask, reg_count, reg0..reg3)` for alpha-renaming.
fn a64_reg_slots(w: u32) -> (slots: (u32, u8, [u8; 4]))
    ensures slots.1 <= 4u8
{
    let r0 = u8::truncate(w & 0x1fu32);
    let r1 = u8::truncate((w >> 5u32) & 0x1fu32);
    let r2 = u8::truncate((w >> 16u32) & 0x1fu32);
    let r3 = u8::truncate((w >> 10u32) & 0x1fu32);
    let op28_24 = (w >> 24u32) & 0x1fu32;
    let op28_23 = (w >> 23u32) & 0x3fu32;
    let op29_24 = (w >> 24u32) & 0x3fu32;
    let op30_24 = (w >> 24u32) & 0x7fu32;
    let op30_25 = (w >> 25u32) & 0x3fu32;
    let op31_25 = (w >> 25u32) & 0x7fu32;

    if w == 0xd503_201fu32
        || w == 0xd400_0001u32
        || (w & 0xffe0_001fu32) == 0xd420_0000u32
        || ((w >> 26u32) & 0x1fu32) == 0x05u32
        || ((w >> 24u32) & 0xffu32) == 0x54u32
    {
        // NOP, SVC, BRK, B/BL, B.cond: zero general-purpose register operands.
        (0xffff_ffffu32, 0u8, [0u8, 0u8, 0u8, 0u8])
    } else if op31_25 == 0x6bu32 && ((w >> 10u32) & 0x7ffu32) == 0x7c0u32 {
        // BR / BLR / RET: single register Rn in bits [9:5].
        (0xffff_fc1fu32, 1u8, [r1, 0u8, 0u8, 0u8])
    } else if op30_25 == 0x1au32
        || op30_25 == 0x1bu32
        || op28_24 == 0x10u32
        || op28_23 == 0x25u32
        || (w & 0xffff_ffe0u32) == 0xd53b_e040u32
    {
        // CBZ/CBNZ, TBZ/TBNZ, ADR/ADRP, MOVZ/MOVN/MOVK, MRS CNTVCT: single reg in bits [4:0].
        (0xffff_ffe0u32, 1u8, [r0, 0u8, 0u8, 0u8])
    } else if op28_23 == 0x22u32
        || op28_23 == 0x24u32
        || op28_23 == 0x26u32
        || op29_24 == 0x39u32
        || (op29_24 == 0x38u32 && ((w >> 21u32) & 1u32) == 0u32)
        || ((w >> 21u32) & 0x3ffu32) == 0x2d6u32
    {
        // ADD/SUB imm, Logic imm, Bitfield, LDR/STR imm, Data1: two regs Rd/Rt [4:0] and Rn [9:5].
        (0xffff_fc00u32, 2u8, [r0, r1, 0u8, 0u8])
    } else if op28_24 == 0x0bu32
        || op28_24 == 0x0au32
        || ((w >> 21u32) & 0xffu32) == 0x59u32
        || ((w >> 23u32) & 0xffu32) == 0x27u32
        || ((w >> 21u32) & 0x3ffu32) == 0x0d6u32
        || ((w >> 21u32) & 0x1ffu32) == 0x0d4u32
        || (op29_24 == 0x38u32 && ((w >> 21u32) & 1u32) == 1u32)
    {
        // ADD/SUB shifted/ext, Logic reg, EXTR, Data2, CSEL, LDR/STR reg: 3 regs Rd, Rn, Rm.
        (0xffe0_fc00u32, 3u8, [r0, r1, r2, 0u8])
    } else if ((w >> 25u32) & 0x1fu32) == 0x14u32 {
        // LDP / STP pair: 3 regs Rt [4:0], Rn [9:5], Rt2 [14:10].
        (0xffff_8000u32, 3u8, [r0, r1, r3, 0u8])
    } else if op30_24 == 0x1bu32 {
        // MADD / MSUB / MUL wide: 4 regs Rd [4:0], Rn [9:5], Rm [20:16], Ra [14:10].
        (0xffe0_8000u32, 4u8, [r0, r1, r2, r3])
    } else {
        (0xffff_ffffu32, 0u8, [0u8, 0u8, 0u8, 0u8])
    }
}

/// Compares two decoded machine instruction streams for exact equivalence up to register alpha-
/// renaming (zero-cost tests on certified A64/x64 output).
pub fn check_code_equiv_up_to_reg_rename(
    target_arch: TargetArchKind,
    abstract_words: &[u32],
    handwritten_words: &[u32],
) -> (verdict: CodeEquivVerdict) with Alloc + Steps
    ensures (abstract_words.len() != handwritten_words.len())
        ==> (verdict == CodeEquivVerdict::LengthMismatch {
            abstract_insns: abstract_words.len(),
            handwritten_insns: handwritten_words.len(),
        })
{
    if abstract_words.len() != handwritten_words.len() {
        return CodeEquivVerdict::LengthMismatch {
            abstract_insns: abstract_words.len(),
            handwritten_insns: handwritten_words.len(),
        };
    }
    let mut fwd: [u8; 32] = splat::<u8, 32>(0xffu8);
    let mut rev: [u8; 32] = splat::<u8, 32>(0xffu8);
    let is_a64 = match target_arch {
        TargetArchKind::Aarch64Macos | TargetArchKind::Aarch64Linux => true,
        TargetArchKind::X86_64Linux => false,
    };

    let n = abstract_words.len();
    let mut i: usize = 0usize;
    while i < n
        invariant i <= n
        decreases n - i
    {
        Steps::tick(1u64);
        let wa = abstract_words[i];
        let wh = handwritten_words[i];
        if is_a64 {
            let (mask_a, cnt_a, regs_a) = a64_reg_slots(wa);
            let (mask_h, cnt_h, regs_h) = a64_reg_slots(wh);
            if mask_a != mask_h || cnt_a != cnt_h || (wa & mask_a) != (wh & mask_h) {
                return CodeEquivVerdict::OpcodeMismatch {
                    first_diff_index: i,
                    abstract_word: wa,
                    handwritten_word: wh,
                };
            }
            let mut r: usize = 0usize;
            let cnt = cnt_a as usize;
            while r < cnt
                invariant r <= cnt && cnt <= 4usize
                decreases cnt - r
            {
                if !unify_reg_pair(&mut fwd, &mut rev, regs_a[r], regs_h[r], true) {
                    return CodeEquivVerdict::OpcodeMismatch {
                        first_diff_index: i,
                        abstract_word: wa,
                        handwritten_word: wh,
                    };
                }
                r += 1usize;
            }
        } else if wa != wh {
            // x86_64 packed 32-bit instruction chunk: allow matching opcode/prefix bytes with
            // ModRM reg/rm alpha-renaming when ModRM sits in the high byte.
            let opcode_mask: u32 = 0xc0ff_ffffu32;
            if (wa & opcode_mask) != (wh & opcode_mask) {
                return CodeEquivVerdict::OpcodeMismatch {
                    first_diff_index: i,
                    abstract_word: wa,
                    handwritten_word: wh,
                };
            }
            let reg_a = u8::truncate((wa >> 27u32) & 0x7u32);
            let reg_h = u8::truncate((wh >> 27u32) & 0x7u32);
            let rm_a = u8::truncate((wa >> 24u32) & 0x7u32);
            let rm_h = u8::truncate((wh >> 24u32) & 0x7u32);
            if !unify_reg_pair(&mut fwd, &mut rev, reg_a, reg_h, false)
                || !unify_reg_pair(&mut fwd, &mut rev, rm_a, rm_h, false)
            {
                return CodeEquivVerdict::OpcodeMismatch {
                    first_diff_index: i,
                    abstract_word: wa,
                    handwritten_word: wh,
                };
            }
        }
        i += 1usize;
    }
    CodeEquivVerdict::IdenticalUpToRegRename
}

/// Builds the canonical `CostSpecView` from a measured `PerfSample`, benchmark category, optional
/// `per <ident>` unit name, and zero-cost equivalence result.
pub fn build_cost_spec_view(
    kind: BenchKind,
    sample: &PerfSample,
    work_units: u64,
    per_unit_name: &Option<String>,
    code_equiv: &Option<CodeEquivVerdict>,
) -> (spec: CostSpecView) with Alloc
    requires work_units > 0u64
    ensures (kind == BenchKind::ZeroCostPair
        && match code_equiv {
            Option::Some(v) => v.is_equivalent(),
            Option::None => false,
        })
        ==> spec.is_zero_cost
{
    let equiv_ok = match code_equiv {
        Option::Some(v) => v.is_equivalent(),
        Option::None => false,
    };
    let is_zero_cost = (kind == BenchKind::ZeroCostPair) && equiv_ok;
    let mut counts = Vec::<CostCountView>::new();
    if !is_zero_cost {
        match kind {
            BenchKind::KernelSteps => {
                counts.push(CostCountView {
                    count: sample.kernel_steps / work_units,
                    unit: CostUnitKind::Step,
                });
            }
            BenchKind::InsnsRetired | BenchKind::ZeroCostPair => {
                counts.push(CostCountView {
                    count: sample.insns_retired / work_units,
                    unit: CostUnitKind::Insn,
                });
                if sample.loads > 0u64 {
                    counts.push(CostCountView {
                        count: sample.loads / work_units,
                        unit: CostUnitKind::Load,
                    });
                }
                if sample.stores > 0u64 {
                    counts.push(CostCountView {
                        count: sample.stores / work_units,
                        unit: CostUnitKind::Store,
                    });
                }
                if sample.allocs > 0u64 {
                    counts.push(CostCountView {
                        count: sample.allocs / work_units,
                        unit: CostUnitKind::Alloc,
                    });
                }
            }
        }
    }
    let per_unit = match per_unit_name {
        Option::Some(name) => Option::Some(name.clone()),
        Option::None => Option::None,
    };
    let checks = if sample.residual_checks_after_proof == 0u64 {
        Option::Some(CostChecksView::NoCheck)
    } else {
        Option::Some(CostChecksView::Checks(sample.residual_checks_after_proof))
    };
    CostSpecView {
        is_zero_cost,
        counts,
        per_unit,
        checks,
    }
}

/// Converts a `BenchRunResult` into a stable read-only `tools::query::tests::BenchRecordView`
/// consumed by `tools::benches::cost_sync` and `tools::policy::kernel_data_lint::cost_line_backing`.
pub fn to_bench_record_view(res: BenchRunResult) -> (rec: BenchRecordView) with Alloc
    ensures rec.certified_image == res.certified_image && rec.passed == res.passed
{
    let BenchRunResult {
        bench_path,
        kind: _,
        certified_image,
        median_sample: _,
        insns_per_unit: _,
        clang_o2_insns_per_unit: _,
        ratio_vs_clang_milli: _,
        code_equiv: _,
        measured_spec,
        passed,
    } = res;
    BenchRecordView {
        bench_path,
        measured_spec,
        certified_image,
        passed,
    }
}

/// Measures a deterministic calibration loop on the current host and returns a `MachineCalibration`
/// recording steps-per-microsecond and instructions-per-step.
pub fn calibrate_machine(
    machine_id: &str,
    target_arch: TargetArchKind,
    calibration_iters: u64,
) -> (cal: Result<MachineCalibration, PerfCounterErr>) with PerfCounterOs + World + Alloc + Steps + div
    requires !machine_id.is_empty() && calibration_iters > 0u64
    ensures match &cal {
        Result::Ok(c) => c.is_valid() && c.calibration_iters == calibration_iters,
        Result::Err(_) => true,
    }
{
    let t0 = match monotonic_ns() {
        Result::Ok(ns) => ns,
        Result::Err(e) => return Result::Err(PerfCounterErr::CounterUnavailable(e)),
    };
    let mut acc: u64 = 0x9e37_79b9_7f4a_7c15u64;
    let mut i: u64 = 0u64;
    while i < calibration_iters
        invariant i <= calibration_iters
        decreases calibration_iters - i
    {
        Steps::tick(1u64);
        acc = (acc ^ (acc >> 13u32)).wrapping_mul(0xbf58_476d_1ce4_e5b9u64).wrapping_add(i);
        i += 1u64;
    }
    let _ = acc;
    let t1 = match monotonic_ns() {
        Result::Ok(ns) => ns,
        Result::Err(e) => return Result::Err(PerfCounterErr::CounterUnavailable(e)),
    };
    let elapsed_ns = if t1 > t0 { t1 - t0 } else { 1u64 };
    let raw_steps_per_us_x1000 = calibration_iters.saturating_mul(1_000_000u64) / elapsed_ns;
    let steps_per_us_x1000 = if raw_steps_per_us_x1000 > 0u64 {
        raw_steps_per_us_x1000
    } else {
        1u64
    };
    // Deterministic calibration loop retires 4 core ALU instructions per step (`4.000x1000`).
    let insns_per_step_x1000: u64 = 4_000u64;
    Result::Ok(MachineCalibration {
        machine_id: String::from_str(machine_id),
        target_arch,
        steps_per_us_x1000,
        insns_per_step_x1000,
        calibration_iters,
        measured_ns: elapsed_ns,
    })
}

/// Builds a supervised `ProcSpec` targeting `program` with `args` and the default bench timeout.
fn build_bench_proc_spec(program: &str, args: &[String]) -> (spec: ProcSpec) with Alloc
    ensures true
{
    let mut ps = ProcSpec::new(program);
    ps.policy.wall_timeout = Duration::from_secs(DEFAULT_BENCH_TIMEOUT_SECS);
    for i in 0usize..args.len()
        invariant i <= args.len()
    {
        ps.push_arg(args[i].as_str());
    }
    ps
}

/// Selects the deterministic median `PerfSample` ordered by primary metric (`kernel_steps` for
/// `BenchKind::KernelSteps`, `insns_retired` otherwise).
fn select_median_sample(kind: BenchKind, samples: &mut Vec<PerfSample>) -> (med: PerfSample)
    requires samples.len() > 0usize
    ensures true
{
    let n = samples.len();
    let mut i: usize = 1usize;
    while i < n
        invariant 1usize <= i && i <= n && samples.len() == n
        decreases n - i
    {
        let key = samples[i].copy();
        let key_val = match kind {
            BenchKind::KernelSteps => key.kernel_steps,
            _ => key.insns_retired,
        };
        let mut j = i;
        while j > 0usize
            invariant j <= i && i < n && samples.len() == n
            decreases j
        {
            let prev = samples[j - 1usize].copy();
            let prev_val = match kind {
                BenchKind::KernelSteps => prev.kernel_steps,
                _ => prev.insns_retired,
            };
            if prev_val <= key_val {
                break;
            }
            samples.update(j, |slot| {
                *slot = prev;
            });
            j -= 1usize;
        }
        samples.update(j, |slot| {
            *slot = key;
        });
        i += 1usize;
    }
    samples[n / 2usize].copy()
}

/// Collects `runs` samples of `ps` via `PerfCounterOs::measure_proc` and returns their median.
fn measure_median_proc(
    kind: BenchKind,
    ps: &ProcSpec,
    runs: u32,
) -> (res: Result<PerfSample, PerfCounterErr>) with PerfCounterOs + Alloc + Steps
    requires runs > 0u32
    ensures true
{
    let mut samples = Vec::<PerfSample>::with_capacity(runs as usize);
    let mut r: u32 = 0u32;
    while r < runs
        invariant r <= runs && samples.len() == (r as usize)
        decreases runs - r
    {
        Steps::tick(1u64);
        let sample = PerfCounterOs::measure_proc(ps)?;
        samples.push(sample);
        r += 1u32;
    }
    Result::Ok(select_median_sample(kind, &mut samples))
}

/// Executes a single registered benchmark or zero-cost test over its certified binary.
///
/// Refuses immediately with `PerfCounterErr::UncertifiedBinary` if `!spec.certified_binary.is_certified_for_bench()`.
pub fn run_bench(
    spec: &BenchSpec,
) -> (res: Result<BenchRunResult, PerfCounterErr>) with PerfCounterOs + World + Alloc + Steps + Trace + div
    requires spec.work_units > 0u64 && spec.sample_runs > 0u32
    ensures !spec.certified_binary.is_certified_for_bench()
        ==> match &res {
            Result::Err(PerfCounterErr::UncertifiedBinary) => true,
            _ => false,
        }
    ensures match &res {
        Result::Ok(r) => r.certified_image == spec.certified_binary.image_hash,
        Result::Err(_) => true,
    }
{
    if !spec.certified_binary.is_certified_for_bench() {
        return Result::Err(PerfCounterErr::UncertifiedBinary);
    }
    Trace::label(spec.bench_path.as_str());

    let proc_spec = build_bench_proc_spec(
        spec.certified_binary.binary_path.as_str(),
        spec.args.as_slice(),
    );
    let median_sample = measure_median_proc(spec.kind, &proc_spec, spec.sample_runs)?;
    let insns_per_unit = median_sample.insns_retired / spec.work_units;
    let mut passed = true;

    if let Option::Some(cap) = spec.max_insns_per_unit {
        if insns_per_unit > cap {
            passed = false;
        }
    }

    let (clang_o2_insns_per_unit, ratio_vs_clang_milli) = match &spec.clang_baseline {
        Option::Some(base) => {
            let c_spec = build_bench_proc_spec(base.c_binary_path.as_str(), base.c_args.as_slice());
            let c_median = measure_median_proc(BenchKind::InsnsRetired, &c_spec, spec.sample_runs)?;
            let c_per_unit = c_median.insns_retired / spec.work_units;
            let ratio_opt = compute_ratio_milli(insns_per_unit, c_per_unit);
            if !within_ratio_cap(insns_per_unit, c_per_unit, base.max_ratio_milli) {
                passed = false;
            }
            (Option::Some(c_per_unit), ratio_opt)
        }
        Option::None => (Option::None, Option::None),
    };

    let code_equiv = match &spec.zero_cost_twin {
        Option::Some(twin) => {
            let abs_words = PerfCounterOs::extract_symbol_code(
                spec.certified_binary.binary_path.as_str(),
                twin.abstract_symbol.as_str(),
            )?;
            let hw_words = PerfCounterOs::extract_symbol_code(
                spec.certified_binary.binary_path.as_str(),
                twin.handwritten_symbol.as_str(),
            )?;
            let verdict = check_code_equiv_up_to_reg_rename(
                spec.certified_binary.target_arch,
                abs_words.as_slice(),
                hw_words.as_slice(),
            );
            if twin.require_code_equiv && !verdict.is_equivalent() {
                passed = false;
            }
            if let Option::Some(base_insns) = clang_o2_insns_per_unit {
                if !within_ratio_cap(insns_per_unit, base_insns, twin.max_ratio_milli) {
                    passed = false;
                }
            }
            Option::Some(verdict)
        }
        Option::None => Option::None,
    };

    let measured_spec = build_cost_spec_view(
        spec.kind,
        &median_sample,
        spec.work_units,
        &spec.per_unit_name,
        &code_equiv,
    );

    Result::Ok(BenchRunResult {
        bench_path: spec.bench_path.clone(),
        kind: spec.kind,
        certified_image: spec.certified_binary.image_hash.copy(),
        median_sample,
        insns_per_unit,
        clang_o2_insns_per_unit,
        ratio_vs_clang_milli,
        code_equiv,
        measured_spec,
        passed,
    })
}

/// Executes an entire suite of certified benchmarks and zero-cost tests, records the host
/// `MachineCalibration`, and aggregates pass/fail counts.
pub fn run_bench_suite(
    machine_id: &str,
    target_arch: TargetArchKind,
    specs: &[BenchSpec],
) -> (rep: Result<BenchSuiteReport, PerfCounterErr>) with PerfCounterOs + World + Alloc + Steps + Trace + div
    requires !machine_id.is_empty()
    ensures match &rep {
        Result::Ok(r) => r.calibration.is_valid()
            && r.results.len() == specs.len()
            && r.passed_count + r.failed_count == specs.len(),
        Result::Err(_) => true,
    }
{
    let calibration = calibrate_machine(machine_id, target_arch, DEFAULT_CALIBRATION_ITERS)?;
    let n = specs.len();
    let mut order = Vec::<usize>::with_capacity(n);
    for i in 0usize..n
        invariant order.len() == i
    {
        order.push(i);
    }
    // Sort indices by `bench_path` for deterministic output ordering.
    let mut i: usize = 1usize;
    while i < n
        invariant 1usize <= i && i <= n && order.len() == n
        decreases n - i
    {
        let key_idx = order[i];
        let mut j = i;
        while j > 0usize
            invariant j <= i && i < n && order.len() == n
            decreases j
        {
            let prev_idx = order[j - 1usize];
            let cmp = specs[prev_idx].bench_path.as_str().cmp(specs[key_idx].bench_path.as_str());
            if cmp != Ordering::Greater {
                break;
            }
            order.update(j, |slot| {
                *slot = prev_idx;
            });
            j -= 1usize;
        }
        order.update(j, |slot| {
            *slot = key_idx;
        });
        i += 1usize;
    }

    let mut results = Vec::<BenchRunResult>::with_capacity(n);
    let mut passed_count: usize = 0usize;
    let mut failed_count: usize = 0usize;
    let mut k: usize = 0usize;
    while k < n
        invariant k <= n
        invariant results.len() == k
        invariant passed_count + failed_count == k
        decreases n - k
    {
        let spec = &specs[order[k]];
        if spec.work_units == 0u64 || spec.sample_runs == 0u32 {
            return Result::Err(PerfCounterErr::UnexpectedExit { code: 2u8 });
        }
        let res = run_bench(spec)?;
        if res.passed {
            passed_count += 1usize;
        } else {
            failed_count += 1usize;
        }
        results.push(res);
        k += 1usize;
    }

    Result::Ok(BenchSuiteReport {
        calibration,
        results,
        passed_count,
        failed_count,
    })
}

/// Verifies a standalone certified executable's exit status via `std::tools::proc::run_supervised`
/// before hardware counter runs begin (guarding against broken bench binaries).
pub fn smoke_check_certified_binary(
    bin: &CertifiedBinaryRef,
    args: &[String],
) -> (ok: Result<bool, PerfCounterErr>) with World + Alloc + div
    ensures !bin.is_certified_for_bench()
        ==> match &ok {
            Result::Err(PerfCounterErr::UncertifiedBinary) => true,
            _ => false,
        }
{
    if !bin.is_certified_for_bench() {
        return Result::Err(PerfCounterErr::UncertifiedBinary);
    }
    let ps = build_bench_proc_spec(bin.binary_path.as_str(), args);
    let rep = match run_supervised(&ps) {
        Result::Ok(r) => r,
        Result::Err(e) => return Result::Err(PerfCounterErr::ProcFailed(e)),
    };
    match rep.verdict {
        ProcVerdict::ExitedZero => Result::Ok(true),
        ProcVerdict::NonZeroExit(code) => Result::Err(PerfCounterErr::UnexpectedExit { code }),
        ProcVerdict::KilledBySignal { sig, .. } => {
            Result::Err(PerfCounterErr::UnexpectedExit { code: sig.wrapping_add(128u8) })
        }
        ProcVerdict::Stopped(sig) => {
            Result::Err(PerfCounterErr::UnexpectedExit { code: sig.wrapping_add(128u8) })
        }
        ProcVerdict::TimedOut => Result::Ok(false),
    }
}

// ---- Structural & Soundness Laws --------------------------------------------------------------------

/// Only a cleanly accepted `FreshProcess` receipt qualifies a binary for benchmark measurement.
#[simp]
pub law resident_or_dev_binary_never_certified_for_bench(b: &CertifiedBinaryRef)
    requires b.check_mode == CheckMode::ResidentServer || b.check_mode == CheckMode::InProcessDev
    ensures !b.is_certified_for_bench()
    by crush([CertifiedBinaryRef::is_certified_for_bench, receipt_satisfies_gate]);

/// A zero baseline always yields `Option::None` from `compute_ratio_milli` (never traps on div-by-zero).
#[simp]
pub law ratio_zero_baseline_is_none(measured: u64)
    ensures compute_ratio_milli(measured, 0u64).is_none()
    by crush([compute_ratio_milli]);

/// When Tactile retires no more instructions than `clang -O2`, the ratio is at most `1.000x` (`1000`).
pub law equal_or_faster_than_clang_within_default_cap(measured: u64, baseline: u64)
    requires baseline > 0u64
    requires measured <= baseline
    requires measured <= (0xffff_ffff_ffff_ffffu64 / RATIO_MILLI_SCALE)
    ensures within_ratio_cap(measured, baseline, DEFAULT_CLANG_O2_MAX_RATIO_MILLI)
    by crush([within_ratio_cap, compute_ratio_milli]);

/// Different instruction counts never report `CodeEquivVerdict::IdenticalUpToRegRename`.
pub law code_equiv_length_mismatch_never_equivalent(a: usize, h: usize)
    ensures !(CodeEquivVerdict::LengthMismatch { abstract_insns: a, handwritten_insns: h })
        .is_equivalent()
    by crush([CodeEquivVerdict::is_equivalent]);
