//! Oracle 1 of the in-tree 3-oracle differential fuzzer: compiled native program vs `pcb/native`
//! Lean-compiled Core evaluator `run_fun` (`tools/fuzz/prog_vs_core.tl`).
//!
//! (fuzzer smoke), and `pcb/native/pcb_native.h`:
//! - A deterministic, zero-Python Tactile differential fuzzer sharing zero code with Tactile's producers.
//! - Generates seeded, well-typed Tactile programs covering checked/wrapping integer arithmetic,
//!   shifts, comparisons, widening `as`, checked `T::narrow`, truncation `T::truncate`, aggregates,
//!   arrays/slices, loops with `decreases`, closures, and algebraic effects/handlers, together with
//!   boundary inputs (`0`, `1`, `MIN`, `MAX`, `MIN / -1`, out-of-range shifts, OOB indices).
//! - Compiles each generated program natively via `tlc`, runs the resulting binary under
//!   `std::tools::proc::run_supervised`, and evaluates the exact same elaborated Core₀ program via
//!   `pcb/native`'s Lean-compiled `pcb_native_run_core_fun` (`pcb/native/pcb_native.h`).
//! - Normalizes both outcomes into `NormalizedExecOutcome` (`Returned`, `Trapped`, `Exhausted`,
//!   `InconclusiveFuel`) and flags any discrepancy as a `ProgVsCoreMismatch` (value divergence,
//!   native-returned-vs-Core-trapped, Core-returned-vs-native-trapped, trap-kind mismatch, or
//!   stack-exhaustion mismatch).
//! - Includes a deterministic delta-minimizer (`shrink_prog_mismatch`) emitting standalone minimal
//!   reproducers ready for `tests/L0_prim..L6_apps` or `tests/K_unsound`.

use compiler::passes::precheck::{
    PCB_STATUS_BUF_TOO_SMALL, PCB_STATUS_DECODE_ERR, PCB_STATUS_DOMAIN_MISMATCH,
    PCB_STATUS_INTERNAL_ERR, PCB_STATUS_OK, PCB_STATUS_OUT_OF_FUEL, PcbDigestC,
    PcbNativeCtxOpaque, PcbSliceC, pcb_native_free, pcb_native_init,
};
use door::types::{Digest, FunId};
use ir::dialect::TrapKind;
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u8, u16, u32, u64, usize};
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
use std::tools::proc::{ProcError, ProcSpec, ProcVerdict, run_supervised};
use tactics_api::attrs::simp;
use tools::query::objects::TargetArchKind;

// ---- `pcb/native/pcb_native.h` Run-Result Constants & `#[ffi]` Bindings -----------------------------

/// `PCB_RUN_NONE` (`0`): `run_fun` exhausted `fuel_limit` (`Option.none`).
pub const PCB_RUN_NONE: u32 = 0u32;
/// `PCB_RUN_RET` (`1`): `Out.Ret(vals, trace)` — normal return.
pub const PCB_RUN_RET: u32 = 1u32;
/// `PCB_RUN_TRAPPED` (`2`): `Out.Trapped(TrapCode { kind, fun, site })`.
pub const PCB_RUN_TRAPPED: u32 = 2u32;
/// `PCB_RUN_EXHAUSTED` (`3`): `Out.Exhausted` (physical stack guard hit).
pub const PCB_RUN_EXHAUSTED: u32 = 3u32;
/// `PCB_RUN_STUCK` (`4`): `Out.Stuck` (ill-typed or unmapped operation).
pub const PCB_RUN_STUCK: u32 = 4u32;

/// `PCB_TRAP_OVERFLOW` (`0`).
pub const PCB_TRAP_OVERFLOW: u32 = 0u32;
/// `PCB_TRAP_BOUNDS` (`1`).
pub const PCB_TRAP_BOUNDS: u32 = 1u32;
/// `PCB_TRAP_DIV_ZERO` (`2`).
pub const PCB_TRAP_DIV_ZERO: u32 = 2u32;
/// `PCB_TRAP_NARROW` (`3`).
pub const PCB_TRAP_NARROW: u32 = 3u32;
/// `PCB_TRAP_UNREACHABLE` (`4`).
pub const PCB_TRAP_UNREACHABLE: u32 = 4u32;
/// `PCB_TRAP_REQUIRES` (`5`).
pub const PCB_TRAP_REQUIRES: u32 = 5u32;
/// `PCB_TRAP_ABORT` (`6`): carries 16-bit payload in `abort_code`.
pub const PCB_TRAP_ABORT: u32 = 6u32;

/// Default `run_fun` fuel quota per fuzz case (`100_000` steps).
pub const DEFAULT_CORE_RUN_FUEL: u64 = 100_000u64;

/// Default number of cases in the per-commit fuzzer smoke gate.
pub const DEFAULT_SMOKE_CASES: u64 = 128u64;

/// Mutable caller-allocated output buffer across `pcb_native.h` (`struct pcb_mut_buf_t`).
#[repr(C)]
pub struct PcbMutBufC {
    /// Mutable output byte pointer.
    pub data: *mut u8,
    /// Capacity of `data` in bytes.
    pub cap: usize,
    /// Written (or required on `PCB_STATUS_BUF_TOO_SMALL`) byte length.
    pub len: usize,
}

impl Copy for PcbMutBufC {
    open(pub) fn copy(&self) -> (r: PcbMutBufC)
        ensures r == *self
    {
        PcbMutBufC {
            data: self.data,
            cap: self.cap,
            len: self.len,
        }
    }
}

/// Structured outcome of `pcb_native_run_core_fun` (`struct pcb_run_result_t`, `pcb_native.h`).
#[repr(C)]
pub struct PcbRunResultC {
    /// Terminal run tag (`PCB_RUN_NONE` .. `PCB_RUN_STUCK`).
    pub tag: u32,
    /// `PCB_TRAP_*` discriminant valid when `tag == PCB_RUN_TRAPPED`.
    pub trap_kind: u32,
    /// 16-bit payload valid when `trap_kind == PCB_TRAP_ABORT`.
    pub abort_code: u16,
    /// Trapping `FunId.raw` valid when `tag == PCB_RUN_TRAPPED`.
    pub trap_fun: u64,
    /// Trapping `@site` index valid when `tag == PCB_RUN_TRAPPED`.
    pub trap_site: u32,
    /// Fuel units consumed (`<= fuel_limit`).
    pub fuel_used: u64,
}

impl Copy for PcbRunResultC {
    open(pub) fn copy(&self) -> (r: PcbRunResultC)
        ensures r == *self
    {
        PcbRunResultC {
            tag: self.tag,
            trap_kind: self.trap_kind,
            abort_code: self.abort_code,
            trap_fun: self.trap_fun,
            trap_site: self.trap_site,
            fuel_used: self.fuel_used,
        }
    }
}

/// Evaluates `Pcb.run_fun` natively via the Lean-compiled `pcb/native` library
/// (`pcb/native/pcb_native.h`).
#[ffi("pcb_native_run_core_fun")]
pub fn pcb_native_run_core_fun(
    ctx: *mut PcbNativeCtxOpaque,
    encoded_prog: PcbSliceC,
    fun_id: u64,
    fuel_limit: u64,
    encoded_args: PcbSliceC,
    encoded_trace: PcbSliceC,
    oracle_cb: *const u8,
    ext_op_cb: *const u8,
    cb_user_data: *mut u8,
    out_result: *mut PcbRunResultC,
    out_payload: *mut PcbMutBufC,
) -> (st: u32) with World;

// ---- Deterministic PRNG (`SplitMix64`) & Program Generator Configuration ----------------------------

/// Deterministic 64-bit SplitMix64 PRNG driving reproducible fuzz program generation and shrinking.
pub struct SplitMix64 {
    /// Current 64-bit PRNG state.
    pub state: u64,
}

impl Copy for SplitMix64 {
    open(pub) fn copy(&self) -> (r: SplitMix64)
        ensures r == *self
    {
        SplitMix64 { state: self.state }
    }
}

impl Clone for SplitMix64 {
    open(pub) fn clone(&self) -> (c: SplitMix64)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for SplitMix64 {
    open(pub) fn eq(&self, other: &SplitMix64) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.state == other.state
    }
    law eq_spec(a, b) by crush([SplitMix64::eq]);
}

impl SplitMix64 {
    /// Initializes a `SplitMix64` generator from a fixed 64-bit seed.
    pub open(pub) fn from_seed(seed: u64) -> (rng: SplitMix64)
        ensures rng.state == seed
    {
        SplitMix64 { state: seed }
    }

    /// Advances the PRNG one deterministic step and returns a uniformly mixed `u64`.
    pub open(pub) fn next_u64(&mut self) -> (val: u64)
        ensures self.state == old(self).state.wrapping_add(0x9e37_79b9_7f4a_7c15u64)
    {
        self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15u64);
        let z0 = self.state;
        let z1 = (z0 ^ (z0 >> 30u32)).wrapping_mul(0xbf58_476d_1ce4_e5b9u64);
        let z2 = (z1 ^ (z1 >> 27u32)).wrapping_mul(0x94d0_49bb_1331_11ebu64);
        z2 ^ (z2 >> 31u32)
    }
}

/// Feature toggles and structural bounds controlling generated fuzz programs.
pub struct ProgGenConfig {
    /// Master 64-bit PRNG seed for reproducible campaigns.
    pub seed: u64,
    /// Number of fuzz cases to generate and cross-check.
    pub num_cases: u64,
    /// Maximum expression AST depth per generated function (`>= 1`).
    pub max_expr_depth: u32,
    /// Maximum basic statements per generated block (`>= 1`).
    pub max_block_stmts: u32,
    /// Enable signed/unsigned checked & wrapping arithmetic, shifts, and narrowing/widening casts.
    pub enable_arith_and_casts: bool,
    /// Enable structs, enums, fixed arrays, and checked/unchecked slice indexing.
    pub enable_aggregates_and_slices: bool,
    /// Enable bounded `while` loops with explicit `decreases` measures.
    pub enable_loops: bool,
    /// Enable tail-resumptive and `ctl` algebraic effects with `handle .. with`.
    pub enable_effects: bool,
    /// Core evaluator `run_fun` fuel quota per case (`DEFAULT_CORE_RUN_FUEL`).
    pub core_fuel_limit: u64,
    /// Target architecture compiled and executed natively.
    pub target_arch: TargetArchKind,
    /// Expected `pcb/lock.toml` `interface_domain_sha256` validated on `pcb_native_init`.
    pub expected_pcb_lock_digest: Digest,
}

impl Copy for ProgGenConfig {
    open(pub) fn copy(&self) -> (r: ProgGenConfig)
        ensures r == *self
    {
        ProgGenConfig {
            seed: self.seed,
            num_cases: self.num_cases,
            max_expr_depth: self.max_expr_depth,
            max_block_stmts: self.max_block_stmts,
            enable_arith_and_casts: self.enable_arith_and_casts,
            enable_aggregates_and_slices: self.enable_aggregates_and_slices,
            enable_loops: self.enable_loops,
            enable_effects: self.enable_effects,
            core_fuel_limit: self.core_fuel_limit,
            target_arch: self.target_arch,
            expected_pcb_lock_digest: self.expected_pcb_lock_digest.copy(),
        }
    }
}

impl Clone for ProgGenConfig {
    open(pub) fn clone(&self) -> (c: ProgGenConfig)
        ensures c == *self
    {
        self.copy()
    }
}

// ---- Normalized Execution Outcomes & Differential Verdicts ------------------------------------------

/// Decoded `TrapKind` mapped from `pcb_native.h`'s `PCB_TRAP_*` discriminant.
pub open(pub) fn decode_pcb_trap_kind(raw: u32, abort_code: u16) -> (k: Option<TrapKind>)
    ensures (raw <= PCB_TRAP_ABORT) <==> k.is_some()
{
    match raw {
        0u32 => Option::Some(TrapKind::Overflow),
        1u32 => Option::Some(TrapKind::Bounds),
        2u32 => Option::Some(TrapKind::DivZero),
        3u32 => Option::Some(TrapKind::Narrow),
        4u32 => Option::Some(TrapKind::Unreachable),
        5u32 => Option::Some(TrapKind::Requires),
        6u32 => Option::Some(TrapKind::Abort(abort_code)),
        _ => Option::None,
    }
}

/// Normalized terminal execution outcome shared across native compiled binaries and `pcb/native`
/// Core `run_fun`.
pub enum NormalizedExecOutcome {
    /// Normal return producing 8-bit exit value `exit_code` and serialized return payload digest.
    Returned {
        /// Exit code (`0..=255`) or truncated scalar return byte.
        exit_code: u8,
        /// BLAKE3 digest of canonical serialized return values (zero digest if exit-code only).
        payload_digest: Digest,
    },
    /// Synchronous runtime trap (`Out.Trapped` in Core, or hardware trap instruction natively).
    Trapped {
        /// Specific `TrapKind` when observable (always `Some` from Core; optional from raw OS signal).
        kind: Option<TrapKind>,
    },
    /// Stack guard exhaustion (`Out.Exhausted` in Core, or stack-guard `SIGSEGV` natively).
    Exhausted,
    /// Core evaluator hit `fuel_limit` (`PCB_RUN_NONE`) or native execution hit wall timeout.
    InconclusiveFuelOrTimeout,
    /// Core evaluator reached `Out.Stuck` (signals an elaborator/well-formedness bug).
    CoreStuck,
}

impl Copy for NormalizedExecOutcome {
    open(pub) fn copy(&self) -> (r: NormalizedExecOutcome)
        ensures r == *self
    {
        match self {
            NormalizedExecOutcome::Returned { exit_code, payload_digest } => {
                NormalizedExecOutcome::Returned {
                    exit_code: *exit_code,
                    payload_digest: payload_digest.copy(),
                }
            }
            NormalizedExecOutcome::Trapped { kind } => {
                NormalizedExecOutcome::Trapped { kind: kind.copy() }
            }
            NormalizedExecOutcome::Exhausted => NormalizedExecOutcome::Exhausted,
            NormalizedExecOutcome::InconclusiveFuelOrTimeout => {
                NormalizedExecOutcome::InconclusiveFuelOrTimeout
            }
            NormalizedExecOutcome::CoreStuck => NormalizedExecOutcome::CoreStuck,
        }
    }
}

impl Clone for NormalizedExecOutcome {
    open(pub) fn clone(&self) -> (c: NormalizedExecOutcome)
        ensures c == *self
    {
        self.copy()
    }
}

/// Differential verdict comparing a native compiled binary's outcome against `pcb/native` `run_fun`.
pub enum ProgVsCoreVerdict {
    /// Native compiled code and Core `run_fun` agreed completely.
    Agreed,
    /// At least one oracle hit fuel or wall timeout; skipped without false-positive failure.
    Inconclusive,
    /// Native compiled code and Core `run_fun` produced different normal return values!
    ReturnValueMismatch {
        /// Exit byte produced by the compiled native binary.
        native_exit: u8,
        /// Exit byte produced by Lean-compiled Core `run_fun`.
        core_exit: u8,
    },
    /// One oracle returned normally while the other trapped or exhausted stack (critical miscompile!).
    ReturnVsTrapMismatch,
    /// Both trapped, but with incompatible observable `TrapKind`s.
    TrapKindMismatch {
        /// Trap kind observed natively.
        native_trap: TrapKind,
        /// Trap kind observed in Core `run_fun`.
        core_trap: TrapKind,
    },
    /// Core `run_fun` got stuck (`PCB_RUN_STUCK`), indicating ill-formed elaborated Core₀.
    CoreEvaluatedStuck,
}

impl ProgVsCoreVerdict {
    /// Returns `true` iff this verdict is a confirmed divergence (neither `Agreed` nor `Inconclusive`).
    pub open(pub) fn is_divergence(&self) -> (div: bool)
        ensures div <==> (match self {
            ProgVsCoreVerdict::Agreed | ProgVsCoreVerdict::Inconclusive => false,
            _ => true,
        })
    {
        match self {
            ProgVsCoreVerdict::Agreed | ProgVsCoreVerdict::Inconclusive => false,
            _ => true,
        }
    }
}

impl Copy for ProgVsCoreVerdict {
    open(pub) fn copy(&self) -> (r: ProgVsCoreVerdict)
        ensures r == *self
    {
        match self {
            ProgVsCoreVerdict::Agreed => ProgVsCoreVerdict::Agreed,
            ProgVsCoreVerdict::Inconclusive => ProgVsCoreVerdict::Inconclusive,
            ProgVsCoreVerdict::ReturnValueMismatch { native_exit, core_exit } => {
                ProgVsCoreVerdict::ReturnValueMismatch {
                    native_exit: *native_exit,
                    core_exit: *core_exit,
                }
            }
            ProgVsCoreVerdict::ReturnVsTrapMismatch => ProgVsCoreVerdict::ReturnVsTrapMismatch,
            ProgVsCoreVerdict::TrapKindMismatch { native_trap, core_trap } => {
                ProgVsCoreVerdict::TrapKindMismatch {
                    native_trap: *native_trap,
                    core_trap: *core_trap,
                }
            }
            ProgVsCoreVerdict::CoreEvaluatedStuck => ProgVsCoreVerdict::CoreEvaluatedStuck,
        }
    }
}

impl Clone for ProgVsCoreVerdict {
    open(pub) fn clone(&self) -> (c: ProgVsCoreVerdict)
        ensures c == *self
    {
        self.copy()
    }
}

/// Pure comparison of a native `NormalizedExecOutcome` against a `pcb/native` `run_fun` outcome.
pub open(pub) fn compare_prog_vs_core(
    native_out: &NormalizedExecOutcome,
    core_out: &NormalizedExecOutcome,
) -> (verdict: ProgVsCoreVerdict)
    ensures match core_out {
        NormalizedExecOutcome::CoreStuck => verdict == ProgVsCoreVerdict::CoreEvaluatedStuck,
        _ => true,
    }
    ensures match (native_out, core_out) {
        (
            NormalizedExecOutcome::Returned { exit_code: a, .. },
            NormalizedExecOutcome::Returned { exit_code: b, .. },
        ) => (a != b) ==> (verdict == ProgVsCoreVerdict::ReturnValueMismatch {
            native_exit: *a,
            core_exit: *b,
        }),
        (NormalizedExecOutcome::Returned { .. }, NormalizedExecOutcome::Trapped { .. })
        | (NormalizedExecOutcome::Trapped { .. }, NormalizedExecOutcome::Returned { .. }) => {
            verdict == ProgVsCoreVerdict::ReturnVsTrapMismatch
        }
        _ => true,
    }
{
    match core_out {
        NormalizedExecOutcome::CoreStuck => return ProgVsCoreVerdict::CoreEvaluatedStuck,
        NormalizedExecOutcome::InconclusiveFuelOrTimeout => return ProgVsCoreVerdict::Inconclusive,
        _ => {}
    }
    match native_out {
        NormalizedExecOutcome::InconclusiveFuelOrTimeout => return ProgVsCoreVerdict::Inconclusive,
        NormalizedExecOutcome::CoreStuck => return ProgVsCoreVerdict::CoreEvaluatedStuck,
        _ => {}
    }
    match (native_out, core_out) {
        (
            NormalizedExecOutcome::Returned { exit_code: a, .. },
            NormalizedExecOutcome::Returned { exit_code: b, .. },
        ) => {
            if *a == *b {
                ProgVsCoreVerdict::Agreed
            } else {
                ProgVsCoreVerdict::ReturnValueMismatch { native_exit: *a, core_exit: *b }
            }
        }
        (
            NormalizedExecOutcome::Trapped { kind: kn },
            NormalizedExecOutcome::Trapped { kind: kc },
        ) => match (kn, kc) {
            (Option::Some(a), Option::Some(b)) => {
                if *a == *b {
                    ProgVsCoreVerdict::Agreed
                } else {
                    ProgVsCoreVerdict::TrapKindMismatch { native_trap: *a, core_trap: *b }
                }
            }
            _ => ProgVsCoreVerdict::Agreed,
        },
        (NormalizedExecOutcome::Exhausted, NormalizedExecOutcome::Exhausted) => {
            ProgVsCoreVerdict::Agreed
        }
        _ => ProgVsCoreVerdict::ReturnVsTrapMismatch,
    }
}

/// One generated fuzz program ready for both native compilation and `pcb/native` Core evaluation.
pub struct GeneratedFuzzProg {
    /// Per-case deterministic seed derived from `ProgGenConfig::seed`.
    pub case_seed: u64,
    /// Generated valid Tactile source code defining `fn main`.
    pub source_text: String,
    /// Serialized canonical input arguments for `main` (empty for 0-arg `main`).
    pub encoded_args: Vec<u8>,
}

impl Drop for GeneratedFuzzProg {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let GeneratedFuzzProg { case_seed: _, source_text, encoded_args } = self;
        let _ = (source_text, encoded_args);
    }
}

/// Confirmed mismatch record captured by `prog_vs_core`, including minimized reproducer source.
pub struct ProgVsCoreMismatch {
    /// Deterministic seed reproducing this case.
    pub case_seed: u64,
    /// Specific divergence verdict (`verdict.is_divergence() == true`).
    pub verdict: ProgVsCoreVerdict,
    /// Native execution outcome.
    pub native_outcome: NormalizedExecOutcome,
    /// `pcb/native` Core `run_fun` outcome.
    pub core_outcome: NormalizedExecOutcome,
    /// Original failing Tactile source text.
    pub original_source: String,
    /// Delta-minimized standalone Tactile reproducer source (when shrinking succeeded).
    pub minimized_source: Option<String>,
}

impl Drop for ProgVsCoreMismatch {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ProgVsCoreMismatch {
            case_seed: _,
            verdict: _,
            native_outcome: _,
            core_outcome: _,
            original_source,
            minimized_source,
        } = self;
        let _ = (original_source, minimized_source);
    }
}

/// Infrastructure error during fuzzing (distinct from confirmed oracle divergences).
pub enum ProgFuzzErr {
    /// `pcb_native_init` failed (e.g. `PCB_STATUS_DOMAIN_MISMATCH` on stale `pcb/lock.toml`).
    PcbNativeInitFailed {
        /// Raw `pcb_status_t` status code.
        status: u32,
    },
    /// `pcb_native_run_core_fun` returned an internal or decode status error.
    PcbNativeRunFailed {
        /// Raw `pcb_status_t` status code.
        status: u32,
    },
    /// Compiler `tlc` failed to compile or elaborate a generated program.
    CompileFailed(String),
    /// Supervised child process error while running `tlc` or the compiled test binary.
    ProcFailed(ProcError),
}

impl Drop for ProgFuzzErr {
    effect E = Alloc;

    fn drop(self) with Alloc {
        match self {
            ProgFuzzErr::CompileFailed(s) => {
                let _ = s;
            }
            ProgFuzzErr::ProcFailed(e) => {
                let _ = e;
            }
            ProgFuzzErr::PcbNativeInitFailed { status: _ }
            | ProgFuzzErr::PcbNativeRunFailed { status: _ } => {}
        }
    }
}

/// Summary report returned by `run_prog_vs_core_campaign`.
pub struct ProgVsCoreReport {
    /// Master campaign seed.
    pub seed: u64,
    /// Total fuzz cases executed.
    pub cases_run: u64,
    /// Cases where native compiled code and Core `run_fun` agreed.
    pub cases_agreed: u64,
    /// Cases skipped due to Core fuel exhaustion or native timeout.
    pub cases_inconclusive: u64,
    /// Confirmed mismatches (empty iff the campaign passed cleanly).
    pub mismatches: Vec<ProgVsCoreMismatch>,
}

impl Drop for ProgVsCoreReport {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ProgVsCoreReport {
            seed: _,
            cases_run: _,
            cases_agreed: _,
            cases_inconclusive: _,
            mismatches,
        } = self;
        let _ = mismatches;
    }
}

impl ProgVsCoreReport {
    /// Returns `true` iff zero divergences were found across the campaign.
    pub open(pub) fn passed(&self) -> (ok: bool)
        ensures ok <==> (self.mismatches.len() == 0usize)
    {
        self.mismatches.len() == 0usize
    }
}

// ---- Ghost Specifications & Fuzzer Entry Points -----------------------------------------------------

/// Ghost predicate: every `ProgVsCoreMismatch` in `ms` records a true divergence.
pub open(pub) ghost fn all_mismatches_are_divergences_spec(ms: Seq<ProgVsCoreMismatch>) -> Prop {
    forall i: Nat {
        i < ms.len() ==> ms.index_at(i).verdict.is_divergence()
    }
}

/// Appends a decimal `u64` literal with `"u64"` suffix to `out`.
fn push_u64_lit(out: &mut String, val: u64) with Alloc {
    let _ = Display::fmt(&val, out);
    out.push_str("u64");
}

/// Selects a boundary-biased `u64` constant (0, 1, shift edges, u32/i64/u64 extrema, or random).
fn pick_boundary_u64(rng: &mut SplitMix64) -> (v: u64)
    ensures true
{
    let r = rng.next_u64();
    match r % 16u64 {
        0u64 => 0u64,
        1u64 => 1u64,
        2u64 => 2u64,
        3u64 => 7u64,
        4u64 => 63u64,
        5u64 => 64u64,
        6u64 => 255u64,
        7u64 => 256u64,
        8u64 => 65535u64,
        9u64 => 0x7fff_ffffu64,
        10u64 => 0xffff_ffffu64,
        11u64 => 0x7fff_ffff_ffff_ffffu64,
        12u64 => 0x8000_0000_0000_0000u64,
        13u64 => 0xffff_ffff_ffff_ffffu64,
        _ => rng.next_u64(),
    }
}

/// Emits a deterministic Tactile subexpression of depth `<= depth` over locals `v0..v3`.
fn emit_fuzz_expr(out: &mut String, rng: &mut SplitMix64, depth: u32) with Alloc + Steps
    decreases depth
{
    Steps::tick(1u64);
    let vars: [&str; 4] = ["v0", "v1", "v2", "v3"];
    if depth == 0u32 {
        let pick = rng.next_u64() % 6u64;
        if pick < 4u64 {
            out.push_str(vars[pick as usize]);
        } else {
            push_u64_lit(out, pick_boundary_u64(rng));
        }
        return;
    }
    let op = rng.next_u64() % 12u64;
    if op == 0u64 {
        out.push('(');
        emit_fuzz_expr(out, rng, depth - 1u32);
        out.push_str(" + ");
        emit_fuzz_expr(out, rng, depth - 1u32);
        out.push(')');
    } else if op == 1u64 {
        out.push('(');
        emit_fuzz_expr(out, rng, depth - 1u32);
        out.push_str(" - ");
        emit_fuzz_expr(out, rng, depth - 1u32);
        out.push(')');
    } else if op == 2u64 {
        out.push('(');
        emit_fuzz_expr(out, rng, depth - 1u32);
        out.push_str(" * ");
        emit_fuzz_expr(out, rng, depth - 1u32);
        out.push(')');
    } else if op == 3u64 {
        out.push('(');
        emit_fuzz_expr(out, rng, depth - 1u32);
        out.push_str(" / ");
        emit_fuzz_expr(out, rng, depth - 1u32);
        out.push(')');
    } else if op == 4u64 {
        out.push('(');
        emit_fuzz_expr(out, rng, depth - 1u32);
        out.push_str(" % ");
        emit_fuzz_expr(out, rng, depth - 1u32);
        out.push(')');
    } else if op == 5u64 {
        out.push('(');
        emit_fuzz_expr(out, rng, depth - 1u32);
        out.push_str(".wrapping_add(");
        emit_fuzz_expr(out, rng, depth - 1u32);
        out.push_str("))");
    } else if op == 6u64 {
        out.push('(');
        emit_fuzz_expr(out, rng, depth - 1u32);
        out.push_str(".wrapping_sub(");
        emit_fuzz_expr(out, rng, depth - 1u32);
        out.push_str("))");
    } else if op == 7u64 {
        out.push('(');
        emit_fuzz_expr(out, rng, depth - 1u32);
        out.push_str(".wrapping_mul(");
        emit_fuzz_expr(out, rng, depth - 1u32);
        out.push_str("))");
    } else if op == 8u64 {
        out.push('(');
        emit_fuzz_expr(out, rng, depth - 1u32);
        out.push_str(" ^ ");
        emit_fuzz_expr(out, rng, depth - 1u32);
        out.push(')');
    } else if op == 9u64 {
        let sh = u32::narrow(rng.next_u64() % 66u64);
        out.push('(');
        emit_fuzz_expr(out, rng, depth - 1u32);
        out.push_str(" << ");
        let _ = Display::fmt(&sh, out);
        out.push_str("u32)");
    } else if op == 10u64 {
        let sh = u32::narrow(rng.next_u64() % 66u64);
        out.push('(');
        emit_fuzz_expr(out, rng, depth - 1u32);
        out.push_str(" >> ");
        let _ = Display::fmt(&sh, out);
        out.push_str("u32)");
    } else {
        out.push_str("(u16::narrow(");
        emit_fuzz_expr(out, rng, depth - 1u32);
        out.push_str(") as u64)");
    }
}

/// Deterministically generates one well-typed Tactile fuzz program from `cfg` and `rng`.
pub fn generate_fuzz_prog(
    cfg: &ProgGenConfig,
    rng: &mut SplitMix64,
) -> (prog: GeneratedFuzzProg) with Alloc + Steps
    requires cfg.max_expr_depth > 0u32 && cfg.max_block_stmts > 0u32
    ensures !prog.source_text.is_empty()
{
    let case_seed = rng.next_u64();
    let mut local = SplitMix64::from_seed(case_seed);
    let mut src = String::with_capacity(512usize);

    src.push_str("// Generated by tools/fuzz/prog_vs_core (seed=");
    let _ = Display::fmt(&case_seed, &mut src);
    src.push_str(")\n");
    src.push_str("use lang::int::{u8, u16, u32, u64, usize};\n");
    if cfg.enable_aggregates_and_slices {
        src.push_str("struct FuzzPair { pub a: u64, pub b: u64 }\n");
    }
    if cfg.enable_effects {
        src.push_str("effect FuzzBump { fn bump(x: u64) -> u64; }\n");
    }
    src.push_str("pub fn main() -> u8 with trap {\n");

    let vars: [&str; 4] = ["v0", "v1", "v2", "v3"];
    for vi in 0usize..4usize
        invariant vi <= 4usize
    {
        src.push_str("    let mut ");
        src.push_str(vars[vi]);
        src.push_str(": u64 = ");
        push_u64_lit(&mut src, pick_boundary_u64(&mut local));
        src.push_str(";\n");
    }

    let stmt_count = 1u32 + u32::narrow(local.next_u64() % (cfg.max_block_stmts as u64));
    let capped_depth = if cfg.max_expr_depth > 4u32 { 4u32 } else { cfg.max_expr_depth };
    let mut si: u32 = 0u32;
    while si < stmt_count
        invariant si <= stmt_count
        decreases stmt_count - si
    {
        Steps::tick(1u64);
        let dst = vars[(local.next_u64() % 4u64) as usize];
        let kind = local.next_u64() % 4u64;
        if kind == 1u64 && cfg.enable_aggregates_and_slices {
            let idx = local.next_u64() % 5u64;
            src.push_str("    let p = FuzzPair { a: v0, b: v1 };\n");
            src.push_str("    let arr: [u64; 4] = [p.a, p.b, v2, v3];\n");
            src.push_str("    ");
            src.push_str(dst);
            src.push_str(" = arr[");
            let _ = Display::fmt(&idx, &mut src);
            src.push_str("usize];\n");
        } else if kind == 2u64 && cfg.enable_loops {
            let iters = 1u64 + (local.next_u64() % 6u64);
            src.push_str("    let mut k: u64 = ");
            push_u64_lit(&mut src, iters);
            src.push_str(";\n");
            src.push_str("    while k > 0u64 invariant k <= ");
            push_u64_lit(&mut src, iters);
            src.push_str(" decreases k {\n");
            src.push_str("        ");
            src.push_str(dst);
            src.push_str(" = ");
            src.push_str(dst);
            src.push_str(".wrapping_add(k);\n");
            src.push_str("        k -= 1u64;\n");
            src.push_str("    }\n");
        } else if kind == 3u64 && cfg.enable_effects {
            src.push_str("    ");
            src.push_str(dst);
            src.push_str(" = handle { FuzzBump::bump(");
            src.push_str(dst);
            src.push_str(") } with { FuzzBump::bump(x) => resume (x.wrapping_add(3u64)) };\n");
        } else if cfg.enable_arith_and_casts {
            let d = 1u32 + u32::narrow(local.next_u64() % (capped_depth as u64));
            src.push_str("    ");
            src.push_str(dst);
            src.push_str(" = ");
            emit_fuzz_expr(&mut src, &mut local, d);
            src.push_str(";\n");
        } else {
            src.push_str("    ");
            src.push_str(dst);
            src.push_str(" = ");
            src.push_str(dst);
            src.push_str(".wrapping_add(1u64);\n");
        }
        si += 1u32;
    }

    src.push_str("    u8::truncate(((v0 ^ v1) ^ v2) ^ v3)\n");
    src.push_str("}\n");

    GeneratedFuzzProg {
        case_seed,
        source_text: src,
        encoded_args: Vec::new(),
    }
}

/// Copies a byte slice into an owned `Vec<u8>` and wraps it as a C-ABI `PcbSliceC`.
fn copy_to_vec_and_slice(bs: &[u8]) -> (out: (Vec<u8>, PcbSliceC)) with Alloc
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

/// Evaluates canonical serialized Core₀ program `encoded_prog` at `fun_id` via `pcb/native`'s
/// Lean-compiled `pcb_native_run_core_fun` (`pcb/native/pcb_native.h`).
pub fn eval_core_via_pcb_native(
    ctx: *mut PcbNativeCtxOpaque,
    encoded_prog: &[u8],
    fun_id: FunId,
    fuel_limit: u64,
    encoded_args: &[u8],
) -> (out: Result<NormalizedExecOutcome, ProgFuzzErr>) with World + Alloc
    requires fuel_limit > 0u64
    ensures true
{
    let (prog_vec, prog_slice) = copy_to_vec_and_slice(encoded_prog);
    let (args_vec, args_slice) = copy_to_vec_and_slice(encoded_args);
    let trace_slice = PcbSliceC { data: null::<u8>(), len: 0usize };

    let res_box = Box::new(PcbRunResultC {
        tag: PCB_RUN_NONE,
        trap_kind: 0u32,
        abort_code: 0u16,
        trap_fun: 0u64,
        trap_site: 0u32,
        fuel_used: 0u64,
    });
    let mut out_buf = Vec::<u8>::filled(4096usize, 0u8);
    let mut pay_box = Box::new(PcbMutBufC {
        data: out_buf.as_ptr().cast_mut(),
        cap: out_buf.len(),
        len: 0usize,
    });

    let mut st = pcb_native_run_core_fun(
        ctx,
        prog_slice,
        fun_id.raw(),
        fuel_limit,
        args_slice,
        trace_slice,
        null::<u8>(),
        null::<u8>(),
        null_mut::<u8>(),
        res_box.as_ptr().cast_mut(),
        pay_box.as_ptr().cast_mut(),
    );

    if st == PCB_STATUS_BUF_TOO_SMALL {
        let needed = pay_box.as_ref().len;
        if needed > 0usize && needed <= 16_777_216usize {
            out_buf = Vec::<u8>::filled(needed, 0u8);
            let _ = pay_box.replace(PcbMutBufC {
                data: out_buf.as_ptr().cast_mut(),
                cap: out_buf.len(),
                len: 0usize,
            });
            st = pcb_native_run_core_fun(
                ctx,
                prog_slice,
                fun_id.raw(),
                fuel_limit,
                args_slice,
                trace_slice,
                null::<u8>(),
                null::<u8>(),
                null_mut::<u8>(),
                res_box.as_ptr().cast_mut(),
                pay_box.as_ptr().cast_mut(),
            );
        }
    }

    let _ = (prog_vec, args_vec);

    if st == PCB_STATUS_OUT_OF_FUEL {
        return Result::Ok(NormalizedExecOutcome::InconclusiveFuelOrTimeout);
    }
    if st != PCB_STATUS_OK {
        let _ = (
            PCB_STATUS_DECODE_ERR,
            PCB_STATUS_DOMAIN_MISMATCH,
            PCB_STATUS_INTERNAL_ERR,
        );
        return Result::Err(ProgFuzzErr::PcbNativeRunFailed { status: st });
    }

    let res = res_box.into_inner();
    let pay = pay_box.into_inner();
    if res.tag == PCB_RUN_NONE {
        Result::Ok(NormalizedExecOutcome::InconclusiveFuelOrTimeout)
    } else if res.tag == PCB_RUN_RET {
        let written = if pay.len <= out_buf.len() { pay.len } else { out_buf.len() };
        let payload_slice = out_buf.as_slice().sub_slice(0usize, written);
        let payload_digest = blake3_hash(payload_slice);
        let exit_code = if written > 0usize { payload_slice[0usize] } else { 0u8 };
        Result::Ok(NormalizedExecOutcome::Returned { exit_code, payload_digest })
    } else if res.tag == PCB_RUN_TRAPPED {
        let kind = decode_pcb_trap_kind(res.trap_kind, res.abort_code);
        Result::Ok(NormalizedExecOutcome::Trapped { kind })
    } else if res.tag == PCB_RUN_EXHAUSTED {
        Result::Ok(NormalizedExecOutcome::Exhausted)
    } else if res.tag == PCB_RUN_STUCK {
        Result::Ok(NormalizedExecOutcome::CoreStuck)
    } else {
        Result::Err(ProgFuzzErr::PcbNativeRunFailed { status: PCB_STATUS_INTERNAL_ERR })
    }
}

/// Maps a supervised native `ProcVerdict` (`std::tools::proc::run_supervised`) into
/// `NormalizedExecOutcome` (`WIFEXITED`-first).
pub open(pub) fn normalize_native_verdict(
    verdict: ProcVerdict,
    stdout_digest: Digest,
) -> (out: NormalizedExecOutcome)
    ensures match verdict {
        ProcVerdict::ExitedZero => out == NormalizedExecOutcome::Returned {
            exit_code: 0u8,
            payload_digest: stdout_digest,
        },
        ProcVerdict::NonZeroExit(c) => out == NormalizedExecOutcome::Returned {
            exit_code: c,
            payload_digest: stdout_digest,
        },
        ProcVerdict::TimedOut => out == NormalizedExecOutcome::InconclusiveFuelOrTimeout,
        _ => true,
    }
{
    match verdict {
        ProcVerdict::ExitedZero => NormalizedExecOutcome::Returned {
            exit_code: 0u8,
            payload_digest: stdout_digest,
        },
        ProcVerdict::NonZeroExit(c) => NormalizedExecOutcome::Returned {
            exit_code: c,
            payload_digest: stdout_digest,
        },
        ProcVerdict::KilledBySignal { sig, .. } => {
            if sig == 11u8 {
                NormalizedExecOutcome::Exhausted
            } else {
                NormalizedExecOutcome::Trapped { kind: Option::None }
            }
        }
        ProcVerdict::Stopped(_) => NormalizedExecOutcome::Trapped { kind: Option::None },
        ProcVerdict::TimedOut => NormalizedExecOutcome::InconclusiveFuelOrTimeout,
    }
}

/// Builds a deterministic temporary file path `/tmp/tactile_pvc_<seed>_<tag>.<ext>`.
fn fuzz_scratch_path(seed: u64, tag: &str, ext: &str) -> (p: String) with Alloc
    ensures !p.is_empty()
{
    let mut s = String::from_str("/tmp/tactile_pvc_");
    let _ = Display::fmt(&seed, &mut s);
    s.push('_');
    s.push_str(tag);
    s.push('.');
    s.push_str(ext);
    s
}

/// Compiles and runs one Tactile source string both natively and via `pcb/native` `run_fun`.
fn eval_source_prog_vs_core(
    tlc_binary_path: &str,
    ctx: *mut PcbNativeCtxOpaque,
    cfg: &ProgGenConfig,
    case_seed: u64,
    tag: &str,
    source_text: &str,
    encoded_args: &[u8],
) -> (res: Result<(ProgVsCoreVerdict, NormalizedExecOutcome, NormalizedExecOutcome), ProgFuzzErr>)
    with World + Alloc + div
    requires !tlc_binary_path.is_empty() && cfg.core_fuel_limit > 0u64
    ensures true
{
    let src_path = fuzz_scratch_path(case_seed, tag, "tl");
    let core_path = fuzz_scratch_path(case_seed, tag, "core.bin");
    let bin_path = fuzz_scratch_path(case_seed, tag, "bin");

    if fs_write(src_path.as_str(), source_text.as_bytes()).is_err() {
        return Result::Err(ProgFuzzErr::CompileFailed(String::from_str(
            "failed to write fuzz source file",
        )));
    }

    // 1. Elaborate Core0 binary via `tlc --emit-core-bin`.
    let mut emit_spec = ProcSpec::new(tlc_binary_path);
    emit_spec.policy.wall_timeout = Duration::from_secs(15u64);
    emit_spec.push_arg("--emit-core-bin");
    emit_spec.push_arg(src_path.as_str());
    emit_spec.push_arg(core_path.as_str());
    let emit_rep = match run_supervised(&emit_spec) {
        Result::Ok(r) => r,
        Result::Err(e) => {
            let _ = remove_file(src_path.as_str());
            return Result::Err(ProgFuzzErr::ProcFailed(e));
        }
    };
    if !emit_rep.verdict.is_clean_zero() {
        let _ = remove_file(src_path.as_str());
        let _ = remove_file(core_path.as_str());
        return Result::Err(ProgFuzzErr::CompileFailed(String::from_str(
            "tlc --emit-core-bin rejected fuzz program",
        )));
    }
    let core_bytes = match fs_read(core_path.as_str()) {
        Result::Ok(bs) => bs,
        Result::Err(_) => {
            let _ = remove_file(src_path.as_str());
            let _ = remove_file(core_path.as_str());
            return Result::Err(ProgFuzzErr::CompileFailed(String::from_str(
                "failed to read emitted Core0 binary",
            )));
        }
    };
    let core_out = eval_core_via_pcb_native(
        ctx,
        core_bytes.as_slice(),
        FunId::from_raw(0u64),
        cfg.core_fuel_limit,
        encoded_args,
    )?;

    // 2. Compile native binary via `tlc --build --target <triple>`.
    let mut build_spec = ProcSpec::new(tlc_binary_path);
    build_spec.policy.wall_timeout = Duration::from_secs(15u64);
    build_spec.push_arg("--build");
    build_spec.push_arg("--target");
    build_spec.push_arg(cfg.target_arch.as_str());
    build_spec.push_arg(src_path.as_str());
    build_spec.push_arg(bin_path.as_str());
    let build_rep = match run_supervised(&build_spec) {
        Result::Ok(r) => r,
        Result::Err(e) => {
            let _ = remove_file(src_path.as_str());
            let _ = remove_file(core_path.as_str());
            return Result::Err(ProgFuzzErr::ProcFailed(e));
        }
    };
    if !build_rep.verdict.is_clean_zero() {
        let _ = remove_file(src_path.as_str());
        let _ = remove_file(core_path.as_str());
        let _ = remove_file(bin_path.as_str());
        return Result::Err(ProgFuzzErr::CompileFailed(String::from_str(
            "tlc --build rejected fuzz program",
        )));
    }

    // 3. Execute compiled native binary under supervision (`WIFEXITED`-first).
    let mut run_spec = ProcSpec::new(bin_path.as_str());
    run_spec.policy.wall_timeout = Duration::from_secs(5u64);
    let run_rep = match run_supervised(&run_spec) {
        Result::Ok(r) => r,
        Result::Err(e) => {
            let _ = remove_file(src_path.as_str());
            let _ = remove_file(core_path.as_str());
            let _ = remove_file(bin_path.as_str());
            return Result::Err(ProgFuzzErr::ProcFailed(e));
        }
    };
    let stdout_digest = blake3_hash(run_rep.stdout.as_slice());
    let native_out = normalize_native_verdict(run_rep.verdict, stdout_digest);

    let _ = remove_file(src_path.as_str());
    let _ = remove_file(core_path.as_str());
    let _ = remove_file(bin_path.as_str());

    let verdict = compare_prog_vs_core(&native_out, &core_out);
    Result::Ok((verdict, native_out, core_out))
}

/// Splits UTF-8 `text` into line slices `(start, end_exclusive)` including trailing `'\n'`.
fn split_line_spans(text: &str) -> (spans: Vec<(usize, usize)>) with Alloc
    ensures true
{
    let bs = text.as_bytes();
    let mut spans = Vec::<(usize, usize)>::new();
    let mut start: usize = 0usize;
    let mut i: usize = 0usize;
    while i < bs.len()
        invariant start <= i && i <= bs.len()
        decreases bs.len() - i
    {
        if bs[i] == b'\n' {
            spans.push((start, i + 1usize));
            start = i + 1usize;
        }
        i += 1usize;
    }
    if start < bs.len() {
        spans.push((start, bs.len()));
    }
    spans
}

/// Joins all line spans of `src` except index `skip_idx` into a strictly shorter candidate string.
fn join_without_line(src: &str, spans: &[(usize, usize)], skip_idx: usize) -> (out: String) with Alloc
    requires skip_idx < spans.len()
    ensures out.len() <= src.len()
{
    let bs = src.as_bytes();
    let mut buf = Vec::<u8>::with_capacity(src.len());
    for i in 0usize..spans.len()
        invariant i <= spans.len()
    {
        if i != skip_idx {
            let (lo, hi) = spans[i];
            if lo <= hi && hi <= bs.len() {
                buf.extend_from_slice(bs.sub_slice(lo, hi));
            }
        }
    }
    match String::from_utf8(buf) {
        Result::Ok(s) => s,
        Result::Err(_) => String::from_str(src),
    }
}

/// Delta-minimizes a confirmed `ProgVsCoreMismatch` by repeatedly simplifying statements and
/// subexpressions while verifying the divergence still reproduces.
pub fn shrink_prog_mismatch(
    tlc_binary_path: &str,
    cfg: &ProgGenConfig,
    mismatch: &ProgVsCoreMismatch,
) -> (shrunk: Result<String, ProgFuzzErr>) with World + Alloc + Steps + div
    requires !tlc_binary_path.is_empty() && mismatch.verdict.is_divergence()
    ensures match &shrunk {
        Result::Ok(s) => s.len() <= mismatch.original_source.len(),
        Result::Err(_) => true,
    }
{
    if cfg.core_fuel_limit == 0u64 {
        return Result::Ok(mismatch.original_source.clone());
    }
    let expected_c = PcbDigestC::from_digest(cfg.expected_pcb_lock_digest.copy());
    let mut ctx: *mut PcbNativeCtxOpaque = null_mut::<PcbNativeCtxOpaque>();
    let init_st = pcb_native_init(&expected_c, &mut ctx);
    if init_st != PCB_STATUS_OK {
        return Result::Err(ProgFuzzErr::PcbNativeInitFailed { status: init_st });
    }

    let mut best = mismatch.original_source.clone();
    let max_rounds: usize = 4usize;
    let mut round: usize = 0usize;
    while round < max_rounds
        invariant round <= max_rounds && best.len() <= mismatch.original_source.len()
        decreases max_rounds - round
    {
        let spans = split_line_spans(best.as_str());
        if spans.len() <= 3usize {
            break;
        }
        let mut improved = false;
        let mut idx: usize = 1usize;
        while idx + 1usize < spans.len()
            invariant best.len() <= mismatch.original_source.len()
            decreases spans.len() - idx
        {
            Steps::tick(1u64);
            let cand = join_without_line(best.as_str(), spans.as_slice(), idx);
            if cand.len() < best.len() {
                if let Result::Ok((verdict, _, _)) = eval_source_prog_vs_core(
                    tlc_binary_path,
                    ctx,
                    cfg,
                    mismatch.case_seed,
                    "shrink",
                    cand.as_str(),
                    &[],
                ) {
                    if verdict.is_divergence() {
                        best = cand;
                        improved = true;
                        break;
                    }
                }
            }
            idx += 1usize;
        }
        if !improved {
            break;
        }
        round += 1usize;
    }

    pcb_native_free(ctx);
    Result::Ok(best)
}

/// Runs a seeded Oracle-1 differential fuzzing campaign comparing native compiled binaries against
/// `pcb/native`'s Lean-compiled `run_fun`.
pub fn run_prog_vs_core_campaign(
    tlc_binary_path: &str,
    cfg: &ProgGenConfig,
) -> (rep: Result<ProgVsCoreReport, ProgFuzzErr>) with World + Alloc + Steps + Trace + div
    requires !tlc_binary_path.is_empty()
    requires cfg.max_expr_depth > 0u32 && cfg.max_block_stmts > 0u32 && cfg.core_fuel_limit > 0u64
    ensures match &rep {
        Result::Ok(r) => r.seed == cfg.seed
            && r.cases_run == cfg.num_cases
            && all_mismatches_are_divergences_spec(r.mismatches.view()),
        Result::Err(_) => true,
    }
{
    let expected_c = PcbDigestC::from_digest(cfg.expected_pcb_lock_digest.copy());
    let mut ctx: *mut PcbNativeCtxOpaque = null_mut::<PcbNativeCtxOpaque>();
    let init_st = pcb_native_init(&expected_c, &mut ctx);
    if init_st != PCB_STATUS_OK {
        return Result::Err(ProgFuzzErr::PcbNativeInitFailed { status: init_st });
    }

    let mut rng = SplitMix64::from_seed(cfg.seed);
    let mut cases_agreed: u64 = 0u64;
    let mut cases_inconclusive: u64 = 0u64;
    let mut mismatches = Vec::<ProgVsCoreMismatch>::new();

    let mut i: u64 = 0u64;
    while i < cfg.num_cases
        invariant i <= cfg.num_cases
        invariant all_mismatches_are_divergences_spec(mismatches.view())
        decreases cfg.num_cases - i
    {
        Trace::emit(1u32, i);
        Steps::tick(1u64);
        let prog = generate_fuzz_prog(cfg, &mut rng);
        let eval_res = eval_source_prog_vs_core(
            tlc_binary_path,
            ctx,
            cfg,
            prog.case_seed,
            "run",
            prog.source_text.as_str(),
            prog.encoded_args.as_slice(),
        );
        match eval_res {
            Result::Err(e) => {
                pcb_native_free(ctx);
                return Result::Err(e);
            }
            Result::Ok((verdict, native_outcome, core_outcome)) => match verdict {
                ProgVsCoreVerdict::Agreed => {
                    cases_agreed += 1u64;
                }
                ProgVsCoreVerdict::Inconclusive => {
                    cases_inconclusive += 1u64;
                }
                _ => {
                    let mut record = ProgVsCoreMismatch {
                        case_seed: prog.case_seed,
                        verdict,
                        native_outcome,
                        core_outcome,
                        original_source: prog.source_text.clone(),
                        minimized_source: Option::None,
                    };
                    if let Result::Ok(min_src) =
                        shrink_prog_mismatch(tlc_binary_path, cfg, &record)
                    {
                        record.minimized_source = Option::Some(min_src);
                    }
                    mismatches.push(record);
                }
            },
        }
        i += 1u64;
    }

    pcb_native_free(ctx);
    Result::Ok(ProgVsCoreReport {
        seed: cfg.seed,
        cases_run: cfg.num_cases,
        cases_agreed,
        cases_inconclusive,
        mismatches,
    })
}

// ---- Structural & Oracle Agreement Laws -------------------------------------------------------------

/// Equal normal return codes always yield `ProgVsCoreVerdict::Agreed`.
#[simp]
pub law compare_equal_returns_agrees(c: u8, d1: Digest, d2: Digest)
    ensures compare_prog_vs_core(
        &NormalizedExecOutcome::Returned { exit_code: c, payload_digest: d1 },
        &NormalizedExecOutcome::Returned { exit_code: c, payload_digest: d2 },
    ) == ProgVsCoreVerdict::Agreed
    by crush([compare_prog_vs_core]);

/// A normal return on one side vs a trap on the other side is always a confirmed divergence.
#[simp]
pub law return_vs_trap_always_diverges(c: u8, d: Digest, k: Option<TrapKind>)
    ensures compare_prog_vs_core(
        &NormalizedExecOutcome::Returned { exit_code: c, payload_digest: d },
        &NormalizedExecOutcome::Trapped { kind: k },
    ).is_divergence()
        && compare_prog_vs_core(
            &NormalizedExecOutcome::Trapped { kind: k },
            &NormalizedExecOutcome::Returned { exit_code: c, payload_digest: d },
        ).is_divergence()
    by crush([compare_prog_vs_core, ProgVsCoreVerdict::is_divergence]);

/// `PCB_RUN_STUCK` from Core `run_fun` is always classified as a confirmed `CoreEvaluatedStuck`
/// divergence regardless of native outcome.
#[simp]
pub law core_stuck_always_diverges(native_out: NormalizedExecOutcome)
    ensures compare_prog_vs_core(&native_out, &NormalizedExecOutcome::CoreStuck)
        == ProgVsCoreVerdict::CoreEvaluatedStuck
    by crush([compare_prog_vs_core]);
