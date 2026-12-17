//! Untrusted `pcb/native` C-ABI pre-check runner with binary-search pass bisection on refusal
//! (`compiler/passes/precheck.tl`).
//!
//!, and binds
//! `pcb/native/pcb_native.h` directly:
//! - Runs the compiled-from-Lean native checker **once** per composed per-function check
//!   (`inst_check`, `Sim<CoreMir>`, `Sim<MirA64>`/`Sim<MirX64>`, `layout_check`) and once per
//!   whole-program check (`link_check`, `data_check`) — never pre-checking individual passes up
//!   front.
//! - On refusal of a composed `Sim` check, invokes `pcb_native_bisect_sim_steps` to binary-search
//!   the uncomposed pass sequence in `O(log N)` (~4) native checks and identify the exact offending
//!   pass index and `RefusalLocus` for `compiler::passes::policy`.
//! - Verifies `pcb/lock.toml`'s `interface_domain_sha256` on initialization and tracks
//!   cumulative native pre-check steps against the `<= 10%` of kernel CPU budget.
//! - Strictly **untrusted advice**: a native accept followed by a supervised external kernel refusal
//!   surfaces as a refused certificate and never bypasses `door::certify_*`.

use crate::compose::CheckerGroupId;
use derive::copy::derive;
use door::types::{Digest, FunId};
use lang::bool::bool;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::ptr::{null, null_mut};
use lang::result::Result;
use lang::str::str;
use lang::world::World;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::hash::Hash;

// ---- ABI Version, Status, Checker Kind, and Refusal Locus Constants (`pcb/native/pcb_native.h`) -----

/// Expected `pcb_native.h` ABI major version (`2`).
pub const PCB_NATIVE_ABI_VERSION_MAJOR: u32 = 2u32;

/// Expected `pcb_native.h` ABI minor version (`0`).
pub const PCB_NATIVE_ABI_VERSION_MINOR: u32 = 0u32;

/// Packed ABI version `(MAJOR << 16) | MINOR`.
pub const PCB_NATIVE_ABI_VERSION_PACKED: u32 =
    (PCB_NATIVE_ABI_VERSION_MAJOR << 16u32) | PCB_NATIVE_ABI_VERSION_MINOR;

/// Domain-separation tag matching `pcb/lock.toml` and `pcb_native.h`.
pub const PCB_NATIVE_DOMAIN_TAG: &'static str = "tactile.pcb.interface.v1";

/// Native pre-check CPU budget numerator (`1` of `10` = `10%` of kernel CPU).
pub const NATIVE_PRECHECK_CPU_BUDGET_NUM: u64 = 1u64;

/// Native pre-check CPU budget denominator (`10` => `native_steps * 10 <= kernel_steps`).
pub const NATIVE_PRECHECK_CPU_BUDGET_DEN: u64 = 10u64;

/// `PCB_STATUS_OK` (`0`).
pub const PCB_STATUS_OK: u32 = 0u32;
/// `PCB_STATUS_REFUSED` (`1`): checker returned `false` (valid refusal).
pub const PCB_STATUS_REFUSED: u32 = 1u32;
/// `PCB_STATUS_OUT_OF_FUEL` (`2`): evaluator ran out of fuel.
pub const PCB_STATUS_OUT_OF_FUEL: u32 = 2u32;
/// `PCB_STATUS_DECODE_ERR` (`3`): malformed canonical serialized input buffer.
pub const PCB_STATUS_DECODE_ERR: u32 = 3u32;
/// `PCB_STATUS_BUF_TOO_SMALL` (`4`): output buffer capacity exceeded.
pub const PCB_STATUS_BUF_TOO_SMALL: u32 = 4u32;
/// `PCB_STATUS_DOMAIN_MISMATCH` (`5`): `pcb/lock.toml` `interface_domain_sha256` mismatch.
pub const PCB_STATUS_DOMAIN_MISMATCH: u32 = 5u32;
/// `PCB_STATUS_INTERNAL_ERR` (`6`): unexpected Lean runtime failure.
pub const PCB_STATUS_INTERNAL_ERR: u32 = 6u32;

/// `PCB_CHECK_WF` (`0`).
pub const PCB_CHECK_WF: u32 = 0u32;
/// `PCB_CHECK_RULE` (`1`).
pub const PCB_CHECK_RULE: u32 = 1u32;
/// `PCB_CHECK_INST` (`2`).
pub const PCB_CHECK_INST: u32 = 2u32;
/// `PCB_CHECK_SIM_CORE_MIR` (`3`).
pub const PCB_CHECK_SIM_CORE_MIR: u32 = 3u32;
/// `PCB_CHECK_SIM_MIR_A64` (`4`).
pub const PCB_CHECK_SIM_MIR_A64: u32 = 4u32;
/// `PCB_CHECK_SIM_MIR_X64` (`5`).
pub const PCB_CHECK_SIM_MIR_X64: u32 = 5u32;
/// `PCB_CHECK_LAYOUT_A64` (`6`).
pub const PCB_CHECK_LAYOUT_A64: u32 = 6u32;
/// `PCB_CHECK_LAYOUT_X64` (`7`).
pub const PCB_CHECK_LAYOUT_X64: u32 = 7u32;
/// `PCB_CHECK_LINK` (`8`).
pub const PCB_CHECK_LINK: u32 = 8u32;
/// `PCB_CHECK_DATA` (`9`).
pub const PCB_CHECK_DATA: u32 = 9u32;

/// `PCB_LOCUS_NONE` (`0`).
pub const PCB_LOCUS_NONE: u32 = 0u32;
/// `PCB_LOCUS_WF` (`1`).
pub const PCB_LOCUS_WF: u32 = 1u32;
/// `PCB_LOCUS_HEAD_MAP` (`2`).
pub const PCB_LOCUS_HEAD_MAP: u32 = 2u32;
/// `PCB_LOCUS_WALK_ENTRY` (`3`).
pub const PCB_LOCUS_WALK_ENTRY: u32 = 3u32;
/// `PCB_LOCUS_FACT_CITE` (`4`).
pub const PCB_LOCUS_FACT_CITE: u32 = 4u32;
/// `PCB_LOCUS_CALL_IFACE` (`5`).
pub const PCB_LOCUS_CALL_IFACE: u32 = 5u32;
/// `PCB_LOCUS_REGION_KILL` (`6`).
pub const PCB_LOCUS_REGION_KILL: u32 = 6u32;
/// `PCB_LOCUS_LIVENESS` (`7`).
pub const PCB_LOCUS_LIVENESS: u32 = 7u32;
/// `PCB_LOCUS_INST_ZIP` (`8`).
pub const PCB_LOCUS_INST_ZIP: u32 = 8u32;
/// `PCB_LOCUS_LAYOUT_WORD` (`9`).
pub const PCB_LOCUS_LAYOUT_WORD: u32 = 9u32;
/// `PCB_LOCUS_LINK_RELOC` (`10`).
pub const PCB_LOCUS_LINK_RELOC: u32 = 10u32;
/// `PCB_LOCUS_DATA_CONST` (`11`).
pub const PCB_LOCUS_DATA_CONST: u32 = 11u32;

// ---- `#[repr(C)]` FFI Structs & Raw `#[ffi("..")]` Bindings (`pcb/native/pcb_native.h`) -------------

/// Opaque Lean 4.35 runtime context handle (`struct pcb_native_ctx_t`).
#[repr(C)]
pub struct PcbNativeCtxOpaque {
    _opaque: u8,
}

/// 32-byte digest passed across the `pcb_native.h` C ABI (`struct pcb_digest_t`).
#[repr(C)]
pub struct PcbDigestC {
    /// Raw 32-byte digest.
    pub bytes: [u8; 32],
}

impl Copy for PcbDigestC {
    open(pub) fn copy(&self) -> (r: PcbDigestC)
        ensures r == *self
    {
        PcbDigestC { bytes: self.bytes.copy() }
    }
}

impl PcbDigestC {
    /// Converts `door::types::Digest` into C-ABI `PcbDigestC`.
    pub open(pub) fn from_digest(d: Digest) -> (c: PcbDigestC)
        ensures c.bytes == d.bytes
    {
        PcbDigestC { bytes: d.bytes }
    }

    /// Converts C-ABI `PcbDigestC` into `door::types::Digest`.
    pub open(pub) fn into_digest(self) -> (d: Digest)
        ensures d.bytes == self.bytes
    {
        Digest::from_bytes(self.bytes)
    }
}

/// Borrowed immutable byte slice across the `pcb_native.h` C ABI (`struct pcb_slice_t`).
#[repr(C)]
pub struct PcbSliceC {
    /// Pointer to serialized canonical IR/witness payload bytes.
    pub data: *const u8,
    /// Byte length of `data`.
    pub len: usize,
}

impl Copy for PcbSliceC {
    open(pub) fn copy(&self) -> (r: PcbSliceC)
        ensures r == *self
    {
        PcbSliceC {
            data: self.data,
            len: self.len,
        }
    }
}

/// Detailed pre-check verdict returned by every `pcb_native_check_*` entrypoint
/// (`struct pcb_check_verdict_t`).
#[repr(C)]
pub struct PcbCheckVerdictC {
    /// `true` iff the compiled-from-Lean boolean checker evaluated to `true`.
    pub accepted: bool,
    /// Fine-grained refusal pinpoint (`PCB_LOCUS_NONE` when `accepted == true`).
    pub locus: u32,
    /// Offending `FunId.raw` (`0` for program-level `link_check`/`data_check`).
    pub fun_id: u64,
    /// Offending block index (`u32::MAX` if N/A).
    pub block_id: u32,
    /// Offending instruction, walk entry, relocation, or constant index.
    pub inst_idx: u32,
    /// Number of `WalkEntry` records consumed before refusal.
    pub walk_consumed: u32,
    /// Number of `FactUse` records consumed before refusal.
    pub facts_consumed: u32,
    /// Deterministic step count spent during native evaluation.
    pub eval_steps: u64,
}

impl Copy for PcbCheckVerdictC {
    open(pub) fn copy(&self) -> (r: PcbCheckVerdictC)
        ensures r == *self
    {
        PcbCheckVerdictC {
            accepted: self.accepted,
            locus: self.locus,
            fun_id: self.fun_id,
            block_id: self.block_id,
            inst_idx: self.inst_idx,
            walk_consumed: self.walk_consumed,
            facts_consumed: self.facts_consumed,
            eval_steps: self.eval_steps,
        }
    }
}

/// Initializes a `pcb/native` worker context and validates `expected_interface_digest` against
/// `pcb/lock.toml`'s `interface_domain_sha256`.
#[ffi("pcb_native_init")]
pub fn pcb_native_init(
    expected_interface_digest: &PcbDigestC,
    out_ctx: &mut *mut PcbNativeCtxOpaque,
) -> (st: u32) with World;

/// Releases a worker context allocated by `pcb_native_init`.
#[ffi("pcb_native_free")]
pub fn pcb_native_free(ctx: *mut PcbNativeCtxOpaque) with World;

/// Writes the compiled-in `pcb/lock.toml` `interface_domain_sha256` into `out_digest`.
#[ffi("pcb_native_interface_digest")]
pub fn pcb_native_interface_digest(out_digest: &mut PcbDigestC) with World;

/// Returns packed `pcb_native.h` ABI version `(MAJOR << 16) | MINOR`.
#[ffi("pcb_native_abi_version")]
pub fn pcb_native_abi_version() -> (ver: u32) with World;

/// Evaluates `Pcb.wf(prog, fun_id)` natively.
#[ffi("pcb_native_check_wf")]
pub fn pcb_native_check_wf(
    ctx: *mut PcbNativeCtxOpaque,
    encoded_core_prog: &[u8],
    fun_id: u64,
    out_verdict: &mut PcbCheckVerdictC,
) -> (st: u32) with World;

/// Evaluates `Pcb.inst_check` natively (monomorphization + affine inlining + fused `wf`).
#[ffi("pcb_native_check_inst")]
pub fn pcb_native_check_inst(
    ctx: *mut PcbNativeCtxOpaque,
    encoded_generic_prog: &[u8],
    encoded_mono_fun: &[u8],
    encoded_inst_witness: &[u8],
    encoded_callees_ifaces: &[u8],
    out_verdict: &mut PcbCheckVerdictC,
) -> (st: u32) with World;

/// Evaluates `Pcb.Sim<K>::check_fun` natively over a composed or single `SimWitness`.
#[ffi("pcb_native_check_sim_fun")]
pub fn pcb_native_check_sim_fun(
    ctx: *mut PcbNativeCtxOpaque,
    sim_kind: u32,
    encoded_src_fun: &[u8],
    encoded_tgt_fun: &[u8],
    encoded_sim_witness: &[u8],
    encoded_callees_ifaces: &[u8],
    out_verdict: &mut PcbCheckVerdictC,
) -> (st: u32) with World;

/// Binary-searches `num_steps` uncomposed `(fa_i, fb_i, witness_i)` pass triples after a composed
/// native check refusal, isolating `*out_bad_step_idx`.
#[ffi("pcb_native_bisect_sim_steps")]
pub fn pcb_native_bisect_sim_steps(
    ctx: *mut PcbNativeCtxOpaque,
    sim_kind: u32,
    num_steps: usize,
    step_funs: *const PcbSliceC,
    step_witnesses: *const PcbSliceC,
    encoded_callees_ifaces: &[u8],
    out_bad_step_idx: &mut usize,
    out_verdict: &mut PcbCheckVerdictC,
) -> (st: u32) with World;

/// Evaluates `Pcb.layout_check` natively (`PCB_CHECK_LAYOUT_A64` or `PCB_CHECK_LAYOUT_X64`).
#[ffi("pcb_native_check_layout")]
pub fn pcb_native_check_layout(
    ctx: *mut PcbNativeCtxOpaque,
    layout_kind: u32,
    encoded_phys_fun: &[u8],
    encoded_image: &[u8],
    encoded_layout_witness: &[u8],
    encoded_callees_ifaces: &[u8],
    out_verdict: &mut PcbCheckVerdictC,
) -> (st: u32) with World;

/// Evaluates `Pcb.link_check` natively over the serialized linked image, relocations, and placements.
#[ffi("pcb_native_check_link")]
pub fn pcb_native_check_link(
    ctx: *mut PcbNativeCtxOpaque,
    encoded_image: &[u8],
    encoded_fixup_map: &[u8],
    encoded_relocs: &[u8],
    encoded_obj_slices: &[u8],
    encoded_placements: &[u8],
    out_verdict: &mut PcbCheckVerdictC,
) -> (st: u32) with World;

/// Evaluates `Pcb.data_check` natively over the serialized linked image, `LayoutTable`, and constants.
#[ffi("pcb_native_check_data")]
pub fn pcb_native_check_data(
    ctx: *mut PcbNativeCtxOpaque,
    encoded_image: &[u8],
    encoded_fixup_map: &[u8],
    encoded_layout_table: &[u8],
    num_tys: u32,
    encoded_ro_addrs: &[u8],
    encoded_fn_addrs: &[u8],
    encoded_consts: &[u8],
    out_verdict: &mut PcbCheckVerdictC,
) -> (st: u32) with World;

// ---- Safe Typed Wrapper Types & Budget Accounting ---------------------------------------------------

/// Typed classification of `pcb_status_t` codes returned by `pcb/native`.
#[derive(Copy, Clone, Eq, Ord, Hash)]
pub enum PrecheckStatus {
    /// `PCB_STATUS_OK` (`0`).
    Ok,
    /// `PCB_STATUS_REFUSED` (`1`): checker returned `false`.
    Refused,
    /// `PCB_STATUS_OUT_OF_FUEL` (`2`).
    OutOfFuel,
    /// `PCB_STATUS_DECODE_ERR` (`3`).
    DecodeErr,
    /// `PCB_STATUS_BUF_TOO_SMALL` (`4`).
    BufTooSmall,
    /// `PCB_STATUS_DOMAIN_MISMATCH` (`5`): `pcb/lock.toml` digest mismatch.
    DomainMismatch,
    /// `PCB_STATUS_INTERNAL_ERR` (`6`) or unknown code.
    InternalErr,
}

/// Decodes a raw `u32` `pcb_status_t` into `PrecheckStatus` (unknown codes fail closed as `InternalErr`).
pub open(pub) fn decode_precheck_status(raw: u32) -> (st: PrecheckStatus)
    ensures (st == PrecheckStatus::Ok) <==> (raw == PCB_STATUS_OK)
{
    if raw == PCB_STATUS_OK {
        PrecheckStatus::Ok
    } else if raw == PCB_STATUS_REFUSED {
        PrecheckStatus::Refused
    } else if raw == PCB_STATUS_OUT_OF_FUEL {
        PrecheckStatus::OutOfFuel
    } else if raw == PCB_STATUS_DECODE_ERR {
        PrecheckStatus::DecodeErr
    } else if raw == PCB_STATUS_BUF_TOO_SMALL {
        PrecheckStatus::BufTooSmall
    } else if raw == PCB_STATUS_DOMAIN_MISMATCH {
        PrecheckStatus::DomainMismatch
    } else {
        PrecheckStatus::InternalErr
    }
}

/// Maps a `CheckerGroupId` to its `pcb_checker_kind_t` tag, or `Option::None` for custom checkers
/// not compiled into `pcb/native`.
pub open(pub) fn checker_group_to_native_kind(g: CheckerGroupId) -> (k: Option<u32>)
    ensures match g {
        CheckerGroupId::Inst => k == Option::Some(PCB_CHECK_INST),
        CheckerGroupId::SimCoreMir => k == Option::Some(PCB_CHECK_SIM_CORE_MIR),
        CheckerGroupId::SimMirMir => k == Option::Some(PCB_CHECK_SIM_CORE_MIR),
        CheckerGroupId::SimMirA64 => k == Option::Some(PCB_CHECK_SIM_MIR_A64),
        CheckerGroupId::SimMirX64 => k == Option::Some(PCB_CHECK_SIM_MIR_X64),
        CheckerGroupId::LayoutA64 => k == Option::Some(PCB_CHECK_LAYOUT_A64),
        CheckerGroupId::LayoutX64 => k == Option::Some(PCB_CHECK_LAYOUT_X64),
        CheckerGroupId::Custom(_) => k.is_none(),
    }
{
    match g {
        CheckerGroupId::Inst => Option::Some(PCB_CHECK_INST),
        CheckerGroupId::SimCoreMir => Option::Some(PCB_CHECK_SIM_CORE_MIR),
        CheckerGroupId::SimMirMir => Option::Some(PCB_CHECK_SIM_CORE_MIR),
        CheckerGroupId::SimMirA64 => Option::Some(PCB_CHECK_SIM_MIR_A64),
        CheckerGroupId::SimMirX64 => Option::Some(PCB_CHECK_SIM_MIR_X64),
        CheckerGroupId::LayoutA64 => Option::Some(PCB_CHECK_LAYOUT_A64),
        CheckerGroupId::LayoutX64 => Option::Some(PCB_CHECK_LAYOUT_X64),
        CheckerGroupId::Custom(_) => Option::None,
    }
}

/// Safe Tactile summary of one `pcb_check_verdict_t` pre-check invocation.
#[derive(Copy, Clone, Eq, Ord, Hash)]
pub struct PrecheckVerdict {
    /// Whether the native checker returned `true`.
    pub accepted: bool,
    /// Raw `pcb_checker_kind_t` checked.
    pub checker_kind: u32,
    /// Fine-grained `pcb_refusal_locus_t` pinpoint (`PCB_LOCUS_NONE` when accepted).
    pub locus: u32,
    /// Offending `FunId` (0 for program-level checks).
    pub fun_id: FunId,
    /// Offending block index (`u32::MAX` if N/A).
    pub block_id: u32,
    /// Offending instruction, walk, relocation, or constant index.
    pub inst_idx: u32,
    /// Walk entries consumed before refusal.
    pub walk_consumed: u32,
    /// Fact entries consumed before refusal.
    pub facts_consumed: u32,
    /// Deterministic native evaluation steps charged against the 10% CPU budget.
    pub eval_steps: u64,
}

/// Outcome of binary-searching an uncomposed pass sequence after a composed native refusal.
#[derive(Copy, Clone, Eq, Ord, Hash)]
pub struct BisectOutcome {
    /// 0-based index of the first refusing pass in the uncomposed sequence.
    pub bad_step_idx: usize,
    /// Exact refusal verdict of that isolated pass.
    pub verdict: PrecheckVerdict,
    /// Number of native probe checks executed during bisection (`<= ceil(log2(num_steps)) + 1`).
    pub probes_run: usize,
}

/// Error returned when initializing or invoking `NativePrechecker` fails at the FFI/ABI boundary.
#[derive(Copy, Clone, Eq, Ord, Hash)]
pub enum PrecheckErr {
    /// `pcb_native_abi_version()` disagreed with `PCB_NATIVE_ABI_VERSION_PACKED`.
    AbiVersionMismatch {
        /// Expected packed ABI version.
        expected: u32,
        /// Actual packed ABI version reported by `pcb/native`.
        found: u32,
    },
    /// Compiled-in `pcb/lock.toml` `interface_domain_sha256` disagreed with expected lock digest.
    InterfaceDigestMismatch {
        /// Expected digest from `pcb/lock.toml`.
        expected: Digest,
        /// Actual digest compiled into `pcb/native`.
        found: Digest,
    },
    /// Checker group is not compiled into `pcb/native` (e.g. a userland custom checker).
    UnsupportedChecker,
    /// Underlying `pcb_status_t` FFI error (`DecodeErr`, `OutOfFuel`, `InternalErr`, ..).
    NativeStatus(PrecheckStatus),
    /// Empty pass sequence passed to `bisect_sim_refusal`.
    EmptyBisectRange,
}

/// Tracks cumulative native pre-check steps against kernel verification steps to audit the
/// `<= 10%` native pre-check CPU budget.
#[derive(Copy, Clone, Eq, Ord, Hash)]
pub struct PrecheckBudgetTracker {
    /// Cumulative deterministic native pre-check evaluation steps.
    pub native_steps: u64,
    /// Cumulative deterministic kernel verification steps for the same functions.
    pub kernel_steps: u64,
    /// Number of composed native pre-checks run.
    pub composed_checks_run: usize,
    /// Number of binary-search bisections triggered by composed refusals.
    pub bisections_run: usize,
}

/// Ghost specification of the `<= 10%` native pre-check CPU budget.
pub open(pub) ghost fn native_cpu_within_10pct_spec(native_steps: Nat, kernel_steps: Nat) -> Prop {
    native_steps * 10 <= kernel_steps
}

/// Checks overflow-safely whether `native_steps` is at most 10% of `kernel_steps`.
pub open(pub) fn check_cpu_budget_within_10pct(native_steps: u64, kernel_steps: u64) -> (ok: bool)
    ensures ok <==> native_cpu_within_10pct_spec(native_steps as Nat, kernel_steps as Nat)
{
    native_steps <= (kernel_steps / NATIVE_PRECHECK_CPU_BUDGET_DEN)
}

impl PrecheckBudgetTracker {
    /// Creates a zeroed `PrecheckBudgetTracker`.
    pub open(pub) fn new() -> (t: PrecheckBudgetTracker)
        ensures t.native_steps == 0u64
            && t.kernel_steps == 0u64
            && t.composed_checks_run == 0usize
            && t.bisections_run == 0usize
    {
        PrecheckBudgetTracker {
            native_steps: 0u64,
            kernel_steps: 0u64,
            composed_checks_run: 0usize,
            bisections_run: 0usize,
        }
    }

    /// Whether cumulative native pre-check CPU stays within the `<= 10%` budget.
    pub open(pub) fn within_budget(&self) -> (ok: bool)
        ensures ok <==> native_cpu_within_10pct_spec(self.native_steps as Nat, self.kernel_steps as Nat)
    {
        check_cpu_budget_within_10pct(self.native_steps, self.kernel_steps)
    }
}

/// Owning handle to an initialized `pcb/native` worker context verified against `pcb/lock.toml`.
pub struct NativePrechecker {
    ctx: *mut PcbNativeCtxOpaque,
    interface_digest: Digest,
    tracker: PrecheckBudgetTracker,
}

impl Drop for NativePrechecker {
    effect E = World;

    fn drop(self) with World {
        let NativePrechecker {
            ctx,
            interface_digest: _,
            tracker: _,
        } = self;
        pcb_native_free(ctx);
    }
}

// ---- Private FFI Marshaling Helpers -----------------------------------------------------------------

/// Marshals an owned byte buffer into a C-ABI `PcbSliceC`.
fn vec_to_pcb_slice(bs: &Vec<u8>) -> PcbSliceC {
    if bs.len() == 0usize {
        PcbSliceC {
            data: null::<u8>(),
            len: 0usize,
        }
    } else {
        PcbSliceC {
            data: bs.as_ptr(),
            len: bs.len(),
        }
    }
}

/// Constructs a zeroed `PcbCheckVerdictC` ready to pass as an out-parameter across C FFI.
fn zero_verdict_c() -> PcbCheckVerdictC {
    PcbCheckVerdictC {
        accepted: false,
        locus: PCB_LOCUS_NONE,
        fun_id: 0u64,
        block_id: u32::MAX,
        inst_idx: 0u32,
        walk_consumed: 0u32,
        facts_consumed: 0u32,
        eval_steps: 0u64,
    }
}

/// Computes `ceil(log2(n)) + 1` as an upper bound on binary-search probe steps for `n >= 1`.
fn bisect_probe_count(n: usize) -> usize {
    if n <= 1usize {
        return 1usize;
    }
    let mut probes: usize = 1usize;
    let mut rem: usize = n - 1usize;
    while rem > 0usize
        decreases rem
    {
        probes = probes.saturating_add(1usize);
        rem >>= 1u32;
    }
    probes
}

/// Normalizes a raw C `pcb_status_t` + `PcbCheckVerdictC` into `Result<PrecheckVerdict, PrecheckErr>`
/// and charges deterministic `eval_steps` to `tracker`.
fn decode_native_verdict(
    status_raw: u32,
    checker_kind: u32,
    raw: PcbCheckVerdictC,
    tracker: &mut PrecheckBudgetTracker,
) -> (r: Result<PrecheckVerdict, PrecheckErr>)
    ensures match r {
        Result::Ok(v) => v.checker_kind == checker_kind
            && (v.accepted ==> v.locus == PCB_LOCUS_NONE),
        Result::Err(_) => true,
    }
{
    tracker.native_steps = tracker.native_steps.saturating_add(raw.eval_steps);
    tracker.composed_checks_run = tracker.composed_checks_run.saturating_add(1usize);

    match decode_precheck_status(status_raw) {
        PrecheckStatus::Ok => {
            let locus = if raw.accepted { PCB_LOCUS_NONE } else { raw.locus };
            Result::Ok(PrecheckVerdict {
                accepted: raw.accepted,
                checker_kind,
                locus,
                fun_id: FunId::from_raw(raw.fun_id),
                block_id: raw.block_id,
                inst_idx: raw.inst_idx,
                walk_consumed: raw.walk_consumed,
                facts_consumed: raw.facts_consumed,
                eval_steps: raw.eval_steps,
            })
        }
        PrecheckStatus::Refused => Result::Ok(PrecheckVerdict {
            accepted: false,
            checker_kind,
            locus: raw.locus,
            fun_id: FunId::from_raw(raw.fun_id),
            block_id: raw.block_id,
            inst_idx: raw.inst_idx,
            walk_consumed: raw.walk_consumed,
            facts_consumed: raw.facts_consumed,
            eval_steps: raw.eval_steps,
        }),
        other => Result::Err(PrecheckErr::NativeStatus(other)),
    }
}

impl NativePrechecker {
    /// Initializes a `NativePrechecker`, verifying both `PCB_NATIVE_ABI_VERSION_PACKED` and
    /// `expected_interface_digest` (`pcb/lock.toml`).
    pub fn init(expected_interface_digest: Digest) -> (r: Result<NativePrechecker, PrecheckErr>)
        with World
        ensures match r {
            Result::Ok(p) => p.interface_digest() == expected_interface_digest,
            Result::Err(_) => true,
        }
    {
        let found_abi = pcb_native_abi_version();
        if found_abi != PCB_NATIVE_ABI_VERSION_PACKED {
            return Result::Err(PrecheckErr::AbiVersionMismatch {
                expected: PCB_NATIVE_ABI_VERSION_PACKED,
                found: found_abi,
            });
        }

        let mut compiled_c = PcbDigestC::from_digest(Digest::ZERO);
        pcb_native_interface_digest(&mut compiled_c);
        let compiled_digest = compiled_c.into_digest();
        if !compiled_digest.eq(&expected_interface_digest) {
            return Result::Err(PrecheckErr::InterfaceDigestMismatch {
                expected: expected_interface_digest,
                found: compiled_digest,
            });
        }

        let expected_c = PcbDigestC::from_digest(expected_interface_digest.copy());
        let mut ctx: *mut PcbNativeCtxOpaque = null_mut::<PcbNativeCtxOpaque>();
        let st = pcb_native_init(&expected_c, &mut ctx);
        match decode_precheck_status(st) {
            PrecheckStatus::Ok => {
                if ctx.is_null() {
                    return Result::Err(PrecheckErr::NativeStatus(PrecheckStatus::InternalErr));
                }
                Result::Ok(NativePrechecker {
                    ctx,
                    interface_digest: expected_interface_digest,
                    tracker: PrecheckBudgetTracker::new(),
                })
            }
            PrecheckStatus::DomainMismatch => Result::Err(PrecheckErr::InterfaceDigestMismatch {
                expected: expected_interface_digest,
                found: compiled_digest,
            }),
            other => Result::Err(PrecheckErr::NativeStatus(other)),
        }
    }

    /// Returns the verified `pcb/lock.toml` `interface_domain_sha256` bound to `self`.
    pub open(pub) fn interface_digest(&self) -> (d: Digest)
        ensures d == self.interface_digest
    {
        self.interface_digest.copy()
    }

    /// Borrows the cumulative native-vs-kernel step budget tracker.
    pub open(pub) fn budget_tracker(&self) -> (t: &PrecheckBudgetTracker)
        ensures *t == self.tracker
    {
        &self.tracker
    }

    /// Records kernel verification steps spent on the same functions for `<= 10%` budget auditing.
    pub fn record_kernel_steps(&mut self, steps: u64)
        ensures self.tracker.kernel_steps >= old(self).tracker.kernel_steps
    {
        self.tracker.kernel_steps = self.tracker.kernel_steps.saturating_add(steps);
    }

    /// Runs native `Pcb.inst_check` once for a monomorphized/inlined function.
    pub fn precheck_inst(
        &mut self,
        encoded_generic_prog: &[u8],
        encoded_mono_fun: &[u8],
        encoded_inst_witness: &[u8],
        encoded_callees_ifaces: &[u8],
    ) -> (r: Result<PrecheckVerdict, PrecheckErr>) with World
        ensures match r {
            Result::Ok(v) => v.checker_kind == PCB_CHECK_INST,
            Result::Err(_) => true,
        }
    {
        let mut raw = zero_verdict_c();
        let st = pcb_native_check_inst(
            self.ctx,
            encoded_generic_prog,
            encoded_mono_fun,
            encoded_inst_witness,
            encoded_callees_ifaces,
            &mut raw,
        );
        decode_native_verdict(st, PCB_CHECK_INST, raw, &mut self.tracker)
    }

    /// Runs native `Pcb.Sim<K>::check_fun` **once** over a composed `SimWitness`.
    pub fn precheck_sim_composed(
        &mut self,
        checker: CheckerGroupId,
        encoded_src_fun: &[u8],
        encoded_tgt_fun: &[u8],
        encoded_sim_witness: &[u8],
        encoded_callees_ifaces: &[u8],
    ) -> (r: Result<PrecheckVerdict, PrecheckErr>) with World
        requires checker.is_sim_composable()
        ensures match r {
            Result::Ok(v) => v.accepted ==> v.locus == PCB_LOCUS_NONE,
            Result::Err(_) => true,
        }
    {
        let Option::Some(sim_kind) = checker_group_to_native_kind(checker) else {
            return Result::Err(PrecheckErr::UnsupportedChecker);
        };
        let mut raw = zero_verdict_c();
        let st = pcb_native_check_sim_fun(
            self.ctx,
            sim_kind,
            encoded_src_fun,
            encoded_tgt_fun,
            encoded_sim_witness,
            encoded_callees_ifaces,
            &mut raw,
        );
        decode_native_verdict(st, sim_kind, raw, &mut self.tracker)
    }

    /// Invoked **only after** `precheck_sim_composed` returns `accepted == false`: binary-searches
    /// `step_funs` (`num_steps + 1` serialized functions) and `step_witnesses` (`num_steps` uncomposed
    /// witnesses) via `pcb_native_bisect_sim_steps` in `O(log N)` checks to isolate the first
    /// refusing pass.
    pub fn bisect_sim_refusal(
        &mut self,
        checker: CheckerGroupId,
        step_funs: &[Vec<u8>],
        step_witnesses: &[Vec<u8>],
        encoded_callees_ifaces: &[u8],
    ) -> (r: Result<BisectOutcome, PrecheckErr>) with World + Alloc
        requires checker.is_sim_composable()
        requires step_witnesses.len() > 0usize
        requires step_funs.len() == step_witnesses.len() + 1usize
        ensures match r {
            Result::Ok(out) => out.bad_step_idx < step_witnesses.len() && !out.verdict.accepted,
            Result::Err(_) => true,
        }
    {
        let Option::Some(sim_kind) = checker_group_to_native_kind(checker) else {
            return Result::Err(PrecheckErr::UnsupportedChecker);
        };
        if step_witnesses.len() == 0usize {
            return Result::Err(PrecheckErr::EmptyBisectRange);
        }

        let mut fun_slices: Vec<PcbSliceC> = Vec::with_capacity(step_funs.len());
        for i in 0usize..step_funs.len()
            invariant fun_slices.len() == i
        {
            fun_slices.push(vec_to_pcb_slice(&step_funs[i]));
        }

        let mut witness_slices: Vec<PcbSliceC> = Vec::with_capacity(step_witnesses.len());
        for i in 0usize..step_witnesses.len()
            invariant witness_slices.len() == i
        {
            witness_slices.push(vec_to_pcb_slice(&step_witnesses[i]));
        }

        let mut bad_idx: usize = 0usize;
        let mut raw = zero_verdict_c();
        let st = pcb_native_bisect_sim_steps(
            self.ctx,
            sim_kind,
            step_witnesses.len(),
            fun_slices.as_ptr(),
            witness_slices.as_ptr(),
            encoded_callees_ifaces,
            &mut bad_idx,
            &mut raw,
        );

        self.tracker.native_steps = self.tracker.native_steps.saturating_add(raw.eval_steps);
        self.tracker.bisections_run = self.tracker.bisections_run.saturating_add(1usize);

        match decode_precheck_status(st) {
            PrecheckStatus::Ok | PrecheckStatus::Refused => {
                if bad_idx >= step_witnesses.len() || raw.accepted {
                    return Result::Err(PrecheckErr::NativeStatus(PrecheckStatus::InternalErr));
                }
                let verdict = PrecheckVerdict {
                    accepted: false,
                    checker_kind: sim_kind,
                    locus: raw.locus,
                    fun_id: FunId::from_raw(raw.fun_id),
                    block_id: raw.block_id,
                    inst_idx: raw.inst_idx,
                    walk_consumed: raw.walk_consumed,
                    facts_consumed: raw.facts_consumed,
                    eval_steps: raw.eval_steps,
                };
                Result::Ok(BisectOutcome {
                    bad_step_idx: bad_idx,
                    verdict,
                    probes_run: bisect_probe_count(step_witnesses.len()),
                })
            }
            other => Result::Err(PrecheckErr::NativeStatus(other)),
        }
    }

    /// Runs native `Pcb.layout_check` once for one emitted physical function.
    pub fn precheck_layout(
        &mut self,
        checker: CheckerGroupId,
        encoded_phys_fun: &[u8],
        encoded_image: &[u8],
        encoded_layout_witness: &[u8],
        encoded_callees_ifaces: &[u8],
    ) -> (r: Result<PrecheckVerdict, PrecheckErr>) with World
        requires checker == CheckerGroupId::LayoutA64 || checker == CheckerGroupId::LayoutX64
        ensures match r {
            Result::Ok(v) => v.checker_kind == PCB_CHECK_LAYOUT_A64
                || v.checker_kind == PCB_CHECK_LAYOUT_X64,
            Result::Err(_) => true,
        }
    {
        let layout_kind = match checker {
            CheckerGroupId::LayoutA64 => PCB_CHECK_LAYOUT_A64,
            CheckerGroupId::LayoutX64 => PCB_CHECK_LAYOUT_X64,
            _ => return Result::Err(PrecheckErr::UnsupportedChecker),
        };
        let mut raw = zero_verdict_c();
        let st = pcb_native_check_layout(
            self.ctx,
            layout_kind,
            encoded_phys_fun,
            encoded_image,
            encoded_layout_witness,
            encoded_callees_ifaces,
            &mut raw,
        );
        decode_native_verdict(st, layout_kind, raw, &mut self.tracker)
    }

    /// Runs native `Pcb.link_check` once for the linked executable image (`1` of the `2` per-program
    /// checks).
    pub fn precheck_link(
        &mut self,
        encoded_image: &[u8],
        encoded_fixup_map: &[u8],
        encoded_relocs: &[u8],
        encoded_obj_slices: &[u8],
        encoded_placements: &[u8],
    ) -> (r: Result<PrecheckVerdict, PrecheckErr>) with World
        ensures match r {
            Result::Ok(v) => v.checker_kind == PCB_CHECK_LINK,
            Result::Err(_) => true,
        }
    {
        let mut raw = zero_verdict_c();
        let st = pcb_native_check_link(
            self.ctx,
            encoded_image,
            encoded_fixup_map,
            encoded_relocs,
            encoded_obj_slices,
            encoded_placements,
            &mut raw,
        );
        decode_native_verdict(st, PCB_CHECK_LINK, raw, &mut self.tracker)
    }

    /// Runs native `Pcb.data_check` once for the linked executable's `LayoutTable` and constants
    /// (`2` of the `2` per-program checks).
    pub fn precheck_data(
        &mut self,
        encoded_image: &[u8],
        encoded_fixup_map: &[u8],
        encoded_layout_table: &[u8],
        num_tys: u32,
        encoded_ro_addrs: &[u8],
        encoded_fn_addrs: &[u8],
        encoded_consts: &[u8],
    ) -> (r: Result<PrecheckVerdict, PrecheckErr>) with World
        ensures match r {
            Result::Ok(v) => v.checker_kind == PCB_CHECK_DATA,
            Result::Err(_) => true,
        }
    {
        let mut raw = zero_verdict_c();
        let st = pcb_native_check_data(
            self.ctx,
            encoded_image,
            encoded_fixup_map,
            encoded_layout_table,
            num_tys,
            encoded_ro_addrs,
            encoded_fn_addrs,
            encoded_consts,
            &mut raw,
        );
        decode_native_verdict(st, PCB_CHECK_DATA, raw, &mut self.tracker)
    }
}

// ---- Laws -------------------------------------------------------------------------------------------

/// `decode_precheck_status` yields `PrecheckStatus::Ok` iff the raw C status is `PCB_STATUS_OK`.
pub law precheck_status_ok_iff_zero(raw: u32)
    ensures (decode_precheck_status(raw) == PrecheckStatus::Ok) <==> (raw == PCB_STATUS_OK)
    by crush([decode_precheck_status]);

/// Zero native pre-check steps always satisfies the `<= 10%` CPU budget against any kernel cost.
pub law zero_native_steps_within_budget(kernel_steps: u64)
    ensures check_cpu_budget_within_10pct(0u64, kernel_steps)
    by crush([check_cpu_budget_within_10pct, native_cpu_within_10pct_spec]);
