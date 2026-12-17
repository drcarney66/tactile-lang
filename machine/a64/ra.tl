//! AArch64 (A64) physical register allocator (`A64Ra`), head/call register-slot maps, post-fixpoint
//! `LiveSet` computation, and kernel-bound RA verification predicates (`machine/a64/ra.tl`).
//!
//! Combines:
//! 1. Ghost `#[kernel("Machine...")]` bindings to `machine/lean/Ra.lean` (: `RaStorage`,
//!    `placementValid`, `placementsDisjoint`, `checkRaHeadMap`, `checkRaCallMap`,
//!    `CalleePreservesAapcs64`, `EnvAgreeOnMask`, `CalleeSaveRecord`, `checkCalleeSaved`,
//!    `checkFunFrameBounds`, `checkStackProbeRequired`, `RaWitness`, `ra_check_fun`);
//! 2. Executable RA witness mirrors (`CalleeSaveRecordX`, `RaWitnessX`), move-coalescing &
//!    liveness analysis helpers, and `A64Ra` (`impl<Wo: Oracle, X: Exts> Pass<A64SelD<Wo, X>,
//!    A64PhysD<Wo, X>>` with `type C = Sim<SelPhys<Wo, X>>`).

use crate::a64::dialect::{
    A64FunSpecX, A64PhysD, A64PhysOp, A64PhysOpX, A64SelD, A64SelOpX, REG_FP, REG_LR, REG_SP,
    REG_X9, REG_X18,
};
use crate::a64::sym::SelPhys;
use crate::mir::dialect::{MirOpX, MirValX};
use derive::copy::derive;
use derive::quote::quote_of;
use door::api::Quote;
use ir::dialect::{
    Bin as ExecBin, BitSet, FunId as ExecFunId, Pt, Radix as ExecRadix, Tree as ExecTree,
    Val as ExecVal, W as ExecW, tree_entries_sorted,
};
use ir::fun::{
    Block as ExecBlock, Callee as ExecCallee, Edge as ExecEdge, FunArena, Inst as ExecInst,
    Opnd as ExecOpnd, Term as ExecTerm,
};
use ir::pass::{Pass, PassErr, PassRow};
use ir::prog::MachIfaces;
use ir::witness::{
    CallMap as ExecCallMap, HeadMap as ExecHeadMap, LiveSet as ExecLiveSet, Loc as ExecLoc,
    Placement as ExecPlacement, SimWitness as ExecSimWitness, SymOp as ExecSymOp,
    WalkEntry as ExecWalkEntry,
};
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::seq::Seq;
use pcb::blk::syntax::{Block, Fun, Inst};
use pcb::check::MachIface;
use pcb::corelang::ext::Exts;
use pcb::corelang::trace::Oracle;
use pcb::corelang::val::Val;
use pcb::dialect::FunId;
use pcb::radix::Radix;
use pcb::sim::check::Sim;
use pcb::sim::witness::{CallMap, HeadMap, Loc, Placement, SimWitness};
use pcb::tree::Tree;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::default::Default;

// ---- A64 Register, Frame & Guard Constants (`Ra.lean`) ----------------------------------------------

/// Minimum stack-guard size `G >= 4096` guaranteed by `Machine.A64_GUARD_MIN`.
#[kernel("Machine.A64_GUARD_MIN")]
pub ghost const A64_GUARD_MIN: Nat = 4096;

/// Frame-size threshold above which the compiler emits a 4 KB probe loop
/// (`Machine.A64_PROBE_EMIT_THRESHOLD`).
#[kernel("Machine.A64_PROBE_EMIT_THRESHOLD")]
pub ghost const A64_PROBE_EMIT_THRESHOLD: Nat = 1024;

/// Number of allocatable GPR indices `x0..x30` (`31` is `sp`/`xzr`, not allocatable;
/// `Machine.A64_NUM_ALLOC_GPRS`).
#[kernel("Machine.A64_NUM_ALLOC_GPRS")]
pub ghost const A64_NUM_ALLOC_GPRS: Nat = 31;

/// AAPCS64 stack pointer alignment requirement in bytes (`16`, `Machine.A64_STACK_ALIGN`).
#[kernel("Machine.A64_STACK_ALIGN")]
pub ghost const A64_STACK_ALIGN: Nat = 16;

/// Packed `Nat` bitset of AAPCS64 argument registers `x0..x7` (`Machine.a64ArgRegsMask`).
#[kernel("Machine.a64ArgRegsMask")]
pub ghost fn a64_arg_regs_mask() -> Nat;

/// Packed `Nat` bitset of AAPCS64 return registers `x0..x1` (`Machine.a64RetRegsMask`).
#[kernel("Machine.a64RetRegsMask")]
pub ghost fn a64_ret_regs_mask() -> Nat;

/// Executable minimum guard page size in bytes (`4096`).
pub const A64_GUARD_MIN_BYTES: u32 = 4096u32;

/// Executable probe-emission frame threshold in bytes (`1024`).
pub const A64_PROBE_THRESHOLD_BYTES: u32 = 1024u32;

/// Executable AAPCS64 stack alignment in bytes (`16`).
pub const A64_STACK_ALIGN_BYTES: u32 = 16u32;

// ---- Physical Storage Model & Placement Predicates (`Ra.lean`) --------------------------------------

/// Abstract physical storage for register-allocation proofs: 31 GPRs plus byte-addressed stack
/// memory anchored at `sp` (`Machine.RaStorage`).
#[kernel("Machine.RaStorage")]
pub ghost struct RaStorage {
    /// Physical GPR contents indexed by register number.
    pub regs: ghost fn(Nat) -> Option<Val>,
    /// Byte-addressed stack memory contents.
    pub stack: ghost fn(Nat) -> Option<Val>,
    /// Current architectural stack pointer `sp`.
    pub sp: Nat,
    /// Current function's local stack frame byte size.
    pub frame_bytes: Nat,
    /// Caller-owned outgoing argument area byte size above the frame.
    pub caller_arg_bytes: Nat,
}

/// Checks validity of `p: Placement` against `(frame_bytes, caller_arg_bytes)`
/// (`Machine.placementValid`, forbidding `x18` and out-of-frame offsets).
#[kernel("Machine.placementValid")]
pub ghost fn placement_valid(frame_bytes: Nat, caller_arg_bytes: Nat, p: Placement) -> bool;

/// Decidable pairwise disjointness of two physical storage placements (`Machine.placementsDisjoint`).
#[kernel("Machine.placementsDisjoint")]
pub ghost fn placements_disjoint(p1: Placement, p2: Placement) -> bool;

/// Reads a value from `st: RaStorage` at `p: Placement` (`Machine.readPlacement`).
#[kernel("Machine.readPlacement")]
pub ghost fn read_placement(st: RaStorage, p: Placement) -> Option<Val>;

/// Writes value `v` into `st: RaStorage` at `p: Placement` (`Machine.writePlacement`).
#[kernel("Machine.writePlacement")]
pub ghost fn write_placement(st: RaStorage, p: Placement, v: Val) -> RaStorage;

/// Whether `p` is a concrete physical location (`Reg`, `Frame`, or `Slice`; `Machine.isPhysicalPlacement`).
#[kernel("Machine.isPhysicalPlacement")]
pub ghost fn is_physical_placement(p: Placement) -> bool;

/// Checks that `p` is disjoint from every location in `rest` (`Machine.placementDisjointAll`).
#[kernel("Machine.placementDisjointAll")]
pub ghost fn placement_disjoint_all(p: Placement, rest: Seq<Loc>) -> bool;

/// Checks that every location in `locs` is a valid physical placement and pairwise disjoint
/// (`Machine.checkLocsValidDisjoint`).
#[kernel("Machine.checkLocsValidDisjoint")]
pub ghost fn check_locs_valid_disjoint(
    frame_bytes: Nat,
    caller_arg_bytes: Nat,
    locs: Seq<Loc>,
) -> bool;

/// Sequentially writes `(locs, vals)` into `RaStorage` (`Machine.writeLocs`).
#[kernel("Machine.writeLocs")]
pub ghost fn write_locs(st: RaStorage, locs: Seq<Loc>, vals: Seq<Val>) -> RaStorage;

/// Reads a sequence of locations from `RaStorage` (`Machine.readLocs`).
#[kernel("Machine.readLocs")]
pub ghost fn read_locs(st: RaStorage, locs: Seq<Loc>) -> Option<Seq<Val>>;

/// Head-map verification for one target `a64.phys` block (`Machine.checkRaHeadMap`).
#[kernel("Machine.checkRaHeadMap")]
pub ghost fn check_ra_head_map<Wo: Oracle, X: Exts>(
    frame_bytes: Nat,
    caller_arg_bytes: Nat,
    hm: &HeadMap,
    blk: &Block<A64PhysD<Wo, X>>,
) -> bool;

/// Checks whether `p` survives an AAPCS64 call (callee-saved GPR in `saved_set` or caller frame slot,
/// `Machine.placementSurvivesCall`).
#[kernel("Machine.placementSurvivesCall")]
pub ghost fn placement_survives_call(frame_bytes: Nat, saved_set: Nat, p: Placement) -> bool;

/// Checks that argument `idx` conforms to AAPCS64 (`x0..x7` or outgoing stack slot,
/// `Machine.argPlacementAapcs64`).
#[kernel("Machine.argPlacementAapcs64")]
pub ghost fn arg_placement_aapcs64(frame_bytes: Nat, idx: Nat, p: Placement) -> bool;

/// Checks all argument locations sequentially against AAPCS64 (`Machine.checkArgLocsAapcs64`).
#[kernel("Machine.checkArgLocsAapcs64")]
pub ghost fn check_arg_locs_aapcs64(frame_bytes: Nat, idx: Nat, locs: Seq<Loc>) -> bool;

/// Checks that return value `idx` conforms to AAPCS64 (`x0..x1`, `Machine.retPlacementAapcs64`).
#[kernel("Machine.retPlacementAapcs64")]
pub ghost fn ret_placement_aapcs64(idx: Nat, p: Placement) -> bool;

/// Checks all return locations sequentially against AAPCS64 (`Machine.checkRetLocsAapcs64`).
#[kernel("Machine.checkRetLocsAapcs64")]
pub ghost fn check_ret_locs_aapcs64(idx: Nat, locs: Seq<Loc>) -> bool;

/// Call-map verification for one call site (`Machine.checkRaCallMap`).
#[kernel("Machine.checkRaCallMap")]
pub ghost fn check_ra_call_map(
    frame_bytes: Nat,
    caller_arg_bytes: Nat,
    cm: &CallMap,
    callee_iface: &MachIface,
    live_across_locs: Seq<Loc>,
) -> bool;

/// Callee AAPCS64 preservation relation between pre-call `st0` and post-call `st1`
/// (`Machine.CalleePreservesAapcs64`).
#[kernel("Machine.CalleePreservesAapcs64")]
pub ghost fn callee_preserves_aapcs64(st0: RaStorage, st1: RaStorage) -> Prop;

/// Two `Radix<Val>` block environments agree on every slot bit set in `live_mask`
/// (`Machine.EnvAgreeOnMask`).
#[kernel("Machine.EnvAgreeOnMask")]
pub ghost fn env_agree_on_mask(live_mask: Nat, env1: Radix<Val>, env2: Radix<Val>) -> Prop;

// ---- Callee-Saved Preservation, Frame-Bounds & Complete `ra_check_fun` (`Ra.lean`) ------------------

/// Record of callee-saved register saves/restores in a physical function's prologue and epilogue
/// (`Machine.CalleeSaveRecord`).
#[kernel("Machine.CalleeSaveRecord")]
pub ghost struct CalleeSaveRecord {
    /// Packed `Nat` bitset of GPRs clobbered by the function body.
    pub clobbered_mask: Nat,
    /// Packed `Nat` bitset of GPRs saved in the prologue.
    pub saved_mask: Nat,
    /// Packed `Nat` bitset of GPRs restored in the epilogue.
    pub restored_mask: Nat,
    /// `(reg, frame_offset)` pairs saved in the prologue and restored in the epilogue.
    pub save_slots: Seq<(Nat, Nat)>,
}

/// Checks that every clobbered AAPCS64 callee-saved register (`x19..x30`) is saved and restored
/// inside `[0, frame_bytes)` at 8-byte-aligned offsets (`Machine.checkCalleeSaved`).
#[kernel("Machine.checkCalleeSaved")]
pub ghost fn check_callee_saved(frame_bytes: Nat, csr: &CalleeSaveRecord) -> bool;

/// Execution model of prologue save -> body clobber -> epilogue restore for GPRs
/// (`Machine.runWithCalleeSaves`).
#[kernel("Machine.runWithCalleeSaves")]
pub ghost fn run_with_callee_saves(
    csr: &CalleeSaveRecord,
    entry_regs: ghost fn(Nat) -> Option<Val>,
    body_regs: ghost fn(Nat) -> Option<Val>,
    r: Nat,
) -> Option<Val>;

/// Checks that a single `A64PhysOp` SP-relative stack access stays within `[0, frame_bytes + caller_arg_bytes)`
/// (`Machine.checkOpFrameBounds`).
#[kernel("Machine.checkOpFrameBounds")]
pub ghost fn check_op_frame_bounds(frame_bytes: Nat, caller_arg_bytes: Nat, op: A64PhysOp) -> bool;

/// Checks every instruction in a block body obeys `check_op_frame_bounds` (`Machine.checkInstsFrameBounds`).
#[kernel("Machine.checkInstsFrameBounds")]
pub ghost fn check_insts_frame_bounds<Wo: Oracle, X: Exts>(
    frame_bytes: Nat,
    caller_arg_bytes: Nat,
    body: Seq<(Inst<A64PhysD<Wo, X>>, Seq<crate::mir::dialect::MirRegTy>)>,
) -> bool;

/// Checks 16-byte stack alignment and SP-relative frame bounds across all blocks of `fp`
/// (`Machine.checkFunFrameBounds`).
#[kernel("Machine.checkFunFrameBounds")]
pub ghost fn check_fun_frame_bounds<Wo: Oracle, X: Exts>(
    fp: &Fun<A64PhysD<Wo, X>>,
    caller_arg_bytes: Nat,
) -> bool;

/// Mandatory stack-probe gate: refuses any frame `> 4096` bytes (`A64_GUARD_MIN`) lacking a
/// certified stack-probe prologue (`Machine.checkStackProbeRequired`).
#[kernel("Machine.checkStackProbeRequired")]
pub ghost fn check_stack_probe_required(frame_bytes: Nat, has_probe: bool) -> (ok: bool)
    ensures ok <==> (frame_bytes <= A64_GUARD_MIN || has_probe);

/// Per-function register-allocation verification witness (`Machine.RaWitness`).
#[kernel("Machine.RaWitness")]
pub ghost struct RaWitness {
    /// Outgoing caller argument area byte size above the frame.
    pub caller_arg_bytes: Nat,
    /// Callee-saved register save/restore record for prologue & epilogue.
    pub callee_save: CalleeSaveRecord,
    /// Call sites paired with `(callee_fun, call_map, live_across_locs)`.
    pub call_sites: Seq<(FunId, CallMap, Seq<Loc>)>,
}

/// Complete per-function A64 Register-Allocation & Frame Checker (`Machine.ra_check_fun`):
/// verifies post-fixpoint `LiveSet` liveness, head maps, call maps,
/// callee-saved preservation, 16-byte alignment & frame bounds, and mandatory probes for frames `> 4096` B.
#[kernel("Machine.ra_check_fun")]
pub ghost fn ra_check_fun<Wo: Oracle, X: Exts>(
    fp: &Fun<A64PhysD<Wo, X>>,
    w: &SimWitness,
    callees: &Tree<FunId, MachIface>,
    ra: &RaWitness,
) -> bool;

// ---- Executable RA Witness Mirrors & Register-Allocation Pass (`A64Ra`) -----------------------------

/// Executable mirror of `CalleeSaveRecord` quoting to `Machine.CalleeSaveRecord`.
#[derive(Clone, Eq, Default, Quote)]
#[quote_of(crate::a64::ra::CalleeSaveRecord)]
pub struct CalleeSaveRecordX {
    /// Packed bitset of clobbered GPRs.
    pub clobbered_mask: BitSet,
    /// Packed bitset of prologue-saved GPRs.
    pub saved_mask: BitSet,
    /// Packed bitset of epilogue-restored GPRs.
    pub restored_mask: BitSet,
    /// `(reg, frame_offset)` pairs saved in prologue and restored in epilogue.
    pub save_slots: Vec<(u32, u32)>,
}

impl Drop for CalleeSaveRecordX {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let CalleeSaveRecordX {
            clobbered_mask,
            saved_mask,
            restored_mask,
            save_slots,
        } = self;
        let _ = (clobbered_mask, saved_mask, restored_mask, save_slots);
    }
}

/// Executable mirror of `RaWitness` quoting to `Machine.RaWitness`.
#[derive(Clone, Eq, Default, Quote)]
#[quote_of(crate::a64::ra::RaWitness)]
pub struct RaWitnessX {
    /// Outgoing caller argument area byte size.
    pub caller_arg_bytes: u32,
    /// Callee-saved save/restore record.
    pub callee_save: CalleeSaveRecordX,
    /// Call-site records `(callee, call_map, live_across_locs)`.
    pub call_sites: Vec<(ExecFunId, ExecCallMap, Vec<ExecLoc>)>,
}

impl Drop for RaWitnessX {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let RaWitnessX {
            caller_arg_bytes: _,
            callee_save,
            call_sites,
        } = self;
        let _ = (callee_save, call_sites);
    }
}

/// Candidate block-edge or copy move targeted for register coalescing.
#[derive(Copy, Clone, Eq)]
pub struct CoalesceMove {
    /// Source virtual slot index.
    pub src_slot: u32,
    /// Destination virtual slot index.
    pub dst_slot: u32,
    /// Heuristic execution weight (higher inside loops).
    pub weight: u32,
}

/// Configuration for the A64 physical register allocator `A64Ra`.
#[derive(Copy, Clone, Eq)]
pub struct A64RaConfig {
    /// Reserve Apple Darwin platform register `x18` (never allocate `x18`).
    pub reserve_x18: bool,
    /// Reserve `x9` across prologue when stack probes are required (`frame_bytes > 1024`).
    pub reserve_x9_for_probe: bool,
    /// Enable biased move coalescing across block parameters and copies.
    pub enable_coalescing: bool,
    /// Enable spill-slot reuse for non-overlapping spill live ranges.
    pub enable_slot_reuse: bool,
}

impl Default for A64RaConfig {
    open(pub) fn default() -> (cfg: A64RaConfig)
        ensures cfg.reserve_x18 && cfg.reserve_x9_for_probe && cfg.enable_coalescing && cfg.enable_slot_reuse
    {
        A64RaConfig {
            reserve_x18: true,
            reserve_x9_for_probe: true,
            enable_coalescing: true,
            enable_slot_reuse: true,
        }
    }
}

/// AArch64 physical register allocation pass (`a64.sel` -> `a64.phys`) with move coalescing,
/// head/call register-slot maps, and backward post-fixpoint `LiveSet` witness emission.
pub struct A64Ra {
    /// Allocator policy and platform register reservation flags.
    pub config: A64RaConfig,
}

impl A64Ra {
    /// Creates an `A64Ra` pass with default AAPCS64 and Darwin-safe configuration.
    pub open(pub) fn new() -> (pass: A64Ra)
        ensures pass.config == A64RaConfig::default()
    {
        A64Ra {
            config: A64RaConfig::default(),
        }
    }

    /// Whether physical register `reg` is allocatable under `self.config` (always forbids `sp`/`xzr`,
    /// `fp`, `lr`, and `x18` when `reserve_x18` is set).
    pub open(pub) fn is_allocatable_gpr(&self, reg: u32) -> (ok: bool)
        ensures ok ==> (reg < 31u32 && reg != REG_SP && reg != REG_FP && reg != REG_LR)
    {
        if reg >= 31u32 || reg == REG_SP || reg == REG_FP || reg == REG_LR {
            false
        } else if self.config.reserve_x18 && reg == REG_X18 {
            false
        } else {
            true
        }
    }
}

/// Projects a `MirValX` literal to its canonical `ir::dialect::Val` mirror for `a64.phys`.
fn project_mir_val_x(v: &MirValX) -> ExecVal with Alloc {
    match v {
        MirValX::Unit => ExecVal::Unit,
        MirValX::Bool(b) => ExecVal::Bool(*b),
        MirValX::Word64(w, n) => ExecVal::Word(*w, *n),
        MirValX::Ptr(p) => ExecVal::Ptr(*p),
        MirValX::Fn(fid) => ExecVal::Fn(*fid),
        MirValX::Agg(d, fields) => ExecVal::Agg(*d, fields.clone()),
        MirValX::Arr(elems) => ExecVal::Arr(elems.clone()),
        MirValX::Slice(_, _, elems) => ExecVal::Arr(elems.clone()),
        MirValX::TokRef(tok) => ExecVal::Tok(tok.clone()),
    }
}

/// Converts an `a64.sel` operand into an `a64.phys` operand.
fn lower_opnd_to_phys<Wo: Oracle, X: Exts>(
    opnd: &ExecOpnd<A64SelD<Wo, X>>,
) -> ExecOpnd<A64PhysD<Wo, X>> with Alloc {
    match opnd {
        ExecOpnd::Param(k) => ExecOpnd::Param(*k),
        ExecOpnd::Res(k) => ExecOpnd::Res(*k),
        ExecOpnd::Lit(v) => ExecOpnd::Lit(project_mir_val_x(v)),
    }
}

/// Converts a slice of `a64.sel` operands into `a64.phys` operands.
fn lower_opnds_to_phys<Wo: Oracle, X: Exts>(
    opnds: &[ExecOpnd<A64SelD<Wo, X>>],
) -> Vec<ExecOpnd<A64PhysD<Wo, X>>> with Alloc {
    let mut out: Vec<ExecOpnd<A64PhysD<Wo, X>>> = Vec::with_capacity(opnds.len());
    for i in 0usize..opnds.len() {
        out.push(lower_opnd_to_phys(&opnds[i]));
    }
    out
}

/// Converts an `a64.sel` edge into an `a64.phys` edge.
fn lower_edge_to_phys<Wo: Oracle, X: Exts>(
    edge: &ExecEdge<A64SelD<Wo, X>>,
) -> ExecEdge<A64PhysD<Wo, X>> with Alloc {
    ExecEdge::new(edge.to, lower_opnds_to_phys(edge.args.as_slice()))
}

/// Maps an `A64SelOpX` to its executable `SymOp` mirror for `WalkEntry` construction.
fn sel_op_to_exec_sym_op(op: A64SelOpX) -> ExecSymOp {
    match op {
        A64SelOpX::Mir(m) => match m {
            MirOpX::Wrap(b, w, _) => ExecSymOp::Word(b, w),
            MirOpX::Chk(b, sg, w) => ExecSymOp::WordSg(b, sg, w),
            MirOpX::Cmp(rel, sg, w) => ExecSymOp::Cmp(rel, sg, w),
            MirOpX::Widen(sg, wf, wt) => ExecSymOp::Conv(sg, wf, wt),
            MirOpX::Trunc(wf, wt) => ExecSymOp::Trunc(wf, wt),
            MirOpX::Narrow(sf, wf, st, wt) => ExecSymOp::Narrow(sf, wf, st, wt),
            MirOpX::Not(w) => ExecSymOp::BitNot(w),
            MirOpX::BNot => ExecSymOp::BoolNot,
            MirOpX::Select => ExecSymOp::Select,
            MirOpX::Make(ty, discr) => ExecSymOp::Make(ty, discr),
            MirOpX::Get(idx) => ExecSymOp::Field(idx),
            MirOpX::Take(idx) => ExecSymOp::Take(idx),
            MirOpX::Tag => ExecSymOp::Tag,
            MirOpX::SetField(idx) => ExecSymOp::SetField(idx),
            MirOpX::ArrSplat(n) => ExecSymOp::ArrSplat(n),
            MirOpX::Index | MirOpX::IndexU => ExecSymOp::Elem,
            MirOpX::Update | MirOpX::UpdateU => ExecSymOp::ElemUpd,
            MirOpX::Len => ExecSymOp::Len,
            MirOpX::SubSlice => ExecSymOp::SubSlice,
            MirOpX::Load(ty) => ExecSymOp::Load(ty),
            MirOpX::Store(ty) => ExecSymOp::Store(ty),
            MirOpX::PtrAdd(ty) => ExecSymOp::PtrAdd(ty),
            MirOpX::TokOp(tp) => ExecSymOp::TokOp(tp),
            MirOpX::SliceOf(ty) => ExecSymOp::SliceOf(ty),
            MirOpX::FnRef(fid) => ExecSymOp::FnRef(fid),
            MirOpX::Ext(key) => ExecSymOp::Ext(key),
        },
        A64SelOpX::AddsTrap(sg, w) => ExecSymOp::WordSg(ExecBin::Add, sg, w),
        A64SelOpX::SubsTrap(sg, w) => ExecSymOp::WordSg(ExecBin::Sub, sg, w),
        A64SelOpX::Madd(w) => ExecSymOp::Word(ExecBin::Add, w),
        A64SelOpX::Msub(w) => ExecSymOp::Word(ExecBin::Sub, w),
        A64SelOpX::Bic(w) => ExecSymOp::Word(ExecBin::And, w),
        A64SelOpX::Orn(w) => ExecSymOp::Word(ExecBin::Or, w),
        A64SelOpX::Eon(w) => ExecSymOp::Word(ExecBin::Xor, w),
        A64SelOpX::AddrOff | A64SelOpX::AddrScale => ExecSymOp::PtrAdd(0u32),
        A64SelOpX::Clz(w) => ExecSymOp::Word(ExecBin::Shr, w),
        A64SelOpX::Rbit(w) => ExecSymOp::BitNot(w),
        A64SelOpX::Crc32(w) | A64SelOpX::Crc32c(w) => ExecSymOp::Word(ExecBin::Xor, w),
    }
}

/// Records the block-local slot index of `opnd` into `bs` (`Param(k) -> k`, `Res(k) -> param_base + k`).
fn mark_opnd_use<Wo: Oracle, X: Exts>(
    bs: &mut BitSet,
    param_base: u32,
    opnd: &ExecOpnd<A64SelD<Wo, X>>,
) with Alloc {
    match opnd {
        ExecOpnd::Param(k) => bs.set(*k),
        ExecOpnd::Res(k) => bs.set(param_base.wrapping_add(*k)),
        ExecOpnd::Lit(_) => {}
    }
}

/// Maps `opnd` to its block-local source node ID for `WalkEntry.args`.
fn opnd_node_id<Wo: Oracle, X: Exts>(
    param_base: u32,
    opnd: &ExecOpnd<A64SelD<Wo, X>>,
) -> u32 {
    match opnd {
        ExecOpnd::Param(k) => *k,
        ExecOpnd::Res(k) => param_base.wrapping_add(*k),
        ExecOpnd::Lit(_) => 0u32,
    }
}

/// Binary-searches sorted `blocks` for `target_id` and returns its dense index.
fn find_block_index<Wo: Oracle, X: Exts>(
    blocks: &[(u32, ExecBlock<A64SelD<Wo, X>>)],
    target_id: u32,
) -> Option<usize> {
    let mut lo: usize = 0usize;
    let mut hi: usize = blocks.len();
    while lo < hi
        invariant lo <= hi && hi <= blocks.len()
        decreases hi - lo
    {
        let mid = lo + ((hi - lo) / 2usize);
        let id = blocks[mid].0;
        if id == target_id {
            return Option::Some(mid);
        } else if id < target_id {
            lo = mid + 1usize;
        } else {
            hi = mid;
        }
    }
    Option::None
}

/// Rounds `n` up to a multiple of `A64_STACK_ALIGN_BYTES` (`16`).
fn ra_align16(n: u32) -> u32 {
    let rem = n % A64_STACK_ALIGN_BYTES;
    if rem == 0u32 { n } else { n.wrapping_add(A64_STACK_ALIGN_BYTES - rem) }
}

impl<Wo: Oracle, X: Exts> Pass<A64SelD<Wo, X>, A64PhysD<Wo, X>> for A64Ra {
    type C = Sim<SelPhys<Wo, X>>;

    /// Allocates physical A64 registers and frame slots for `f`, coalescing compatible moves and
    /// emitting head maps, call maps, and post-fixpoint `LiveSet` witnesses inside `SimWitness`.
    fn run(
        &self,
        f: &FunArena<A64SelD<Wo, X>>,
        ifaces: &MachIfaces,
    ) -> Result<(FunArena<A64PhysD<Wo, X>>, ExecSimWitness), PassErr> with PassRow + div {
        let live = compute_live_sets(f);
        let moves = if self.config.enable_coalescing {
            coalesce_moves(f, &live)
        } else {
            Vec::new()
        };

        // Build preferred physical register pools respecting Darwin x18 and probe x9 rules.
        let mut caller_saved_pool: Vec<u32> = Vec::new();
        for r in 0u32..19u32 {
            if self.is_allocatable_gpr(r) && !(self.config.reserve_x9_for_probe && r == REG_X9) {
                caller_saved_pool.push(r);
            }
        }
        let mut callee_saved_pool: Vec<u32> = Vec::new();
        for r in 19u32..29u32 {
            if self.is_allocatable_gpr(r) {
                callee_saved_pool.push(r);
            }
        }

        let blks = f.blocks.as_slice();
        let mut has_any_call = false;
        let mut used_callee_saves = BitSet::empty();
        let mut max_spill_bytes: u32 = 0u32;

        // Detect back-edge target blocks (cut heads) for `HeadMap.is_cut`.
        let mut cut_blks = BitSet::empty();
        for bi in 0usize..blks.len() {
            let blk_id = blks[bi].0;
            let blk = &blks[bi].1;
            match &blk.term {
                ExecTerm::Jump(e) => {
                    if e.to <= blk_id {
                        cut_blks.set(e.to);
                    }
                }
                ExecTerm::Branch(_, t, fe) => {
                    if t.to <= blk_id {
                        cut_blks.set(t.to);
                    }
                    if fe.to <= blk_id {
                        cut_blks.set(fe.to);
                    }
                }
                ExecTerm::Switch(_, cases, def) => {
                    let cs = cases.as_slice();
                    for ci in 0usize..cs.len() {
                        if cs[ci].1.to <= blk_id {
                            cut_blks.set(cs[ci].1.to);
                        }
                    }
                    if def.to <= blk_id {
                        cut_blks.set(def.to);
                    }
                }
                ExecTerm::TailCall(_, _) => {
                    has_any_call = true;
                }
                _ => {}
            }
            for ai in 0usize..blk.body.len() {
                if blk.body[ai].0.is_call() {
                    has_any_call = true;
                }
            }
        }

        let mut witness = ExecSimWitness::empty();
        let mut phys_blocks: Vec<(u32, ExecBlock<A64PhysD<Wo, X>>)> =
            Vec::with_capacity(blks.len());

        // Per-block linear-scan allocation honoring call-crossing callee-saved placement and moves.
        for bi in 0usize..blks.len() {
            let blk_id = blks[bi].0;
            let blk = &blks[bi].1;
            let param_count = u32::truncate(blk.params.len());
            let mut total_slots: usize = blk.params.len();
            for ai in 0usize..blk.body.len() {
                total_slots += blk.body[ai].1.len();
            }

            // Collect which local slots are live across any call in this block.
            let mut live_across_call = BitSet::empty();
            if let Option::Some(ls) = live.get(bi) {
                for ai in 0usize..blk.body.len() {
                    if blk.body[ai].0.is_call() {
                        if let Option::Some(inst_lo) = ls.inst_live_out.get(ai) {
                            live_across_call = live_across_call.union(inst_lo);
                        }
                    }
                }
            }

            // Assign each slot a physical register or 8-byte stack spill slot.
            let mut slot_placements: Vec<ExecPlacement> = Vec::with_capacity(total_slots);
            let mut used_regs = BitSet::empty();
            let mut blk_spill_off: u32 = 0u32;

            for slot in 0usize..total_slots {
                let slot_u32 = u32::truncate(slot);
                let crosses_call = live_across_call.test(slot_u32);

                // Check if a coalescing move suggests an already-assigned free physical register.
                let mut chosen: Option<ExecPlacement> = Option::None;
                for mi in 0usize..moves.len() {
                    let mv = moves[mi];
                    if mv.dst_slot == slot_u32 && (mv.src_slot as usize) < slot_placements.len() {
                        if let ExecPlacement::Reg(pref_r) = slot_placements[mv.src_slot as usize] {
                            let ok_class = !crosses_call || (pref_r >= 19u32 && pref_r < 29u32);
                            if ok_class && !used_regs.test(pref_r) && self.is_allocatable_gpr(pref_r)
                            {
                                used_regs.set(pref_r);
                                if pref_r >= 19u32 && pref_r < 29u32 {
                                    used_callee_saves.set(pref_r);
                                }
                                chosen = Option::Some(ExecPlacement::Reg(pref_r));
                                break;
                            }
                        }
                    }
                }

                // Entry block parameters follow AAPCS64 `x0..x7` when available.
                if chosen.is_none() && blk_id == f.entry && slot < 8usize && !crosses_call {
                    let arg_r = u32::truncate(slot);
                    if self.is_allocatable_gpr(arg_r) && !used_regs.test(arg_r) {
                        used_regs.set(arg_r);
                        chosen = Option::Some(ExecPlacement::Reg(arg_r));
                    }
                }

                // Allocate from callee-saved pool for call-crossing values, caller-saved otherwise.
                if chosen.is_none() && crosses_call {
                    for ci in 0usize..callee_saved_pool.len() {
                        let r = callee_saved_pool[ci];
                        if !used_regs.test(r) {
                            used_regs.set(r);
                            used_callee_saves.set(r);
                            chosen = Option::Some(ExecPlacement::Reg(r));
                            break;
                        }
                    }
                }
                if chosen.is_none() && !crosses_call {
                    for ci in 0usize..caller_saved_pool.len() {
                        let r = caller_saved_pool[ci];
                        if !used_regs.test(r) {
                            used_regs.set(r);
                            chosen = Option::Some(ExecPlacement::Reg(r));
                            break;
                        }
                    }
                    if chosen.is_none() {
                        for ci in 0usize..callee_saved_pool.len() {
                            let r = callee_saved_pool[ci];
                            if !used_regs.test(r) {
                                used_regs.set(r);
                                used_callee_saves.set(r);
                                chosen = Option::Some(ExecPlacement::Reg(r));
                                break;
                            }
                        }
                    }
                }

                let pl = match chosen {
                    Option::Some(p) => p,
                    Option::None => {
                        let off = blk_spill_off;
                        blk_spill_off = blk_spill_off.wrapping_add(8u32);
                        if blk_spill_off > max_spill_bytes {
                            max_spill_bytes = blk_spill_off;
                        }
                        ExecPlacement::Frame(off, 8u32)
                    }
                };
                slot_placements.push(pl);
            }

            // Record block `HeadMap`.
            let mut param_nodes: Vec<u32> = Vec::with_capacity(blk.params.len());
            let mut param_locs: Vec<ExecLoc> = Vec::with_capacity(blk.params.len());
            for pi in 0usize..blk.params.len() {
                let p_u32 = u32::truncate(pi);
                param_nodes.push(p_u32);
                let pl = match slot_placements.get(pi) {
                    Option::Some(p) => *p,
                    Option::None => ExecPlacement::Slot(p_u32),
                };
                param_locs.push(ExecLoc::new(p_u32, pl));
            }
            let _ = witness.set_head(
                blk_id,
                ExecHeadMap {
                    src_blk: blk_id,
                    param_nodes,
                    param_locs,
                    is_cut: cut_blks.test(blk_id),
                },
            );

            // Lower instructions, record `WalkEntry`s and `CallMap`s.
            let mut phys_body: Vec<(ExecInst<A64PhysD<Wo, X>>, Vec<crate::mir::dialect::MirRegTyX>)> =
                Vec::with_capacity(blk.body.len());
            let mut next_res_slot: u32 = param_count;
            for ai in 0usize..blk.body.len() {
                let pt = Pt::new(blk_id, u32::truncate(ai));
                let inst = &blk.body[ai].0;
                let res_tys = blk.body[ai].1.clone();
                let res_count = u32::truncate(res_tys.len());

                let phys_inst = match inst {
                    ExecInst::Op(sel_op, args) => {
                        let mut arg_nodes: Vec<u32> = Vec::with_capacity(args.len());
                        for oi in 0usize..args.len() {
                            arg_nodes.push(opnd_node_id(param_count, &args[oi]));
                        }
                        let dst_pl = match slot_placements.get(next_res_slot as usize) {
                            Option::Some(p) => *p,
                            Option::None => ExecPlacement::Slot(next_res_slot),
                        };
                        witness.walk.push(ExecWalkEntry {
                            op: sel_op_to_exec_sym_op(*sel_op),
                            args: arg_nodes,
                            loc: ExecLoc::new(next_res_slot, dst_pl),
                            rule: Option::None,
                        });
                        ExecInst::Op(A64PhysOpX::Sel(*sel_op), lower_opnds_to_phys(args.as_slice()))
                    }
                    ExecInst::Call(callee, args) => {
                        let mut arg_locs: Vec<ExecLoc> = Vec::with_capacity(args.len());
                        for oi in 0usize..args.len() {
                            let src_n = opnd_node_id(param_count, &args[oi]);
                            let pl = if oi < 8usize {
                                ExecPlacement::Reg(u32::truncate(oi))
                            } else {
                                ExecPlacement::Frame(u32::truncate(oi - 8usize) * 8u32, 8u32)
                            };
                            arg_locs.push(ExecLoc::new(src_n, pl));
                        }
                        let mut ret_locs: Vec<ExecLoc> = Vec::with_capacity(res_tys.len());
                        for ri in 0usize..res_tys.len() {
                            let r_slot = next_res_slot.wrapping_add(u32::truncate(ri));
                            let pl = if ri < 2usize {
                                ExecPlacement::Reg(u32::truncate(ri))
                            } else {
                                ExecPlacement::Frame(u32::truncate(ri - 2usize) * 8u32, 8u32)
                            };
                            ret_locs.push(ExecLoc::new(r_slot, pl));
                        }
                        let mut saved_set = BitSet::empty();
                        if let Option::Some(ls) = live.get(bi) {
                            if let Option::Some(inst_lo) = ls.inst_live_out.get(ai) {
                                for s in 0usize..slot_placements.len() {
                                    if inst_lo.test(u32::truncate(s)) {
                                        if let ExecPlacement::Reg(r) = slot_placements[s] {
                                            if r >= 19u32 && r < 29u32 {
                                                saved_set.set(r);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        let _ = ifaces;
                        let _ = witness.record_call(ExecCallMap {
                            tgt_pt: pt,
                            src_blk: blk_id,
                            src_at: u32::truncate(ai),
                            arg_locs,
                            ret_locs,
                            saved_set,
                        });
                        ExecInst::Call(*callee, lower_opnds_to_phys(args.as_slice()))
                    }
                    ExecInst::CallInd(tgt, args) => {
                        let mut arg_locs: Vec<ExecLoc> = Vec::with_capacity(args.len());
                        for oi in 0usize..args.len() {
                            let src_n = opnd_node_id(param_count, &args[oi]);
                            let pl = if oi < 8usize {
                                ExecPlacement::Reg(u32::truncate(oi))
                            } else {
                                ExecPlacement::Frame(u32::truncate(oi - 8usize) * 8u32, 8u32)
                            };
                            arg_locs.push(ExecLoc::new(src_n, pl));
                        }
                        let mut ret_locs: Vec<ExecLoc> = Vec::with_capacity(res_tys.len());
                        for ri in 0usize..res_tys.len() {
                            let r_slot = next_res_slot.wrapping_add(u32::truncate(ri));
                            let pl = if ri < 2usize {
                                ExecPlacement::Reg(u32::truncate(ri))
                            } else {
                                ExecPlacement::Frame(u32::truncate(ri - 2usize) * 8u32, 8u32)
                            };
                            ret_locs.push(ExecLoc::new(r_slot, pl));
                        }
                        let _ = witness.record_call(ExecCallMap {
                            tgt_pt: pt,
                            src_blk: blk_id,
                            src_at: u32::truncate(ai),
                            arg_locs,
                            ret_locs,
                            saved_set: used_callee_saves.clone(),
                        });
                        ExecInst::CallInd(
                            lower_opnd_to_phys(tgt),
                            lower_opnds_to_phys(args.as_slice()),
                        )
                    }
                };
                phys_body.push((phys_inst, res_tys));
                next_res_slot = next_res_slot.wrapping_add(res_count);
            }

            let phys_term = match &blk.term {
                ExecTerm::Jump(e) => ExecTerm::Jump(lower_edge_to_phys(e)),
                ExecTerm::Branch(c, t, fe) => ExecTerm::Branch(
                    lower_opnd_to_phys(c),
                    lower_edge_to_phys(t),
                    lower_edge_to_phys(fe),
                ),
                ExecTerm::Switch(scrut, cases, def) => {
                    let cs = cases.as_slice();
                    let mut out_cs: Vec<(u64, ExecEdge<A64PhysD<Wo, X>>)> =
                        Vec::with_capacity(cs.len());
                    for ci in 0usize..cs.len() {
                        out_cs.push((cs[ci].0, lower_edge_to_phys(&cs[ci].1)));
                    }
                    ExecTerm::Switch(
                        lower_opnd_to_phys(scrut),
                        ExecTree::from_sorted(out_cs),
                        lower_edge_to_phys(def),
                    )
                }
                ExecTerm::TailCall(cal, args) => {
                    ExecTerm::TailCall(*cal, lower_opnds_to_phys(args.as_slice()))
                }
                ExecTerm::Return(args) => ExecTerm::Return(lower_opnds_to_phys(args.as_slice())),
                ExecTerm::Trap(tc) => ExecTerm::Trap(*tc),
            };
            phys_blocks.push((blk_id, ExecBlock::new(blk.params.clone(), phys_body, phys_term)));
        }

        // Compute 16-byte aligned frame size including spills, callee-save slots, and (fp, lr).
        let mut save_count: u32 = 0u32;
        for r in 19u32..29u32 {
            if used_callee_saves.test(r) {
                save_count += 1u32;
            }
        }
        let local_raw = u32::truncate(f.spec.stack_bytes);
        let needs_frame = has_any_call || save_count > 0u32 || max_spill_bytes > 0u32 || local_raw > 0u32;
        let frame_bytes: u32 = if needs_frame {
            let raw = local_raw
                .wrapping_add(max_spill_bytes)
                .wrapping_add(save_count * 8u32)
                .wrapping_add(16u32);
            ra_align16(raw)
        } else {
            0u32
        };
        let has_probe = frame_bytes > A64_PROBE_THRESHOLD_BYTES;

        let phys_spec = A64FunSpecX::new(
            f.arity,
            f.spec.ret_arity,
            f.spec.pre_clauses.clone(),
            frame_bytes,
            has_probe,
        );
        let mut fp: FunArena<A64PhysD<Wo, X>> = FunArena::new(f.arity, f.entry, phys_spec);
        fp.blocks = ExecTree::from_sorted(phys_blocks);
        let site_entries = f.sites.as_slice();
        for si in 0usize..site_entries.len() {
            let _ = fp.add_site(site_entries[si].0, site_entries[si].1);
        }
        witness.live = live;
        Result::Ok((fp, witness))
    }
}

/// Computes per-block backward post-fixpoint `LiveSet` witnesses for `f`.
pub fn compute_live_sets<Wo: Oracle, X: Exts>(
    f: &FunArena<A64SelD<Wo, X>>,
) -> (live: ExecRadix<ExecLiveSet>) with Alloc + div
    requires tree_entries_sorted(f.blocks.view())
    ensures live.len() == f.block_count()
{
    let blks = f.blocks.as_slice();
    let n = blks.len();
    let mut live_in: Vec<BitSet> = Vec::with_capacity(n);
    let mut live_out: Vec<BitSet> = Vec::with_capacity(n);
    let mut inst_out_all: Vec<Vec<BitSet>> = Vec::with_capacity(n);

    for bi in 0usize..n {
        live_in.push(BitSet::empty());
        live_out.push(BitSet::empty());
        let b_len = blks[bi].1.body.len();
        let mut per_inst: Vec<BitSet> = Vec::with_capacity(b_len);
        for _ai in 0usize..b_len {
            per_inst.push(BitSet::empty());
        }
        inst_out_all.push(per_inst);
    }

    // Backward fixed-point iteration until no block's `live_in` or `live_out` grows.
    let mut changed = true;
    let mut iter_budget: usize = n * 4usize + 16usize;
    while changed && iter_budget > 0usize {
        iter_budget -= 1usize;
        changed = false;
        let mut rev: usize = n;
        while rev > 0usize
            invariant rev <= n
            decreases rev
        {
            rev -= 1usize;
            let bi = rev;
            let blk = &blks[bi].1;
            let param_base = u32::truncate(blk.params.len());

            // 1. Compute `new_out` from terminator uses and live successor block parameters.
            let mut new_out = BitSet::empty();
            match &blk.term {
                ExecTerm::Jump(e) => {
                    let succ_opt = find_block_index(blks, e.to);
                    for oi in 0usize..e.args.len() {
                        let used_in_succ = match succ_opt {
                            Option::Some(si) => live_in[si].test(u32::truncate(oi)),
                            Option::None => true,
                        };
                        if used_in_succ {
                            mark_opnd_use(&mut new_out, param_base, &e.args[oi]);
                        }
                    }
                }
                ExecTerm::Branch(cond, t_edge, f_edge) => {
                    mark_opnd_use(&mut new_out, param_base, cond);
                    let t_succ = find_block_index(blks, t_edge.to);
                    for oi in 0usize..t_edge.args.len() {
                        let used = match t_succ {
                            Option::Some(si) => live_in[si].test(u32::truncate(oi)),
                            Option::None => true,
                        };
                        if used {
                            mark_opnd_use(&mut new_out, param_base, &t_edge.args[oi]);
                        }
                    }
                    let f_succ = find_block_index(blks, f_edge.to);
                    for oi in 0usize..f_edge.args.len() {
                        let used = match f_succ {
                            Option::Some(si) => live_in[si].test(u32::truncate(oi)),
                            Option::None => true,
                        };
                        if used {
                            mark_opnd_use(&mut new_out, param_base, &f_edge.args[oi]);
                        }
                    }
                }
                ExecTerm::Switch(scrut, cases, def_edge) => {
                    mark_opnd_use(&mut new_out, param_base, scrut);
                    let cs = cases.as_slice();
                    for ci in 0usize..cs.len() {
                        let e = &cs[ci].1;
                        let c_succ = find_block_index(blks, e.to);
                        for oi in 0usize..e.args.len() {
                            let used = match c_succ {
                                Option::Some(si) => live_in[si].test(u32::truncate(oi)),
                                Option::None => true,
                            };
                            if used {
                                mark_opnd_use(&mut new_out, param_base, &e.args[oi]);
                            }
                        }
                    }
                    let d_succ = find_block_index(blks, def_edge.to);
                    for oi in 0usize..def_edge.args.len() {
                        let used = match d_succ {
                            Option::Some(si) => live_in[si].test(u32::truncate(oi)),
                            Option::None => true,
                        };
                        if used {
                            mark_opnd_use(&mut new_out, param_base, &def_edge.args[oi]);
                        }
                    }
                }
                ExecTerm::TailCall(_, args) | ExecTerm::Return(args) => {
                    for oi in 0usize..args.len() {
                        mark_opnd_use(&mut new_out, param_base, &args[oi]);
                    }
                }
                ExecTerm::Trap(_) => {}
            }

            // 2. Precompute starting result-slot index of each instruction in `blk.body`.
            let b_len = blk.body.len();
            let mut def_starts: Vec<u32> = Vec::with_capacity(b_len);
            let mut slot_cur = param_base;
            for ai in 0usize..b_len {
                def_starts.push(slot_cur);
                slot_cur = slot_cur.wrapping_add(u32::truncate(blk.body[ai].1.len()));
            }

            // 3. Walk `blk.body` backward to compute per-instruction live-out and block `new_in`.
            let mut cur_live = new_out.clone();
            let mut new_inst_out: Vec<BitSet> = Vec::with_capacity(b_len);
            for _ai in 0usize..b_len {
                new_inst_out.push(BitSet::empty());
            }
            let mut a_rev: usize = b_len;
            while a_rev > 0usize
                invariant a_rev <= b_len
                decreases a_rev
            {
                a_rev -= 1usize;
                let ai = a_rev;
                new_inst_out.update(ai, |slot| *slot = cur_live.clone());
                let d_start = def_starts[ai];
                let d_len = u32::truncate(blk.body[ai].1.len());
                for di in 0u32..d_len {
                    cur_live.clear(d_start.wrapping_add(di));
                }
                match &blk.body[ai].0 {
                    ExecInst::Op(_, args) | ExecInst::Call(_, args) => {
                        for oi in 0usize..args.len() {
                            mark_opnd_use(&mut cur_live, param_base, &args[oi]);
                        }
                    }
                    ExecInst::CallInd(tgt, args) => {
                        mark_opnd_use(&mut cur_live, param_base, tgt);
                        for oi in 0usize..args.len() {
                            mark_opnd_use(&mut cur_live, param_base, &args[oi]);
                        }
                    }
                }
            }

            if cur_live != live_in[bi] || new_out != live_out[bi] {
                changed = true;
                live_in.update(bi, |slot| *slot = cur_live);
                live_out.update(bi, |slot| *slot = new_out);
                inst_out_all.update(bi, |slot| *slot = new_inst_out);
            }
        }
    }

    let mut out_sets: Vec<ExecLiveSet> = Vec::with_capacity(n);
    for bi in 0usize..n
        invariant out_sets.len() == bi
    {
        out_sets.push(ExecLiveSet {
            live_in: live_in[bi].clone(),
            live_out: live_out[bi].clone(),
            inst_live_out: inst_out_all[bi].clone(),
        });
    }
    ExecRadix::from_vec(out_sets)
}

/// Collects and coalesces non-interfering copy / block-parameter moves under `live` sets.
pub fn coalesce_moves<Wo: Oracle, X: Exts>(
    f: &FunArena<A64SelD<Wo, X>>,
    live: &ExecRadix<ExecLiveSet>,
) -> (moves: Vec<CoalesceMove>) with Alloc
    requires tree_entries_sorted(f.blocks.view())
    ensures true
{
    let blks = f.blocks.as_slice();
    let mut moves: Vec<CoalesceMove> = Vec::new();
    for bi in 0usize..blks.len() {
        let blk_id = blks[bi].0;
        let blk = &blks[bi].1;
        let param_base = u32::truncate(blk.params.len());
        let mut edges: Vec<&ExecEdge<A64SelD<Wo, X>>> = Vec::new();
        match &blk.term {
            ExecTerm::Jump(e) => edges.push(e),
            ExecTerm::Branch(_, t, fe) => {
                edges.push(t);
                edges.push(fe);
            }
            ExecTerm::Switch(_, cases, def) => {
                let cs = cases.as_slice();
                for ci in 0usize..cs.len() {
                    edges.push(&cs[ci].1);
                }
                edges.push(def);
            }
            _ => {}
        }
        for ei in 0usize..edges.len() {
            let e = edges[ei];
            let weight: u32 = if e.to <= blk_id { 10u32 } else { 1u32 };
            let dst_bi_opt = find_block_index(blks, e.to);
            for pi in 0usize..e.args.len() {
                let dst_slot = u32::truncate(pi);
                let src_opt: Option<u32> = match &e.args[pi] {
                    ExecOpnd::Param(k) => Option::Some(*k),
                    ExecOpnd::Res(k) => Option::Some(param_base.wrapping_add(*k)),
                    ExecOpnd::Lit(_) => Option::None,
                };
                if let Option::Some(src_slot) = src_opt {
                    if src_slot != dst_slot {
                        let interferes = match dst_bi_opt {
                            Option::Some(dst_bi) => match live.get(dst_bi) {
                                Option::Some(ls) => {
                                    ls.live_in.test(src_slot) && ls.live_in.test(dst_slot)
                                }
                                Option::None => false,
                            },
                            Option::None => false,
                        };
                        if !interferes {
                            moves.push(CoalesceMove { src_slot, dst_slot, weight });
                        }
                    }
                }
            }
        }
    }

    // Prioritize higher-weight loop-back-edge moves first (descending weight).
    if moves.len() > 1usize {
        for i in 1usize..moves.len() {
            let mut j = i;
            while j > 0usize
                invariant j <= i && i < moves.len()
                decreases j
            {
                if moves[j].weight > moves[j - 1usize].weight {
                    moves.swap(j - 1usize, j);
                    j -= 1usize;
                } else {
                    break;
                }
            }
        }
    }
    moves
}

/// Extracts the companion `RaWitnessX` (callee-save record, call-site live-across locs, and
/// outgoing argument bytes) for a register-allocated `a64.phys` function.
pub fn build_ra_witness<Wo: Oracle, X: Exts>(
    fp: &FunArena<A64PhysD<Wo, X>>,
    sim_w: &ExecSimWitness,
    ifaces: &MachIfaces,
    caller_arg_bytes: u32,
) -> (ra_w: RaWitnessX) with Alloc
    requires tree_entries_sorted(fp.blocks.view())
    ensures ra_w.caller_arg_bytes == caller_arg_bytes
{
    let mut clobbered = BitSet::empty();
    for wi in 0usize..sim_w.walk.len() {
        if let ExecPlacement::Reg(r) = sim_w.walk[wi].loc.placement {
            clobbered.set(r);
        }
    }
    let head_entries = sim_w.heads.as_slice();
    for hi in 0usize..head_entries.len() {
        let hm = &head_entries[hi].1;
        for pi in 0usize..hm.param_locs.len() {
            if let ExecPlacement::Reg(r) = hm.param_locs[pi].placement {
                clobbered.set(r);
            }
        }
    }

    let mut has_call = false;
    let mut call_sites: Vec<(ExecFunId, ExecCallMap, Vec<ExecLoc>)> = Vec::new();
    let blks = fp.blocks.as_slice();
    for bi in 0usize..blks.len() {
        let blk_id = blks[bi].0;
        let blk = &blks[bi].1;
        for ai in 0usize..blk.body.len() {
            let pt = Pt::new(blk_id, u32::truncate(ai));
            match &blk.body[ai].0 {
                ExecInst::Call(ExecCallee::Direct(fid), args) => {
                    has_call = true;
                    let cm = match sim_w.calls.get(&pt.pack()) {
                        Option::Some(existing) => existing.clone(),
                        Option::None => {
                            let mut arg_locs: Vec<ExecLoc> = Vec::with_capacity(args.len());
                            for oi in 0usize..args.len() {
                                let pl = if oi < 8usize {
                                    ExecPlacement::Reg(u32::truncate(oi))
                                } else {
                                    ExecPlacement::Frame(u32::truncate(oi - 8usize) * 8u32, 8u32)
                                };
                                arg_locs.push(ExecLoc::new(u32::truncate(oi), pl));
                            }
                            let ret_n = match ifaces.get(*fid) {
                                Option::Some(mi) => mi.ret_arity,
                                Option::None => u32::truncate(blk.body[ai].1.len()),
                            };
                            let mut ret_locs: Vec<ExecLoc> = Vec::with_capacity(ret_n as usize);
                            for ri in 0u32..ret_n {
                                let pl = if ri < 2u32 {
                                    ExecPlacement::Reg(ri)
                                } else {
                                    ExecPlacement::Frame((ri - 2u32) * 8u32, 8u32)
                                };
                                ret_locs.push(ExecLoc::new(ri, pl));
                            }
                            ExecCallMap {
                                tgt_pt: pt,
                                src_blk: blk_id,
                                src_at: u32::truncate(ai),
                                arg_locs,
                                ret_locs,
                                saved_set: BitSet::empty(),
                            }
                        }
                    };
                    let mut live_across: Vec<ExecLoc> = Vec::new();
                    for r in 19u32..29u32 {
                        if cm.saved_set.test(r) {
                            live_across.push(ExecLoc::new(r, ExecPlacement::Reg(r)));
                        }
                    }
                    call_sites.push((*fid, cm, live_across));
                }
                ExecInst::Call(ExecCallee::Extern(_), _) | ExecInst::CallInd(_, _) => {
                    has_call = true;
                }
                _ => {}
            }
        }
        match &blk.term {
            ExecTerm::TailCall(_, _) => {
                has_call = true;
            }
            _ => {}
        }
    }

    if has_call {
        clobbered.set(REG_FP);
        clobbered.set(REG_LR);
    }

    let mut saved_mask = BitSet::empty();
    let mut restored_mask = BitSet::empty();
    let mut save_slots: Vec<(u32, u32)> = Vec::new();
    let mut save_off: u32 = 0u32;
    for r in 19u32..31u32 {
        if clobbered.test(r) {
            saved_mask.set(r);
            restored_mask.set(r);
            if save_off + 8u32 <= fp.spec.frame_bytes {
                save_slots.push((r, save_off));
                save_off = save_off.wrapping_add(8u32);
            }
        }
    }

    RaWitnessX {
        caller_arg_bytes,
        callee_save: CalleeSaveRecordX {
            clobbered_mask: clobbered,
            saved_mask,
            restored_mask,
            save_slots,
        },
        call_sites,
    }
}

/// Whether scratch register `x9` is reserved by the probe loop for `frame_bytes`.
pub open(pub) fn probe_clobbers_x9(frame_bytes: u32) -> (clobbers: bool)
    ensures clobbers <==> (frame_bytes > A64_PROBE_THRESHOLD_BYTES)
{
    let _ = REG_X9;
    frame_bytes > A64_PROBE_THRESHOLD_BYTES
}
