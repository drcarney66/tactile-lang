//! x86-64 physical register allocator (`X64Ra`), two-address coalescing, SysV `rax:rdx` 16-byte
//! aggregate returns, callee-saved `rbx`/`rbp`/`r12-r15`, head/call register-slot maps, and
//! post-fixpoint `LiveSet` emission (`machine/x64/ra.tl`).
//!
//! Combines:
//! 1. Ghost RA verification predicates (`X64RaStorage`, `x64_placement_valid`,
//!    `x64_placements_disjoint`, `x64_check_ra_head_map`, `x64_check_ra_call_map`,
//!    `callee_preserves_sysv`, `X64CalleeSaveRecord`, `x64_check_callee_saved`,
//!    `x64_check_fun_frame_bounds`, `x64_check_stack_probe_required`, `X64RaWitness`,
//!    `x64_ra_check_fun`);
//! 2. Executable RA witness mirrors (`X64CalleeSaveRecordX`, `X64RaWitnessX`), two-address
//!    `dst = dst op src` & fixed-register (`rcx`, `rax:rdx`) coalescing helpers, post-fixpoint
//!    `LiveSet` computation, and `X64Ra` (`impl<Wo: Oracle, X: Exts> Pass<X64SelD<Wo, X>,
//!    X64PhysD<Wo, X>>` with `type C = Sim<SelX64Phys<Wo, X>>`).

use crate::mir::dialect::{MirOpX, MirRegTy, MirValX};
use crate::x64::dialect::{
    REG_R8, REG_R9, REG_R10, REG_R11, REG_R12, REG_R13, REG_R14, REG_R15, REG_RAX, REG_RBP,
    REG_RBX, REG_RCX, REG_RDI, REG_RDX, REG_RSI, REG_RSP, X64_R8, X64_R9, X64_RAX, X64_RCX,
    X64_RDI, X64_RDX, X64_RSI, X64_RSP, X64FunSpecX, X64PhysD, X64PhysOp, X64PhysOpX, X64SelD,
    X64SelOpX, x64_callee_saved_mask,
};
use crate::x64::sym::SelX64Phys;
use derive::copy::derive;
use derive::quote::quote_of;
use door::api::Quote;
use ir::dialect::{
    Bin as ExecBin, BitSet, FunId as ExecFunId, OpKey as ExecOpKey, Pt, Radix as ExecRadix,
    Sg as ExecSg, Tree as ExecTree, Val as ExecVal, W as ExecW, tree_entries_sorted,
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
use pcb::blk::syntax::{Block, Edge, Fun, Inst, Term};
use pcb::check::MachIface;
use pcb::corelang::ext::Exts;
use pcb::corelang::trace::Oracle;
use pcb::corelang::val::Val;
use pcb::dialect::FunId;
use pcb::pack::{bits_bit, bits_inter, bits_subset, bits_test};
use pcb::radix::Radix;
use pcb::sim::check::Sim;
use pcb::sim::witness::{CallMap, HeadMap, LiveSet, Loc, Placement, SimWitness};
use pcb::tree::Tree;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::default::Default;

// ---- x86-64 Register, SysV ABI, Frame & Guard Constants ---------------------------------------------

/// Minimum stack-guard size `G >= 4096` guaranteed by the platform assumptions.
pub ghost const X64_GUARD_MIN: Nat = 4096;

/// Frame-size threshold above which the compiler emits a 4 KiB `r11`-counted probe loop.
pub ghost const X64_PROBE_EMIT_THRESHOLD: Nat = 1024;

/// Total number of x86-64 architectural GPR indices (`rax..r15`, where `rsp == 4` is not allocatable).
pub ghost const X64_NUM_GPRS: Nat = 16;

/// System V AMD64 stack pointer alignment requirement in bytes prior to `call` (`16`).
pub ghost const X64_STACK_ALIGN: Nat = 16;

/// System V AMD64 red zone size below `rsp` for leaf functions (`128` bytes).
pub ghost const X64_RED_ZONE: Nat = 128;

/// Packed `Nat` bitset of SysV AMD64 integer argument registers (`rdi`, `rsi`, `rdx`, `rcx`, `r8`, `r9`).
pub open(pub) ghost fn x64_arg_regs_mask() -> (mask: Nat)
    ensures mask
        == bits_bit(X64_RDI)
            + bits_bit(X64_RSI)
            + bits_bit(X64_RDX)
            + bits_bit(X64_RCX)
            + bits_bit(X64_R8)
            + bits_bit(X64_R9)
{
    bits_bit(X64_RDI)
        + bits_bit(X64_RSI)
        + bits_bit(X64_RDX)
        + bits_bit(X64_RCX)
        + bits_bit(X64_R8)
        + bits_bit(X64_R9)
}

/// Packed `Nat` bitset of SysV AMD64 integer/16-byte-aggregate return registers (`rax`, `rdx`).
pub open(pub) ghost fn x64_ret_regs_mask() -> (mask: Nat)
    ensures mask == bits_bit(X64_RAX) + bits_bit(X64_RDX)
{
    bits_bit(X64_RAX) + bits_bit(X64_RDX)
}

/// Executable minimum guard page size in bytes (`4096`).
pub const X64_GUARD_MIN_BYTES: u32 = 4096u32;

/// Executable probe-emission frame threshold in bytes (`1024`).
pub const X64_PROBE_THRESHOLD_BYTES: u32 = 1024u32;

/// Executable SysV AMD64 stack alignment in bytes prior to `call` (`16`).
pub const X64_STACK_ALIGN_BYTES: u32 = 16u32;

/// Executable SysV AMD64 leaf red-zone size in bytes (`128`).
pub const X64_RED_ZONE_BYTES: u32 = 128u32;

// ---- Physical Storage Model & Placement Predicates --------------------------------------------------

/// Abstract physical storage for x86-64 register-allocation verification: 16 GPRs (`rax..r15`)
/// plus byte-addressed stack memory anchored at `rsp`.
pub ghost struct X64RaStorage {
    /// Physical GPR contents indexed by register number (`0..16`).
    pub regs: ghost fn(Nat) -> Option<Val>,
    /// Byte-addressed stack memory contents.
    pub stack: ghost fn(Nat) -> Option<Val>,
    /// Current architectural stack pointer `rsp`.
    pub rsp: Nat,
    /// Current function's local stack frame byte size.
    pub frame_bytes: Nat,
    /// Caller-owned outgoing argument area byte size above the frame.
    pub caller_arg_bytes: Nat,
}

/// Checks validity of `p: Placement` against `(frame_bytes, caller_arg_bytes)` on x86-64:
/// GPRs must be `< 16` and `!= X64_RSP`; frame slots must fit within `frame_bytes + caller_arg_bytes`.
pub open(pub) ghost fn x64_placement_valid(
    frame_bytes: Nat,
    caller_arg_bytes: Nat,
    p: Placement,
) -> bool {
    match p {
        Placement::Reg(r) => r < X64_NUM_GPRS && r != X64_RSP,
        Placement::Frame(off, sz) => sz > 0 && off + sz <= frame_bytes + caller_arg_bytes,
        Placement::Slice(p_reg, l_reg) => {
            p_reg < X64_NUM_GPRS
                && p_reg != X64_RSP
                && l_reg < X64_NUM_GPRS
                && l_reg != X64_RSP
                && p_reg != l_reg
        }
        Placement::Slot(_) | Placement::Region(_) | Placement::Erased => true,
    }
}

/// Decidable pairwise disjointness of two x86-64 physical storage placements.
pub open(pub) ghost fn x64_placements_disjoint(p1: Placement, p2: Placement) -> bool {
    match (p1, p2) {
        (Placement::Reg(r1), Placement::Reg(r2)) => r1 != r2,
        (Placement::Frame(o1, s1), Placement::Frame(o2, s2)) => o1 + s1 <= o2 || o2 + s2 <= o1,
        (Placement::Slice(a1, b1), Placement::Slice(a2, b2)) => {
            a1 != a2 && a1 != b2 && b1 != a2 && b1 != b2
        }
        (Placement::Reg(r), Placement::Slice(a, b))
        | (Placement::Slice(a, b), Placement::Reg(r)) => r != a && r != b,
        _ => true,
    }
}

/// Reads a value from `st: X64RaStorage` at `p: Placement`.
pub open(pub) ghost fn x64_read_placement(st: X64RaStorage, p: Placement) -> Option<Val> {
    match p {
        Placement::Reg(r) => (st.regs)(r),
        Placement::Frame(off, _) => (st.stack)(st.rsp + off),
        _ => Option::None,
    }
}

/// Writes value `v` into `st: X64RaStorage` at `p: Placement`.
pub open(pub) ghost fn x64_write_placement(st: X64RaStorage, p: Placement, v: Val) -> X64RaStorage {
    let prev_regs = st.regs;
    let prev_stack = st.stack;
    let base_rsp = st.rsp;
    match p {
        Placement::Reg(r) => X64RaStorage {
            regs: move |q: Nat| if q == r { Option::Some(v) } else { prev_regs(q) },
            stack: prev_stack,
            rsp: st.rsp,
            frame_bytes: st.frame_bytes,
            caller_arg_bytes: st.caller_arg_bytes,
        },
        Placement::Frame(off, _) => X64RaStorage {
            regs: prev_regs,
            stack: move |a: Nat| if a == base_rsp + off { Option::Some(v) } else { prev_stack(a) },
            rsp: st.rsp,
            frame_bytes: st.frame_bytes,
            caller_arg_bytes: st.caller_arg_bytes,
        },
        _ => st,
    }
}

/// Whether `p` is a concrete physical storage location (`Reg`, `Frame`, or `Slice`).
pub open(pub) ghost fn x64_is_physical_placement(p: Placement) -> bool {
    match p {
        Placement::Reg(_) | Placement::Frame(_, _) | Placement::Slice(_, _) => true,
        _ => false,
    }
}

/// Checks that `p` is pairwise disjoint from every location in `rest`.
pub open(pub) ghost fn x64_placement_disjoint_all(p: Placement, rest: Seq<Loc>) -> bool
    decreases rest.len()
{
    if rest.len() == 0 {
        true
    } else {
        x64_placements_disjoint(p, rest.index_at(0).placement)
            && x64_placement_disjoint_all(p, rest.subrange(1, rest.len()))
    }
}

/// Checks that every location in `locs` is a valid physical placement and pairwise disjoint.
pub open(pub) ghost fn x64_check_locs_valid_disjoint(
    frame_bytes: Nat,
    caller_arg_bytes: Nat,
    locs: Seq<Loc>,
) -> bool
    decreases locs.len()
{
    if locs.len() == 0 {
        true
    } else {
        let p = locs.index_at(0).placement;
        let tail = locs.subrange(1, locs.len());
        x64_is_physical_placement(p)
            && x64_placement_valid(frame_bytes, caller_arg_bytes, p)
            && x64_placement_disjoint_all(p, tail)
            && x64_check_locs_valid_disjoint(frame_bytes, caller_arg_bytes, tail)
    }
}

/// Head-map verification for one target `x64.phys` block.
pub open(pub) ghost fn x64_check_ra_head_map<Wo: Oracle, X: Exts>(
    frame_bytes: Nat,
    caller_arg_bytes: Nat,
    hm: &HeadMap,
    blk: &Block<X64PhysD<Wo, X>>,
) -> bool {
    hm.param_locs.len() == blk.params.len()
        && hm.param_nodes.len() == blk.params.len()
        && x64_check_locs_valid_disjoint(frame_bytes, caller_arg_bytes, hm.param_locs)
}

/// Checks whether `p` survives a SysV AMD64 call (callee-saved GPR `rbx`/`rbp`/`r12-r15` in
/// `saved_set`, or caller frame slot).
pub open(pub) ghost fn x64_placement_survives_call(
    frame_bytes: Nat,
    saved_set: Nat,
    p: Placement,
) -> bool {
    match p {
        Placement::Reg(r) => bits_test(x64_callee_saved_mask(), r) && bits_test(saved_set, r),
        Placement::Frame(off, sz) => sz > 0 && off + sz <= frame_bytes,
        Placement::Slice(a, b) => {
            bits_test(x64_callee_saved_mask(), a)
                && bits_test(saved_set, a)
                && bits_test(x64_callee_saved_mask(), b)
                && bits_test(saved_set, b)
        }
        _ => false,
    }
}

/// Maps SysV integer argument ordinal `idx < 6` to its architectural GPR (`rdi`, `rsi`, `rdx`, `rcx`, `r8`, `r9`).
pub open(pub) ghost fn x64_sysv_arg_reg(idx: Nat) -> Option<Nat> {
    if idx == 0 {
        Option::Some(X64_RDI)
    } else if idx == 1 {
        Option::Some(X64_RSI)
    } else if idx == 2 {
        Option::Some(X64_RDX)
    } else if idx == 3 {
        Option::Some(X64_RCX)
    } else if idx == 4 {
        Option::Some(X64_R8)
    } else if idx == 5 {
        Option::Some(X64_R9)
    } else {
        Option::None
    }
}

/// Checks that argument `idx` conforms to SysV AMD64 (`rdi, rsi, rdx, rcx, r8, r9`, or stacked
/// outgoing argument slot beyond register 5).
pub open(pub) ghost fn x64_arg_placement_sysv(
    frame_bytes: Nat,
    idx: Nat,
    p: Placement,
) -> bool {
    match x64_sysv_arg_reg(idx) {
        Option::Some(r) => p == Placement::Reg(r),
        Option::None => match p {
            Placement::Frame(off, sz) => sz > 0 && off >= 0 && off + sz <= frame_bytes,
            _ => false,
        },
    }
}

/// Checks all argument locations sequentially against SysV AMD64.
pub open(pub) ghost fn x64_check_arg_locs_sysv(
    frame_bytes: Nat,
    idx: Nat,
    locs: Seq<Loc>,
) -> bool
    decreases locs.len()
{
    if locs.len() == 0 {
        true
    } else {
        x64_arg_placement_sysv(frame_bytes, idx, locs.index_at(0).placement)
            && x64_check_arg_locs_sysv(frame_bytes, idx + 1, locs.subrange(1, locs.len()))
    }
}

/// Checks that return value word `idx` conforms to SysV AMD64 (`rax` for word 0, `rdx` for word 1,
/// matching 16-byte `rax:rdx` aggregate returns).
pub open(pub) ghost fn x64_ret_placement_sysv(idx: Nat, p: Placement) -> bool {
    if idx == 0 {
        p == Placement::Reg(X64_RAX)
    } else if idx == 1 {
        p == Placement::Reg(X64_RDX)
    } else {
        false
    }
}

/// Checks all return locations sequentially against SysV AMD64 (`rax`, `rax:rdx`).
pub open(pub) ghost fn x64_check_ret_locs_sysv(idx: Nat, locs: Seq<Loc>) -> bool
    decreases locs.len()
{
    if locs.len() == 0 {
        true
    } else {
        x64_ret_placement_sysv(idx, locs.index_at(0).placement)
            && x64_check_ret_locs_sysv(idx + 1, locs.subrange(1, locs.len()))
    }
}

/// Checks that every location live across a call survives the SysV call boundary.
pub open(pub) ghost fn x64_check_live_across_survive(
    frame_bytes: Nat,
    saved_set: Nat,
    live_across: Seq<Loc>,
) -> bool
    decreases live_across.len()
{
    if live_across.len() == 0 {
        true
    } else {
        x64_placement_survives_call(frame_bytes, saved_set, live_across.index_at(0).placement)
            && x64_check_live_across_survive(
                frame_bytes,
                saved_set,
                live_across.subrange(1, live_across.len()),
            )
    }
}

/// Call-map verification for one x86-64 call site.
pub open(pub) ghost fn x64_check_ra_call_map(
    frame_bytes: Nat,
    caller_arg_bytes: Nat,
    cm: &CallMap,
    callee_iface: &MachIface,
    live_across_locs: Seq<Loc>,
) -> bool {
    cm.arg_locs.len() == callee_iface.arity
        && cm.ret_locs.len() == callee_iface.ret_arity
        && x64_check_locs_valid_disjoint(frame_bytes, caller_arg_bytes, cm.arg_locs)
        && x64_check_locs_valid_disjoint(frame_bytes, caller_arg_bytes, cm.ret_locs)
        && x64_check_arg_locs_sysv(frame_bytes, 0, cm.arg_locs)
        && x64_check_ret_locs_sysv(0, cm.ret_locs)
        && x64_check_live_across_survive(frame_bytes, cm.saved_set, live_across_locs)
}

/// Callee SysV AMD64 preservation relation between pre-call `st0` and post-call `st1`:
/// `rbx`, `rbp`, `r12..=r15`, `rsp`, and caller stack slots `[0, frame_bytes)` are preserved.
pub open(pub) ghost fn callee_preserves_sysv(st0: X64RaStorage, st1: X64RaStorage) -> Prop {
    st1.rsp == st0.rsp
        && (forall r: Nat {
            bits_test(x64_callee_saved_mask(), r) ==> (st1.regs)(r) == (st0.regs)(r)
        })
        && (forall off: Nat {
            off < st0.frame_bytes ==> (st1.stack)(st0.rsp + off) == (st0.stack)(st0.rsp + off)
        })
}

/// Two `Radix<Val>` block environments agree on every slot bit set in `live_mask`.
pub open(pub) ghost fn x64_env_agree_on_mask(
    live_mask: Nat,
    env1: Radix<Val>,
    env2: Radix<Val>,
) -> Prop {
    forall i: Nat { bits_test(live_mask, i) ==> env1.get(i) == env2.get(i) }
}

// ---- Callee-Saved Preservation (`rbx`/`rbp`/`r12-r15`), Frame Bounds & Complete `x64_ra_check_fun` --

/// Record of SysV callee-saved register (`rbx`, `rbp`, `r12..=r15`) saves/restores in a physical
/// x86-64 function's prologue and epilogue.
pub ghost struct X64CalleeSaveRecord {
    /// Packed `Nat` bitset of GPRs clobbered by the function body.
    pub clobbered_mask: Nat,
    /// Packed `Nat` bitset of GPRs saved in the prologue (`push` / frame slots).
    pub saved_mask: Nat,
    /// Packed `Nat` bitset of GPRs restored in the epilogue (`pop` / frame slots).
    pub restored_mask: Nat,
    /// `(reg, frame_offset)` pairs saved in the prologue and restored in the epilogue.
    pub save_slots: Seq<(Nat, Nat)>,
}

/// Checks that every `(reg, off)` in `slots` is a valid 8-byte-aligned slot within `[0, frame_bytes)`.
pub open(pub) ghost fn x64_check_save_slots(
    frame_bytes: Nat,
    slots: Seq<(Nat, Nat)>,
) -> bool
    decreases slots.len()
{
    if slots.len() == 0 {
        true
    } else {
        let (reg, off) = slots.index_at(0);
        bits_test(x64_callee_saved_mask(), reg)
            && (off % 8) == 0
            && off + 8 <= frame_bytes
            && x64_check_save_slots(frame_bytes, slots.subrange(1, slots.len()))
    }
}

/// Checks that every clobbered SysV callee-saved register (`rbx`, `rbp`, `r12..=r15`) is saved
/// in the prologue and restored in the epilogue inside `[0, frame_bytes)`.
pub open(pub) ghost fn x64_check_callee_saved(
    frame_bytes: Nat,
    csr: &X64CalleeSaveRecord,
) -> bool {
    let clob_cs = bits_inter(csr.clobbered_mask, x64_callee_saved_mask());
    bits_subset(clob_cs, csr.saved_mask)
        && bits_subset(csr.saved_mask, csr.restored_mask)
        && bits_subset(csr.saved_mask, x64_callee_saved_mask())
        && x64_check_save_slots(frame_bytes, csr.save_slots)
}

/// Checks that a single `X64PhysOp` RSP-relative stack access stays within `[0, frame_bytes + caller_arg_bytes)`.
pub open(pub) ghost fn x64_check_op_frame_bounds(
    frame_bytes: Nat,
    caller_arg_bytes: Nat,
    op: X64PhysOp,
) -> bool {
    match op {
        X64PhysOp::MovLoadPhys(w, base_reg, off) | X64PhysOp::MovStorePhys(w, base_reg, off) => {
            if base_reg == X64_RSP {
                off >= 0 && ((off as Nat) + (w.bits() / 8) <= frame_bytes + caller_arg_bytes)
            } else {
                true
            }
        }
        _ => true,
    }
}

/// Checks every instruction in a block body obeys `x64_check_op_frame_bounds`.
pub open(pub) ghost fn x64_check_insts_frame_bounds<Wo: Oracle, X: Exts>(
    frame_bytes: Nat,
    caller_arg_bytes: Nat,
    body: Seq<(Inst<X64PhysD<Wo, X>>, Seq<MirRegTy>)>,
) -> bool
    decreases body.len()
{
    if body.len() == 0 {
        true
    } else {
        let ok_head = match body.index_at(0).0 {
            Inst::Op(op, _) => x64_check_op_frame_bounds(frame_bytes, caller_arg_bytes, op),
            _ => true,
        };
        ok_head
            && x64_check_insts_frame_bounds::<Wo, X>(
                frame_bytes,
                caller_arg_bytes,
                body.subrange(1, body.len()),
            )
    }
}

/// Checks 8-byte slot alignment and RSP-relative frame bounds across all blocks of `fp`.
pub open(pub) ghost fn x64_check_fun_frame_bounds<Wo: Oracle, X: Exts>(
    fp: &Fun<X64PhysD<Wo, X>>,
    caller_arg_bytes: Nat,
) -> bool {
    (fp.spec.frame_bytes % 8) == 0
        && fp.blocks.all(|_bid: Nat, blk: Block<X64PhysD<Wo, X>>| {
            x64_check_insts_frame_bounds::<Wo, X>(fp.spec.frame_bytes, caller_arg_bytes, blk.body)
        })
}

/// Mandatory stack-probe gate: refuses any frame `> 4096` bytes (`X64_GUARD_MIN`) lacking a
/// certified 4 KiB `r11`-counted stack-probe prologue.
pub open(pub) ghost fn x64_check_stack_probe_required(
    frame_bytes: Nat,
    has_probe: bool,
) -> (ok: bool)
    ensures ok <==> (frame_bytes <= X64_GUARD_MIN || has_probe)
{
    frame_bytes <= X64_GUARD_MIN || has_probe
}

/// Per-function x86-64 register-allocation verification witness.
pub ghost struct X64RaWitness {
    /// Outgoing caller argument area byte size above the frame.
    pub caller_arg_bytes: Nat,
    /// Callee-saved register save/restore record (`rbx`, `rbp`, `r12..=r15`).
    pub callee_save: X64CalleeSaveRecord,
    /// Call sites paired with `(callee_fun, call_map, live_across_locs)`.
    pub call_sites: Seq<(FunId, CallMap, Seq<Loc>)>,
}

/// Checks every call site recorded in `sites` against `callees` and SysV ABI rules.
pub open(pub) ghost fn x64_check_all_call_sites(
    frame_bytes: Nat,
    caller_arg_bytes: Nat,
    callees: &Tree<FunId, MachIface>,
    sites: Seq<(FunId, CallMap, Seq<Loc>)>,
) -> bool
    decreases sites.len()
{
    if sites.len() == 0 {
        true
    } else {
        let (callee_id, cm, live_across) = sites.index_at(0);
        let ok_head = match callees.get(callee_id) {
            Option::Some(ci) => {
                x64_check_ra_call_map(frame_bytes, caller_arg_bytes, &cm, &ci, live_across)
            }
            Option::None => false,
        };
        ok_head
            && x64_check_all_call_sites(
                frame_bytes,
                caller_arg_bytes,
                callees,
                sites.subrange(1, sites.len()),
            )
    }
}

/// Checks that outgoing edge `e` satisfies the backward post-fixpoint liveness condition
/// `live(e.to).live_in <= blk_live_out`.
pub open(pub) ghost fn x64_check_edge_liveness<Wo: Oracle, X: Exts>(
    live: Radix<LiveSet>,
    blk_live_out: Nat,
    e: Edge<X64PhysD<Wo, X>>,
) -> bool {
    match live.get(e.to) {
        Option::Some(succ_ls) => bits_subset(succ_ls.live_in, blk_live_out),
        Option::None => false,
    }
}

/// Checks every successor edge of terminator `term` against `blk_live_out`.
pub open(pub) ghost fn x64_check_term_liveness<Wo: Oracle, X: Exts>(
    live: Radix<LiveSet>,
    blk_live_out: Nat,
    term: Term<X64PhysD<Wo, X>>,
) -> bool {
    match term {
        Term::Jump(e) => x64_check_edge_liveness::<Wo, X>(live, blk_live_out, e),
        Term::Branch(_, t_e, f_e) => {
            x64_check_edge_liveness::<Wo, X>(live, blk_live_out, t_e)
                && x64_check_edge_liveness::<Wo, X>(live, blk_live_out, f_e)
        }
        Term::Switch(_, arms, dflt) => {
            arms.all(|_k: Nat, e: Edge<X64PhysD<Wo, X>>| {
                x64_check_edge_liveness::<Wo, X>(live, blk_live_out, e)
            }) && x64_check_edge_liveness::<Wo, X>(live, blk_live_out, dflt)
        }
        Term::TailCall(_, _) | Term::Return(_) | Term::Trap(_) => true,
    }
}

/// Verifies per-block post-fixpoint `LiveSet` coverage and CFG edge monotonicity across `fp`.
pub open(pub) ghost fn x64_check_fun_liveness<Wo: Oracle, X: Exts>(
    fp: &Fun<X64PhysD<Wo, X>>,
    live: Radix<LiveSet>,
) -> bool {
    fp.blocks.all(|bid: Nat, blk: Block<X64PhysD<Wo, X>>| match live.get(bid) {
        Option::Some(ls) => x64_check_term_liveness::<Wo, X>(live, ls.live_out, blk.term),
        Option::None => false,
    })
}

/// Complete per-function x86-64 Register-Allocation & Frame Checker:
/// verifies post-fixpoint `LiveSet` liveness, head maps, SysV call maps (`rax:rdx` returns),
/// callee-saved `rbx`/`rbp`/`r12-r15`, RSP-relative frame bounds, and mandatory 4 KiB probes
/// for frames `> 4096` bytes.
pub open(pub) ghost fn x64_ra_check_fun<Wo: Oracle, X: Exts>(
    fp: &Fun<X64PhysD<Wo, X>>,
    w: &SimWitness,
    callees: &Tree<FunId, MachIface>,
    ra: &X64RaWitness,
) -> bool {
    let heads_ok = fp.blocks.all(|bid: Nat, blk: Block<X64PhysD<Wo, X>>| {
        match w.heads.get_nat(bid) {
            Option::Some(hm) => {
                x64_check_ra_head_map::<Wo, X>(fp.spec.frame_bytes, ra.caller_arg_bytes, &hm, &blk)
            }
            Option::None => false,
        }
    });
    x64_check_fun_liveness::<Wo, X>(fp, w.live)
        && heads_ok
        && x64_check_all_call_sites(
            fp.spec.frame_bytes,
            ra.caller_arg_bytes,
            callees,
            ra.call_sites,
        )
        && x64_check_callee_saved(fp.spec.frame_bytes, &ra.callee_save)
        && x64_check_fun_frame_bounds::<Wo, X>(fp, ra.caller_arg_bytes)
        && x64_check_stack_probe_required(fp.spec.frame_bytes, fp.spec.has_probe)
}

/// The x86-64 RA checker refuses every function with `frame_bytes > 4096` and `has_probe == false`.
pub law x64_ra_refuses_unprobed_large_frame<Wo: Oracle, X: Exts>(
    fp: &Fun<X64PhysD<Wo, X>>,
    w: &SimWitness,
    callees: &Tree<FunId, MachIface>,
    ra: &X64RaWitness,
)
    requires fp.spec.frame_bytes > X64_GUARD_MIN && !fp.spec.has_probe
    ensures x64_ra_check_fun(fp, w, callees, ra) == false
    by crush([x64_ra_check_fun, x64_check_stack_probe_required]);

// ---- Executable RA Witness Mirrors & Register-Allocation Pass (`X64Ra`) -----------------------------

/// Executable mirror of `X64CalleeSaveRecord` quoting to `crate::x64::ra::X64CalleeSaveRecord`.
#[derive(Clone, Eq, Default, Quote)]
#[quote_of(crate::x64::ra::X64CalleeSaveRecord)]
pub struct X64CalleeSaveRecordX {
    /// Packed bitset of clobbered GPRs.
    pub clobbered_mask: BitSet,
    /// Packed bitset of prologue-saved GPRs (`rbx`, `rbp`, `r12..=r15`).
    pub saved_mask: BitSet,
    /// Packed bitset of epilogue-restored GPRs.
    pub restored_mask: BitSet,
    /// `(reg, frame_offset)` pairs saved in prologue and restored in epilogue.
    pub save_slots: Vec<(u32, u32)>,
}

impl Drop for X64CalleeSaveRecordX {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let X64CalleeSaveRecordX {
            clobbered_mask,
            saved_mask,
            restored_mask,
            save_slots,
        } = self;
        let _ = (clobbered_mask, saved_mask, restored_mask, save_slots);
    }
}

/// Executable mirror of `X64RaWitness` quoting to `crate::x64::ra::X64RaWitness`.
#[derive(Clone, Eq, Default, Quote)]
#[quote_of(crate::x64::ra::X64RaWitness)]
pub struct X64RaWitnessX {
    /// Outgoing caller argument area byte size.
    pub caller_arg_bytes: u32,
    /// Callee-saved save/restore record (`rbx`, `rbp`, `r12..=r15`).
    pub callee_save: X64CalleeSaveRecordX,
    /// Call-site records `(callee, call_map, live_across_locs)`.
    pub call_sites: Vec<(ExecFunId, ExecCallMap, Vec<ExecLoc>)>,
}

impl Drop for X64RaWitnessX {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let X64RaWitnessX {
            caller_arg_bytes: _,
            callee_save,
            call_sites,
        } = self;
        let _ = (callee_save, call_sites);
    }
}

/// Candidate move targeted for x86-64 register coalescing (two-address `dst = dst op src` ties,
/// block-edge moves, and fixed-register `rcx`/`rax:rdx` pre-coloring hints).
#[derive(Copy, Clone, Eq)]
pub struct TwoAddrCoalesceMove {
    /// Source virtual slot index.
    pub src_slot: u32,
    /// Destination virtual slot index (tied to `src_slot` in two-address ops).
    pub dst_slot: u32,
    /// Optional fixed physical register preference (`Some(REG_RAX)`, `Some(REG_RDX)`, `Some(REG_RCX)`).
    pub fixed_hint: Option<u32>,
    /// Heuristic execution weight (higher inside loops and for two-address ties).
    pub weight: u32,
}

/// Configuration for the x86-64 physical register allocator `X64Ra`.
#[derive(Copy, Clone, Eq)]
pub struct X64RaConfig {
    /// Reserve `rbp` as a dedicated frame pointer (when `false`, `rbp` is allocatable as callee-saved).
    pub reserve_rbp_fp: bool,
    /// Reserve `r11` across prologue when stack probes are required (`frame_bytes > 1024`).
    pub reserve_r11_for_probe: bool,
    /// Enable biased two-address coalescing to avoid pre-op `mov dst, src0` copies.
    pub enable_two_addr_coalescing: bool,
    /// Enable spill-slot reuse for non-overlapping spill live ranges.
    pub enable_slot_reuse: bool,
}

impl Default for X64RaConfig {
    open(pub) fn default() -> (cfg: X64RaConfig)
        ensures cfg.reserve_rbp_fp
            && cfg.reserve_r11_for_probe
            && cfg.enable_two_addr_coalescing
            && cfg.enable_slot_reuse
    {
        X64RaConfig {
            reserve_rbp_fp: true,
            reserve_r11_for_probe: true,
            enable_two_addr_coalescing: true,
            enable_slot_reuse: true,
        }
    }
}

/// x86-64 physical register allocation pass (`x64.sel` -> `x64.phys`) with two-address coalescing,
/// SysV `rax:rdx` 16-byte aggregate return placement, callee-saved `rbx`/`rbp`/`r12-r15` tracking,
/// and backward post-fixpoint `LiveSet` witness emission.
pub struct X64Ra {
    /// Allocator policy and frame-pointer/probe register reservation flags.
    pub config: X64RaConfig,
}

impl X64Ra {
    /// Creates an `X64Ra` pass with default SysV AMD64 configuration.
    pub open(pub) fn new() -> (pass: X64Ra)
        ensures pass.config == X64RaConfig::default()
    {
        X64Ra {
            config: X64RaConfig::default(),
        }
    }

    /// Whether physical GPR `reg` (`0..=15`) is allocatable under `self.config` (always forbids `rsp`,
    /// and forbids `rbp` when `reserve_rbp_fp` is set).
    pub open(pub) fn is_allocatable_gpr(&self, reg: u32) -> (ok: bool)
        ensures ok ==> (reg < 16u32 && reg != REG_RSP)
    {
        if reg >= 16u32 || reg == REG_RSP {
            false
        } else if self.config.reserve_rbp_fp && reg == REG_RBP {
            false
        } else {
            true
        }
    }
}

/// Projects a `MirValX` literal to its canonical `ir::dialect::Val` mirror for `x64.phys`.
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

/// Converts an `x64.sel` operand into an `x64.phys` operand.
fn lower_opnd_to_phys<Wo: Oracle, X: Exts>(
    opnd: &ExecOpnd<X64SelD<Wo, X>>,
) -> ExecOpnd<X64PhysD<Wo, X>> with Alloc {
    match opnd {
        ExecOpnd::Param(k) => ExecOpnd::Param(*k),
        ExecOpnd::Res(k) => ExecOpnd::Res(*k),
        ExecOpnd::Lit(v) => ExecOpnd::Lit(project_mir_val_x(v)),
    }
}

/// Converts a slice of `x64.sel` operands into `x64.phys` operands.
fn lower_opnds_to_phys<Wo: Oracle, X: Exts>(
    opnds: &[ExecOpnd<X64SelD<Wo, X>>],
) -> Vec<ExecOpnd<X64PhysD<Wo, X>>> with Alloc {
    let mut out: Vec<ExecOpnd<X64PhysD<Wo, X>>> = Vec::with_capacity(opnds.len());
    for i in 0usize..opnds.len() {
        out.push(lower_opnd_to_phys(&opnds[i]));
    }
    out
}

/// Converts an `x64.sel` edge into an `x64.phys` edge.
fn lower_edge_to_phys<Wo: Oracle, X: Exts>(
    edge: &ExecEdge<X64SelD<Wo, X>>,
) -> ExecEdge<X64PhysD<Wo, X>> with Alloc {
    ExecEdge::new(edge.to, lower_opnds_to_phys(edge.args.as_slice()))
}

/// Maps an `X64SelOpX` to its executable `SymOp` mirror for `WalkEntry` construction.
fn sel_op_to_exec_sym_op(op: X64SelOpX) -> ExecSymOp {
    match op {
        X64SelOpX::Mir(m) => match m {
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
        X64SelOpX::TwoAddrAlu(b, w) => ExecSymOp::Word(b, w),
        X64SelOpX::AddTrap(sg, w) => ExecSymOp::WordSg(ExecBin::Add, sg, w),
        X64SelOpX::SubTrap(sg, w) => ExecSymOp::WordSg(ExecBin::Sub, sg, w),
        X64SelOpX::ImulTrap(sg, w) => ExecSymOp::WordSg(ExecBin::Mul, sg, w),
        X64SelOpX::CqoIdiv(sg, w, is_rem) => {
            ExecSymOp::WordSg(if is_rem { ExecBin::Rem } else { ExecBin::Div }, sg, w)
        }
        X64SelOpX::ShiftCl(b, sg, w) => match b {
            ExecBin::Shr => ExecSymOp::WordSg(ExecBin::Shr, sg, w),
            _ => ExecSymOp::Word(b, w),
        },
        X64SelOpX::LeaAddr => ExecSymOp::Ext(ExecOpKey::from_raw(0x8664_0050u64)),
        X64SelOpX::Lzcnt(w) => ExecSymOp::Ext(ExecOpKey::from_raw(match w {
            ExecW::W32 => 0x8664_0002u64,
            _ => 0x8664_0001u64,
        })),
        X64SelOpX::Tzcnt(w) => ExecSymOp::Ext(ExecOpKey::from_raw(match w {
            ExecW::W32 => 0x8664_0006u64,
            _ => 0x8664_0005u64,
        })),
        X64SelOpX::Popcnt(w) => ExecSymOp::Ext(ExecOpKey::from_raw(match w {
            ExecW::W32 => 0x8664_0008u64,
            _ => 0x8664_0007u64,
        })),
        X64SelOpX::Bswap(w) => ExecSymOp::Ext(ExecOpKey::from_raw(match w {
            ExecW::W32 => 0x8664_000au64,
            _ => 0x8664_0009u64,
        })),
        X64SelOpX::Crc32c(w) => ExecSymOp::Ext(ExecOpKey::from_raw(match w {
            ExecW::W8 => 0x8664_0014u64,
            ExecW::W16 => 0x8664_0015u64,
            ExecW::W32 => 0x8664_0016u64,
            ExecW::W64 => 0x8664_0017u64,
        })),
    }
}

/// Records the block-local slot index of `opnd` into `bs` (`Param(k) -> k`, `Res(k) -> param_base + k`).
fn mark_opnd_use<Wo: Oracle, X: Exts>(
    bs: &mut BitSet,
    param_base: u32,
    opnd: &ExecOpnd<X64SelD<Wo, X>>,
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
    opnd: &ExecOpnd<X64SelD<Wo, X>>,
) -> u32 {
    match opnd {
        ExecOpnd::Param(k) => *k,
        ExecOpnd::Res(k) => param_base.wrapping_add(*k),
        ExecOpnd::Lit(_) => 0u32,
    }
}

/// Returns the block-local slot index of `opnd` when it references a virtual value (not a literal).
fn opnd_slot_opt<Wo: Oracle, X: Exts>(
    param_base: u32,
    opnd: &ExecOpnd<X64SelD<Wo, X>>,
) -> Option<u32> {
    match opnd {
        ExecOpnd::Param(k) => Option::Some(*k),
        ExecOpnd::Res(k) => Option::Some(param_base.wrapping_add(*k)),
        ExecOpnd::Lit(_) => Option::None,
    }
}

/// Binary-searches sorted `blocks` for `target_id` and returns its dense index.
fn find_block_index<Wo: Oracle, X: Exts>(
    blocks: &[(u32, ExecBlock<X64SelD<Wo, X>>)],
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

/// Computes the minimal 8-byte-aligned local stack subtraction `>= local_bytes` preserving SysV
/// 16-byte `rsp` alignment prior to `call`: `(8 + pushed_callee_bytes + aligned) % 16 == 0`.
fn ra_align_frame_call16(local_bytes: u32, pushed_callee_bytes: u32) -> u32 {
    let rem8 = local_bytes % 8u32;
    let b8 = if rem8 == 0u32 { local_bytes } else { local_bytes.wrapping_add(8u32 - rem8) };
    let total_mod = (8u32
        + (pushed_callee_bytes % X64_STACK_ALIGN_BYTES)
        + (b8 % X64_STACK_ALIGN_BYTES))
        % X64_STACK_ALIGN_BYTES;
    if total_mod == 0u32 {
        b8
    } else {
        b8.wrapping_add(X64_STACK_ALIGN_BYTES - total_mod)
    }
}

impl<Wo: Oracle, X: Exts> Pass<X64SelD<Wo, X>, X64PhysD<Wo, X>> for X64Ra {
    type C = Sim<SelX64Phys<Wo, X>>;

    /// Allocates physical x86-64 GPRs and frame slots for `f`, coalescing two-address operands and
    /// emitting SysV head/call maps and post-fixpoint `LiveSet` witnesses inside `SimWitness`.
    fn run(
        &self,
        f: &FunArena<X64SelD<Wo, X>>,
        ifaces: &MachIfaces,
    ) -> Result<(FunArena<X64PhysD<Wo, X>>, ExecSimWitness), PassErr> with PassRow + div {
        let live = compute_live_sets(f);
        let moves = if self.config.enable_two_addr_coalescing {
            coalesce_two_addr_moves(f, &live)
        } else {
            Vec::new()
        };

        // Build SysV AMD64 caller-saved and callee-saved register pools.
        let caller_candidates: [u32; 9] = [
            REG_RAX, REG_RCX, REG_RDX, REG_RSI, REG_RDI, REG_R8, REG_R9, REG_R10, REG_R11,
        ];
        let mut caller_saved_pool: Vec<u32> = Vec::with_capacity(9usize);
        for ci in 0usize..9usize {
            let r = caller_candidates[ci];
            if self.is_allocatable_gpr(r) && !(self.config.reserve_r11_for_probe && r == REG_R11) {
                caller_saved_pool.push(r);
            }
        }
        let callee_candidates: [u32; 6] = [
            REG_RBX, REG_R12, REG_R13, REG_R14, REG_R15, REG_RBP,
        ];
        let mut callee_saved_pool: Vec<u32> = Vec::with_capacity(6usize);
        for ci in 0usize..6usize {
            let r = callee_candidates[ci];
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
        let mut phys_blocks: Vec<(u32, ExecBlock<X64PhysD<Wo, X>>)> =
            Vec::with_capacity(blks.len());

        // Per-block linear-scan allocation honoring SysV ABI, two-address ties, and fixed hints.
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

            let mut slot_placements: Vec<ExecPlacement> = Vec::with_capacity(total_slots);
            let mut used_regs = BitSet::empty();
            let mut blk_spill_off: u32 = 0u32;

            for slot in 0usize..total_slots {
                let slot_u32 = u32::truncate(slot);
                let crosses_call = live_across_call.test(slot_u32);
                let mut chosen: Option<ExecPlacement> = Option::None;

                // 1. Honor fixed-register hints (`rcx` shift counts, `rax`/`rdx` div/mul) & coalesced ties.
                for mi in 0usize..moves.len() {
                    let mv = moves[mi];
                    if mv.dst_slot == slot_u32 {
                        if let Option::Some(hint_r) = mv.fixed_hint {
                            let ok_class = !crosses_call || is_sysv_callee_saved(hint_r);
                            if ok_class && !used_regs.test(hint_r) && self.is_allocatable_gpr(hint_r)
                            {
                                used_regs.set(hint_r);
                                if is_sysv_callee_saved(hint_r) {
                                    used_callee_saves.set(hint_r);
                                }
                                chosen = Option::Some(ExecPlacement::Reg(hint_r));
                                break;
                            }
                        }
                        if (mv.src_slot as usize) < slot_placements.len() {
                            if let ExecPlacement::Reg(pref_r) = slot_placements[mv.src_slot as usize]
                            {
                                let ok_class = !crosses_call || is_sysv_callee_saved(pref_r);
                                if ok_class
                                    && !used_regs.test(pref_r)
                                    && self.is_allocatable_gpr(pref_r)
                                {
                                    used_regs.set(pref_r);
                                    if is_sysv_callee_saved(pref_r) {
                                        used_callee_saves.set(pref_r);
                                    }
                                    chosen = Option::Some(ExecPlacement::Reg(pref_r));
                                    break;
                                }
                            }
                        }
                    }
                }

                // 2. Entry block parameters follow SysV AMD64 (`rdi, rsi, rdx, rcx, r8, r9`).
                if chosen.is_none() && blk_id == f.entry && !crosses_call {
                    if let Option::Some(arg_r) = sysv_arg_reg_exec(slot_u32) {
                        if self.is_allocatable_gpr(arg_r) && !used_regs.test(arg_r) {
                            used_regs.set(arg_r);
                            chosen = Option::Some(ExecPlacement::Reg(arg_r));
                        }
                    }
                }

                // 3. Allocate from callee-saved pool for call-crossing values, caller-saved otherwise.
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

            // Lower instructions, record `WalkEntry`s and SysV `CallMap`s.
            let mut phys_body: Vec<(ExecInst<X64PhysD<Wo, X>>, Vec<crate::mir::dialect::MirRegTyX>)> =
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
                        ExecInst::Op(X64PhysOpX::Sel(*sel_op), lower_opnds_to_phys(args.as_slice()))
                    }
                    ExecInst::Call(callee, args) => {
                        let mut arg_locs: Vec<ExecLoc> = Vec::with_capacity(args.len());
                        for oi in 0usize..args.len() {
                            let src_n = opnd_node_id(param_count, &args[oi]);
                            let pl = match sysv_arg_reg_exec(u32::truncate(oi)) {
                                Option::Some(r) => ExecPlacement::Reg(r),
                                Option::None => {
                                    ExecPlacement::Frame(u32::truncate(oi - 6usize) * 8u32, 8u32)
                                }
                            };
                            arg_locs.push(ExecLoc::new(src_n, pl));
                        }
                        let mut ret_locs: Vec<ExecLoc> = Vec::with_capacity(res_tys.len());
                        for ri in 0usize..res_tys.len() {
                            let r_slot = next_res_slot.wrapping_add(u32::truncate(ri));
                            let pl = match sysv_ret_reg_exec(u32::truncate(ri)) {
                                Option::Some(r) => ExecPlacement::Reg(r),
                                Option::None => {
                                    ExecPlacement::Frame(u32::truncate(ri - 2usize) * 8u32, 8u32)
                                }
                            };
                            ret_locs.push(ExecLoc::new(r_slot, pl));
                        }
                        let mut saved_set = BitSet::empty();
                        if let Option::Some(ls) = live.get(bi) {
                            if let Option::Some(inst_lo) = ls.inst_live_out.get(ai) {
                                for s in 0usize..slot_placements.len() {
                                    if inst_lo.test(u32::truncate(s)) {
                                        if let ExecPlacement::Reg(r) = slot_placements[s] {
                                            if is_sysv_callee_saved(r) {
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
                            let pl = match sysv_arg_reg_exec(u32::truncate(oi)) {
                                Option::Some(r) => ExecPlacement::Reg(r),
                                Option::None => {
                                    ExecPlacement::Frame(u32::truncate(oi - 6usize) * 8u32, 8u32)
                                }
                            };
                            arg_locs.push(ExecLoc::new(src_n, pl));
                        }
                        let mut ret_locs: Vec<ExecLoc> = Vec::with_capacity(res_tys.len());
                        for ri in 0usize..res_tys.len() {
                            let r_slot = next_res_slot.wrapping_add(u32::truncate(ri));
                            let pl = match sysv_ret_reg_exec(u32::truncate(ri)) {
                                Option::Some(r) => ExecPlacement::Reg(r),
                                Option::None => {
                                    ExecPlacement::Frame(u32::truncate(ri - 2usize) * 8u32, 8u32)
                                }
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
                    let mut out_cs: Vec<(u64, ExecEdge<X64PhysD<Wo, X>>)> =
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

        // Compute SysV 16-byte call-aligned frame size (accounting for 8B ret addr + pushed saves).
        let mut save_count: u32 = 0u32;
        for ci in 0usize..6usize {
            if used_callee_saves.test(callee_candidates[ci]) {
                save_count += 1u32;
            }
        }
        let local_raw = u32::truncate(f.spec.stack_bytes);
        let needs_frame =
            has_any_call || save_count > 0u32 || max_spill_bytes > 0u32 || local_raw > 0u32;
        let frame_bytes: u32 = if needs_frame {
            let rbp_extra: u32 =
                if self.config.reserve_rbp_fp && !used_callee_saves.test(REG_RBP) {
                    8u32
                } else {
                    0u32
                };
            let pushed_bytes = (save_count * 8u32).wrapping_add(rbp_extra);
            let raw = local_raw.wrapping_add(max_spill_bytes);
            ra_align_frame_call16(raw, pushed_bytes)
        } else {
            0u32
        };
        let has_probe = frame_bytes > X64_PROBE_THRESHOLD_BYTES;

        let phys_spec = X64FunSpecX::new(
            f.arity,
            f.spec.ret_arity,
            f.spec.pre_clauses.clone(),
            frame_bytes,
            has_probe,
        );
        let mut fp: FunArena<X64PhysD<Wo, X>> = FunArena::new(f.arity, f.entry, phys_spec);
        fp.blocks = ExecTree::from_sorted(phys_blocks);
        let site_entries = f.sites.as_slice();
        for si in 0usize..site_entries.len() {
            let _ = fp.add_site(site_entries[si].0, site_entries[si].1);
        }
        witness.live = live;
        Result::Ok((fp, witness))
    }
}

/// Whether GPR `reg` is a SysV AMD64 callee-saved register (`rbx`, `rbp`, `r12..=r15`).
pub open(pub) fn is_sysv_callee_saved(reg: u32) -> (cs: bool)
    ensures cs
        <==> (reg == REG_RBX
            || reg == REG_RBP
            || reg == REG_R12
            || reg == REG_R13
            || reg == REG_R14
            || reg == REG_R15)
{
    reg == REG_RBX
        || reg == REG_RBP
        || reg == REG_R12
        || reg == REG_R13
        || reg == REG_R14
        || reg == REG_R15
}

/// Maps SysV integer argument ordinal `0..6` to its architectural register (`rdi, rsi, rdx, rcx, r8, r9`).
pub open(pub) fn sysv_arg_reg_exec(ord: u32) -> (reg: Option<u32>)
    ensures reg.is_some() <==> (ord < 6u32)
{
    match ord {
        0u32 => Option::Some(REG_RDI),
        1u32 => Option::Some(REG_RSI),
        2u32 => Option::Some(REG_RDX),
        3u32 => Option::Some(REG_RCX),
        4u32 => Option::Some(REG_R8),
        5u32 => Option::Some(REG_R9),
        _ => Option::None,
    }
}

/// Maps SysV integer / 16-byte-aggregate return word ordinal `0..2` to `rax` (`0`) or `rdx` (`1`).
pub open(pub) fn sysv_ret_reg_exec(ord: u32) -> (reg: Option<u32>)
    ensures reg.is_some() <==> (ord < 2u32)
{
    match ord {
        0u32 => Option::Some(REG_RAX),
        1u32 => Option::Some(REG_RDX),
        _ => Option::None,
    }
}

/// Computes per-block backward post-fixpoint `LiveSet` witnesses for `f`.
pub fn compute_live_sets<Wo: Oracle, X: Exts>(
    f: &FunArena<X64SelD<Wo, X>>,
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
    while changed {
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
                new_inst_out[ai] = cur_live.clone();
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
                live_in[bi] = cur_live;
                live_out[bi] = new_out;
                inst_out_all[bi] = new_inst_out;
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

/// Collects and coalesces two-address `dst = dst op src` ties, block-parameter copies, and fixed
/// `rcx`/`rax:rdx` moves under post-fixpoint `live` sets.
pub fn coalesce_two_addr_moves<Wo: Oracle, X: Exts>(
    f: &FunArena<X64SelD<Wo, X>>,
    live: &ExecRadix<ExecLiveSet>,
) -> (moves: Vec<TwoAddrCoalesceMove>) with Alloc
    requires tree_entries_sorted(f.blocks.view())
    ensures true
{
    let blks = f.blocks.as_slice();
    let mut moves: Vec<TwoAddrCoalesceMove> = Vec::new();
    for bi in 0usize..blks.len() {
        let blk_id = blks[bi].0;
        let blk = &blks[bi].1;
        let param_base = u32::truncate(blk.params.len());

        // 1. Collect intra-block two-address `dst = dst op src` ties & fixed `rcx`/`rax:rdx` hints.
        let mut res_slot = param_base;
        for ai in 0usize..blk.body.len() {
            let res_count = u32::truncate(blk.body[ai].1.len());
            if let ExecInst::Op(sel_op, args) = &blk.body[ai].0 {
                let src0_live_after = match live.get(bi) {
                    Option::Some(ls) => match ls.inst_live_out.get(ai) {
                        Option::Some(lo) => match args.get(0usize) {
                            Option::Some(a0) => match opnd_slot_opt(param_base, a0) {
                                Option::Some(s0) => lo.test(s0),
                                Option::None => false,
                            },
                            Option::None => false,
                        },
                        Option::None => false,
                    },
                    Option::None => false,
                };
                match *sel_op {
                    X64SelOpX::TwoAddrAlu(_, _)
                    | X64SelOpX::AddTrap(_, _)
                    | X64SelOpX::SubTrap(_, _)
                    | X64SelOpX::Bswap(_)
                    | X64SelOpX::Crc32c(_) => {
                        if res_count > 0u32 && !src0_live_after {
                            if let Option::Some(a0) = args.get(0usize) {
                                if let Option::Some(src_slot) = opnd_slot_opt(param_base, a0) {
                                    moves.push(TwoAddrCoalesceMove {
                                        src_slot,
                                        dst_slot: res_slot,
                                        fixed_hint: Option::None,
                                        weight: 8u32,
                                    });
                                }
                            }
                        }
                    }
                    X64SelOpX::ImulTrap(sg, _) => {
                        if res_count > 0u32 {
                            let hint = match sg {
                                ExecSg::U => Option::Some(REG_RAX),
                                ExecSg::S => Option::None,
                            };
                            let w: u32 = match sg {
                                ExecSg::U => 15u32,
                                ExecSg::S => 8u32,
                            };
                            if !src0_live_after || hint.is_some() {
                                if let Option::Some(a0) = args.get(0usize) {
                                    if let Option::Some(src_slot) = opnd_slot_opt(param_base, a0) {
                                        moves.push(TwoAddrCoalesceMove {
                                            src_slot,
                                            dst_slot: res_slot,
                                            fixed_hint: hint,
                                            weight: w,
                                        });
                                    }
                                }
                            }
                        }
                    }
                    X64SelOpX::ShiftCl(_, _, _) => {
                        if res_count > 0u32 && !src0_live_after {
                            if let Option::Some(a0) = args.get(0usize) {
                                if let Option::Some(src_slot) = opnd_slot_opt(param_base, a0) {
                                    moves.push(TwoAddrCoalesceMove {
                                        src_slot,
                                        dst_slot: res_slot,
                                        fixed_hint: Option::None,
                                        weight: 8u32,
                                    });
                                }
                            }
                        }
                        if let Option::Some(a1) = args.get(1usize) {
                            if let Option::Some(cnt_slot) = opnd_slot_opt(param_base, a1) {
                                moves.push(TwoAddrCoalesceMove {
                                    src_slot: cnt_slot,
                                    dst_slot: cnt_slot,
                                    fixed_hint: Option::Some(REG_RCX),
                                    weight: 15u32,
                                });
                            }
                        }
                    }
                    X64SelOpX::CqoIdiv(_, _, is_rem) => {
                        if res_count > 0u32 {
                            let res_reg = if is_rem { REG_RDX } else { REG_RAX };
                            if let Option::Some(a0) = args.get(0usize) {
                                if let Option::Some(src_slot) = opnd_slot_opt(param_base, a0) {
                                    moves.push(TwoAddrCoalesceMove {
                                        src_slot,
                                        dst_slot: res_slot,
                                        fixed_hint: Option::Some(res_reg),
                                        weight: 15u32,
                                    });
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
            res_slot = res_slot.wrapping_add(res_count);
        }

        // 2. Collect non-interfering block-edge parameter moves.
        let mut edges: Vec<&ExecEdge<X64SelD<Wo, X>>> = Vec::new();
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
                if let Option::Some(src_slot) = opnd_slot_opt(param_base, &e.args[pi]) {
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
                            moves.push(TwoAddrCoalesceMove {
                                src_slot,
                                dst_slot,
                                fixed_hint: Option::None,
                                weight,
                            });
                        }
                    }
                }
            }
        }
    }

    // Prioritize fixed-register hints, loop back-edges, and two-address ties first (descending weight).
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

/// Extracts the companion `X64RaWitnessX` (callee-saved `rbx`/`rbp`/`r12-r15`, SysV call-site
/// live-across locations, and outgoing argument bytes) for a register-allocated `x64.phys` function.
pub fn build_ra_witness<Wo: Oracle, X: Exts>(
    fp: &FunArena<X64PhysD<Wo, X>>,
    sim_w: &ExecSimWitness,
    ifaces: &MachIfaces,
    caller_arg_bytes: u32,
) -> (ra_w: X64RaWitnessX) with Alloc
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

    let callee_regs: [u32; 6] = [REG_RBX, REG_RBP, REG_R12, REG_R13, REG_R14, REG_R15];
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
                                let pl = match sysv_arg_reg_exec(u32::truncate(oi)) {
                                    Option::Some(r) => ExecPlacement::Reg(r),
                                    Option::None => ExecPlacement::Frame(
                                        u32::truncate(oi - 6usize) * 8u32,
                                        8u32,
                                    ),
                                };
                                arg_locs.push(ExecLoc::new(u32::truncate(oi), pl));
                            }
                            let ret_n = match ifaces.get(*fid) {
                                Option::Some(mi) => mi.ret_arity,
                                Option::None => u32::truncate(blk.body[ai].1.len()),
                            };
                            let mut ret_locs: Vec<ExecLoc> = Vec::with_capacity(ret_n as usize);
                            for ri in 0u32..ret_n {
                                let pl = match sysv_ret_reg_exec(ri) {
                                    Option::Some(r) => ExecPlacement::Reg(r),
                                    Option::None => {
                                        ExecPlacement::Frame((ri - 2u32) * 8u32, 8u32)
                                    }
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
                    for ci in 0usize..6usize {
                        let r = callee_regs[ci];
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
        clobbered.set(REG_RBP);
    }

    let mut saved_mask = BitSet::empty();
    let mut restored_mask = BitSet::empty();
    let mut save_slots: Vec<(u32, u32)> = Vec::new();
    let mut save_off: u32 = 0u32;
    for ci in 0usize..6usize {
        let r = callee_regs[ci];
        if clobbered.test(r) {
            saved_mask.set(r);
            restored_mask.set(r);
            if save_off + 8u32 <= fp.spec.frame_bytes {
                save_slots.push((r, save_off));
                save_off = save_off.wrapping_add(8u32);
            }
        }
    }

    X64RaWitnessX {
        caller_arg_bytes,
        callee_save: X64CalleeSaveRecordX {
            clobbered_mask: clobbered,
            saved_mask,
            restored_mask,
            save_slots,
        },
        call_sites,
    }
}

/// Whether scratch register `r11` is clobbered by the 4 KiB stack-probe loop for `frame_bytes`.
pub open(pub) fn probe_clobbers_r11(frame_bytes: u32) -> (clobbers: bool)
    ensures clobbers <==> (frame_bytes > X64_PROBE_THRESHOLD_BYTES)
{
    let _ = REG_R11;
    frame_bytes > X64_PROBE_THRESHOLD_BYTES
}
