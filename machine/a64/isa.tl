//! AArch64 (A64) `pcb::Isa` implementation (`A64Isa`), decoder/lifter bindings, and
//! decode-and-compare predicates (`machine/a64/isa.tl`).
//!
//! Connects `A64PhysD<Wo, X>` (`machine/a64/dialect.tl`), `machine/lean/MirA64.lean`
//! (`Machine.A64Insn`, `Machine.a64DecodeWord`, `Machine.a64Decode`, `Machine.a64Lift`,
//! `Machine.a64Isa`, `Machine.a64_layout_sound`), and the normative A64 specification
//! (`tcb/spec/isa/a64::{decode, lift, conv}`).
//!
//! 100% ghost-only: zero executable items.

use crate::a64::dialect::{A64PhysD, A64PhysOp, A64PhysSt, a64_conv};
use crate::a64::rules::a64_sym_env;
use ir::dialect::DefaultOracle;
use lang::bool::bool;
use lang::ghost_num::{Int, Nat};
use lang::int::{u8, u32};
use lang::option::Option;
use lang::seq::Seq;
use lang::trap::TrapKind;
use pcb::blk::syntax::{Callee, Edge, Fun, Opnd};
use pcb::check::MachIface;
use pcb::corelang::ext::{EmptyExts, Exts};
use pcb::corelang::trace::Oracle;
use pcb::corelang::val::{Bin, Val, W};
use pcb::dialect::{FunId, Step};
use pcb::layout::isa::{ByteMap, Conv, Image, Isa, LayoutWitness, Rtl, TrapSiteEntry};
use pcb::sim::rule::SymEnv;
use pcb::tree::Tree;
use tcb::spec::isa::a64::conv as tcb_a64_conv_mod;
use tcb::spec::isa::a64::decode as tcb_a64_decode_mod;
use tcb::spec::isa::a64::lift as tcb_a64_lift_mod;
use tcb::spec::machine::rtl::Rtl as TcbRtl;
use tcb::spec::machine::state::Conv as TcbConv;

// ---- Bit-Field Sign-Extension & Unnested Kernel A64 Instruction AST (`MirA64.lean`) -----------------

/// Sign-extends a 19-bit two's-complement immediate (used by A64 `b.cond imm19`,
/// `Machine.signExtend19`).
#[kernel("Machine.signExtend19")]
pub ghost fn sign_extend19(u: Nat) -> Int;

/// Sign-extends a 26-bit two's-complement immediate (used by A64 `b` / `bl imm26`,
/// `Machine.signExtend26`).
#[kernel("Machine.signExtend26")]
pub ghost fn sign_extend26(u: Nat) -> Int;

/// Unnested kernel A64 instruction AST (`numNested == 0`, `Machine.A64Insn`, aligned with
/// `tcb/spec/isa/a64/decode.tl`).
#[kernel("Machine.A64Insn")]
pub ghost enum A64Insn {
    /// `nop` (`0xd503_201f`).
    Nop,
    /// `ret` (`0xd65f_03c0`).
    Ret,
    /// Supervisor call `svc #imm16`.
    Svc(Nat),
    /// Software breakpoint / hardware trap `brk #imm16`.
    Brk(Nat),
    /// Unconditional PC-relative branch `b rel_words`.
    B(Int),
    /// Direct PC-relative call `bl rel_words`.
    Bl(Int),
    /// Indirect register call `blr x_n`.
    Blr(Nat),
    /// Conditional PC-relative branch `b.cond rel_words`.
    BCond(Nat, Int),
    /// Immediate addition `add rd, rn, #imm12[, lsl #12]`.
    AddImm(W, Nat, Nat, Nat, bool),
    /// Flag-setting immediate addition `adds rd, rn, #imm12[, lsl #12]`.
    AddsImm(W, Nat, Nat, Nat, bool),
    /// Immediate subtraction `sub rd, rn, #imm12[, lsl #12]`.
    SubImm(W, Nat, Nat, Nat, bool),
    /// Flag-setting immediate subtraction `subs rd, rn, #imm12[, lsl #12]`.
    SubsImm(W, Nat, Nat, Nat, bool),
    /// Unsigned-offset load `ldr rt, [rn, #byte_off]`.
    LdrUoff(W, Nat, Nat, Nat),
    /// Unsigned-offset store `str rt, [rn, #byte_off]`.
    StrUoff(W, Nat, Nat, Nat),
    /// Register-register ALU operation `(w, op, rd, rn, rm)`.
    AluReg(W, Bin, Nat, Nat, Nat),
    /// Flag-setting register addition `adds rd, rn, rm`.
    AddsReg(W, Nat, Nat, Nat),
    /// Flag-setting register subtraction `subs rd, rn, rm`.
    SubsReg(W, Nat, Nat, Nat),
    /// Move wide immediate with zero `movz rd, #imm16, lsl #shift`.
    Movz(W, Nat, Nat, Nat),
    /// Extension / data-processing register instruction (`clz`, `rbit`, `crc32*`, `madd`, `bic`, ..).
    ExtWord(W, Nat, Nat, Nat, Nat),
}

// ---- Kernel Decoder, Lifter, and `layout_check` Comparators (`MirA64.lean`) ----------------------

/// 32-bit A64 machine-word decoder (`Machine.a64DecodeWord`, aligned with `tcb/spec/isa/a64/decode.tl`).
#[kernel("Machine.a64DecodeWord")]
pub ghost fn a64_decode_word(word: Nat) -> Option<A64Insn>;

/// Byte-map A64 instruction decoder reading 4 little-endian bytes at `off` (`Machine.a64Decode`).
#[kernel("Machine.a64Decode")]
pub ghost fn a64_decode(m: ByteMap, off: Nat) -> Option<(A64Insn, Nat)>;

/// Lifter from decoded `A64Insn` into `pcb::layout::isa::Rtl` (`Machine.a64Lift`).
#[kernel("Machine.a64Lift")]
pub ghost fn a64_lift(insn: A64Insn) -> Rtl;

/// Per-word physical-op comparator for `layout_check` (`Machine.a64IsInsn`).
#[kernel("Machine.a64IsInsn")]
pub ghost fn a64_is_insn(op: A64PhysOp, insn: A64Insn) -> bool;

/// Classifies in-block conditional trap ops (`A64PhysOp::TrapIf`, `Machine.a64IsTrapIf`).
#[kernel("Machine.a64IsTrapIf")]
pub ghost fn a64_is_trap_if(op: A64PhysOp) -> Option<(TrapKind, Option<Nat>)>;

/// Extracts relative out-of-line trap-stub byte offset from a decoded `b.cond` at `pc_off`
/// (`Machine.a64CondTrapTarget`).
#[kernel("Machine.a64CondTrapTarget")]
pub ghost fn a64_cond_trap_target(op: A64PhysOp, pc_off: Nat, insn: A64Insn) -> Option<Nat>;

/// Verifies a decoded out-of-line trap stub instruction (`brk #imm16`, `Machine.a64IsTrapInsn`).
#[kernel("Machine.a64IsTrapInsn")]
pub ghost fn a64_is_trap_insn(
    kind: TrapKind,
    imm16: Nat,
    abort_x0: Option<Nat>,
    insn: A64Insn,
) -> bool;

/// Verifies a decoded direct or extern call instruction (`bl` or `svc`, `Machine.a64IsCallInsn`).
#[kernel("Machine.a64IsCallInsn")]
pub ghost fn a64_is_call_insn(callee: Callee, pc_off: Nat, insn: A64Insn) -> bool;

/// Verifies a decoded indirect call instruction (`blr`, `Machine.a64IsCallIndInsn`).
#[kernel("Machine.a64IsCallIndInsn")]
pub ghost fn a64_is_call_ind_insn<Wo: Oracle, X: Exts>(
    fn_op: Opnd<A64PhysD<Wo, X>>,
    insn: A64Insn,
) -> bool;

/// Verifies a decoded unconditional branch (`b rel_words`) targeting `tgt_off` from `pc_off`
/// (`Machine.a64IsJumpInsn`).
#[kernel("Machine.a64IsJumpInsn")]
pub ghost fn a64_is_jump_insn<Wo: Oracle, X: Exts>(
    edge: Edge<A64PhysD<Wo, X>>,
    pc_off: Nat,
    tgt_off: Nat,
    insn: A64Insn,
) -> bool;

/// Verifies a decoded conditional branch (`b.cond rel_words`) targeting `true_off` from `pc_off`
/// (`Machine.a64IsCondBranchInsn`).
#[kernel("Machine.a64IsCondBranchInsn")]
pub ghost fn a64_is_cond_branch_insn<Wo: Oracle, X: Exts>(
    cond: Opnd<A64PhysD<Wo, X>>,
    t_edge: Edge<A64PhysD<Wo, X>>,
    pc_off: Nat,
    true_off: Nat,
    insn: A64Insn,
) -> bool;

/// Verifies a decoded switch dispatch head instruction (`Machine.a64IsSwitchInsn`).
#[kernel("Machine.a64IsSwitchInsn")]
pub ghost fn a64_is_switch_insn<Wo: Oracle, X: Exts>(
    scrut: Opnd<A64PhysD<Wo, X>>,
    pc_off: Nat,
    dflt_off: Nat,
    insn: A64Insn,
) -> bool;

/// Verifies a decoded tail-call instruction (`b`, `Machine.a64IsTailCallInsn`).
#[kernel("Machine.a64IsTailCallInsn")]
pub ghost fn a64_is_tail_call_insn(callee: Callee, pc_off: Nat, insn: A64Insn) -> bool;

/// Verifies a decoded return instruction (`ret`, `Machine.a64IsReturnInsn`).
#[kernel("Machine.a64IsReturnInsn")]
pub ghost fn a64_is_return_insn<Wo: Oracle, X: Exts>(
    rets: Seq<Opnd<A64PhysD<Wo, X>>>,
    insn: A64Insn,
) -> bool;

/// Decoded-byte execution semantics for normal A64 instructions (`Machine.a64ExecInsn`).
#[kernel("Machine.a64ExecInsn")]
pub ghost fn a64_exec_insn<X: Exts>(
    op: A64PhysOp,
    insn: A64Insn,
    args: Seq<Val>,
    st: A64PhysSt,
) -> Step<Val, A64PhysSt>;

/// Decoded-byte execution semantics for conditional traps (`b.cond` -> `brk #imm16`,
/// `Machine.a64ExecCondTrap`).
#[kernel("Machine.a64ExecCondTrap")]
pub ghost fn a64_exec_cond_trap<X: Exts>(
    op: A64PhysOp,
    br_insn: A64Insn,
    te: TrapSiteEntry,
    trap_insn: A64Insn,
    args: Seq<Val>,
    st: A64PhysSt,
) -> Step<Val, A64PhysSt>;

// ---- `A64Isa`: `pcb::layout::isa::Isa` Instance (`Machine.a64Isa`) ----------------------------------

/// AArch64 (A64) `pcb::layout::isa::Isa` witness connecting `A64PhysD<Wo, X>` to decoded
/// executable segment bytes, `a64_lift`, `a64_conv`, and out-of-line `brk #imm16` trap stubs
/// (`Machine.a64Isa`).
#[kernel("Machine.a64Isa")]
pub ghost struct A64Isa<Wo: Oracle = DefaultOracle, X: Exts = EmptyExts>;

impl<Wo: Oracle, X: Exts> Isa for A64Isa<Wo, X> {
    type Insn = A64Insn;
    type Phys = A64PhysD<Wo, X>;

    open(pub) fn sym_env() -> SymEnv {
        a64_sym_env()
    }

    open(pub) fn decode(m: ByteMap, at_off: Nat) -> Option<(A64Insn, Nat)> {
        a64_decode(m, at_off)
    }

    open(pub) fn lift(insn: A64Insn) -> Rtl {
        a64_lift(insn)
    }

    open(pub) fn conv() -> Conv {
        a64_conv()
    }

    open(pub) fn is(op: A64PhysOp, insn: A64Insn) -> bool {
        a64_is_insn(op, insn)
    }

    open(pub) fn is_trap_if(op: A64PhysOp) -> Option<(TrapKind, Option<Nat>)> {
        a64_is_trap_if(op)
    }

    open(pub) fn cond_trap_target(op: A64PhysOp, pc_off: Nat, insn: A64Insn) -> Option<Nat> {
        a64_cond_trap_target(op, pc_off, insn)
    }

    open(pub) fn is_trap_insn(
        kind: TrapKind,
        imm16: Nat,
        abort_x0: Option<Nat>,
        insn: A64Insn,
    ) -> bool {
        a64_is_trap_insn(kind, imm16, abort_x0, insn)
    }

    open(pub) fn is_call_insn(cal: Callee, pc_off: Nat, insn: A64Insn) -> bool {
        a64_is_call_insn(cal, pc_off, insn)
    }

    open(pub) fn is_call_ind_insn(fn_op: Opnd<A64PhysD<Wo, X>>, insn: A64Insn) -> bool {
        a64_is_call_ind_insn::<Wo, X>(fn_op, insn)
    }

    open(pub) fn can_fallthrough(_edge: Edge<A64PhysD<Wo, X>>) -> bool {
        true
    }

    open(pub) fn is_jump_insn(
        edge: Edge<A64PhysD<Wo, X>>,
        pc_off: Nat,
        tgt_off: Nat,
        insn: A64Insn,
    ) -> bool {
        a64_is_jump_insn::<Wo, X>(edge, pc_off, tgt_off, insn)
    }

    open(pub) fn is_cond_branch_insn(
        cond: Opnd<A64PhysD<Wo, X>>,
        t_edge: Edge<A64PhysD<Wo, X>>,
        pc_off: Nat,
        true_off: Nat,
        insn: A64Insn,
    ) -> bool {
        a64_is_cond_branch_insn::<Wo, X>(cond, t_edge, pc_off, true_off, insn)
    }

    open(pub) fn is_switch_insn(
        scrut: Opnd<A64PhysD<Wo, X>>,
        pc_off: Nat,
        dflt_off: Nat,
        insn: A64Insn,
    ) -> bool {
        a64_is_switch_insn::<Wo, X>(scrut, pc_off, dflt_off, insn)
    }

    open(pub) fn is_tail_call_insn(cal: Callee, pc_off: Nat, insn: A64Insn) -> bool {
        a64_is_tail_call_insn(cal, pc_off, insn)
    }

    open(pub) fn is_return_insn(rets: Seq<Opnd<A64PhysD<Wo, X>>>, insn: A64Insn) -> bool {
        a64_is_return_insn::<Wo, X>(rets, insn)
    }

    open(pub) fn exec_insn(
        op: A64PhysOp,
        insn: A64Insn,
        args: Seq<Val>,
        st: A64PhysSt,
    ) -> Step<Val, A64PhysSt> {
        a64_exec_insn::<X>(op, insn, args, st)
    }

    open(pub) fn exec_cond_trap(
        op: A64PhysOp,
        br_insn: A64Insn,
        te: TrapSiteEntry,
        trap_insn: A64Insn,
        args: Seq<Val>,
        st: A64PhysSt,
    ) -> Step<Val, A64PhysSt> {
        a64_exec_cond_trap::<X>(op, br_insn, te, trap_insn, args, st)
    }

    #[kernel("Machine.a64Decode_local")]
    law decode_local(m1: ByteMap, m2: ByteMap, shift: Nat, off: Nat, sz: Nat, insn: A64Insn);

    #[kernel("Machine.a64Isa")]
    law is_sound(op: A64PhysOp, insn: A64Insn, args: Seq<Val>, st: A64PhysSt);

    #[kernel("Machine.a64Isa")]
    law cond_trap_sound(
        op: A64PhysOp,
        kind: TrapKind,
        abort_x0: Option<Nat>,
        pc_off: Nat,
        stub_off: Nat,
        br_insn: A64Insn,
        trap_insn: A64Insn,
        te: TrapSiteEntry,
        args: Seq<Val>,
        st: A64PhysSt,
    );

    #[kernel("Machine.a64_layout_sound")]
    law layout_sound(
        fp: &Fun<A64PhysD<Wo, X>>,
        img: &Image,
        w: &LayoutWitness,
        fi: &MachIface,
        callees: &Tree<FunId, MachIface>,
        n: Nat,
    );
}

// ---- `tcb::spec::isa::a64::{decode, lift, conv}` Bridge Helpers ----------------------------------

/// Decodes one A64 instruction at byte offset `at` vithe normative decoder
/// `tcb::spec::isa::a64::decode::decode`.
pub open(pub) ghost fn tcb_a64_decode(
    code: Seq<u8>,
    at: Nat,
) -> (out: Option<(tcb_a64_decode_mod::A64Insn, Nat)>)
    ensures match out {
        Option::Some((_, len)) => len == 4 && at + 4 <= code.len(),
        Option::None => true,
    }
{
    tcb_a64_decode_mod::decode(code, at)
}

/// Decodes one 32-bit A64 word vithe normative word decoder
/// `tcb::spec::isa::a64::decode::decode_word`.
pub open(pub) ghost fn tcb_a64_decode_word(w: u32) -> Option<tcb_a64_decode_mod::A64Insn> {
    tcb_a64_decode_mod::decode_word(w)
}

/// Lifts a decoded A64 instruction into simultaneous-effect `Rtl` via
/// `tcb::spec::isa::a64::lift::lift`.
pub open(pub) ghost fn tcb_a64_lift(insn: tcb_a64_decode_mod::A64Insn) -> TcbRtl {
    tcb_a64_lift_mod::lift(insn)
}

/// Returns the normative AAPCS64 calling, stack, and Linux `svc #0` convention via
/// `tcb::spec::isa::a64::conv::conv`.
pub open(pub) ghost fn tcb_a64_conv() -> (c: TcbConv)
    ensures c.sp_align == 16 && !c.call_pushes_ret
{
    tcb_a64_conv_mod::conv()
}

/// Projects the structured `tcb::spec::isa::a64::decode::A64Insn` onto `A64Isa`'s unnested kernel
/// `Machine.A64Insn` (bridge tying `A64Isa` directly to `tcb::spec::isa::a64`).
pub open(pub) ghost fn project_tcb_a64_insn(insn: tcb_a64_decode_mod::A64Insn) -> Option<A64Insn> {
    match insn {
        tcb_a64_decode_mod::A64Insn::Nop => Option::Some(A64Insn::Nop),
        tcb_a64_decode_mod::A64Insn::Ret => Option::Some(A64Insn::Ret),
        tcb_a64_decode_mod::A64Insn::Svc { imm16 } => Option::Some(A64Insn::Svc(imm16 as Nat)),
        tcb_a64_decode_mod::A64Insn::Brk { imm16 } => Option::Some(A64Insn::Brk(imm16 as Nat)),
        tcb_a64_decode_mod::A64Insn::B { offset } => Option::Some(A64Insn::B(offset as Int)),
        tcb_a64_decode_mod::A64Insn::Bl { offset } => Option::Some(A64Insn::Bl(offset as Int)),
        tcb_a64_decode_mod::A64Insn::Blr { rn } => Option::Some(A64Insn::Blr(rn as Nat)),
        tcb_a64_decode_mod::A64Insn::BCond { cond, offset } => {
            Option::Some(A64Insn::BCond(cond as Nat, offset as Int))
        }
        _ => Option::None,
    }
}

/// Decode-agreement specification connecting `tcb::spec::isa::a64::decode::decode_word` to
/// `A64Isa`'s kernel decoder `a64_decode_word` on every supported instruction word `w`.
pub open(pub) ghost fn a64_tcb_decode_agrees(w: u32) -> Prop {
    match tcb_a64_decode_word(w) {
        Option::Some(tcb_i) => match project_tcb_a64_insn(tcb_i) {
            Option::Some(k_i) => a64_decode_word(w as Nat) == Option::Some(k_i),
            Option::None => true,
        },
        Option::None => a64_decode_word(w as Nat) == Option::None,
    }
}
