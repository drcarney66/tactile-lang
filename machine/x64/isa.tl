//! x86-64 `pcb::Isa` implementation (`X64Isa`), decoder/lifter/convention integration, and
//! decode-and-compare predicates (`machine/x64/isa.tl`).
//!
//! Connects `X64PhysD<Wo, X>` (`machine/x64/dialect.tl`) directly to the normative x86-64
//! specification (`tcb::spec::isa::x64::{decode, lift, conv}`) and implements `pcb::layout::isa::Isa`
//! for variable-length (`1..=15`-byte) x86-64 code decoding, `ud2` out-of-line trap stubs, and
//! `layout_check::<X64Isa>` verification.
//!
//! 100% ghost-only: zero executable items.

use crate::x64::dialect::{
    X64PhysD, X64PhysOp, X64PhysSt, X64SelOp, x64_conv, x64_phys_step_op,
};
use crate::x64::rules::x64_sym_env;
use ir::dialect::DefaultOracle;
use lang::bool::bool;
use lang::ghost_num::{Int, Nat};
use lang::int::u8;
use lang::option::Option;
use lang::seq::Seq;
use lang::trap::TrapKind;
use pcb::blk::syntax::{Callee, Edge, Opnd};
use pcb::corelang::ext::{EmptyExts, Exts};
use pcb::corelang::trace::Oracle;
use pcb::corelang::val::{Bin, Sg, Val, W};
use pcb::dialect::Step;
use pcb::layout::isa::{ByteMap, Conv, Isa, Rtl, RtlOp, TrapSiteEntry};
use pcb::layout::layout::layout_sound as pcb_layout_sound;
use pcb::sim::rule::SymEnv;
use tcb::spec::isa::x64::conv as tcb_x64_conv_mod;
use tcb::spec::isa::x64::decode as tcb_x64_decode_mod;
use tcb::spec::isa::x64::decode::{
    X64Alu, X64CntOp, X64Insn, X64Kind, X64Opnd, X64Shift,
};
use tcb::spec::isa::x64::lift as tcb_x64_lift_mod;
use tcb::spec::machine::rtl::Rtl as TcbRtl;
use tcb::spec::machine::state::Conv as TcbConv;
use tcb::spec::machine::word::{Size, w_signed_int, word_nat};

// ---- Variable-Length `ByteMap` Decoding Over `tcb::spec::isa::x64::decode` -----------------------

/// Maximum architectural byte length of one x86-64 instruction (`15`).
pub ghost const X64_MAX_INSN_BYTES: Nat = 15;

/// Reads up to `rem` contiguous bytes from `ByteMap` starting at `off`, stopping at the first
/// unmapped byte (`Option::None`).
pub open(pub) ghost fn byte_map_read_window(m: ByteMap, off: Nat, rem: Nat) -> (bs: Seq<u8>)
    ensures bs.len() <= rem
    decreases rem
{
    if rem == 0 {
        Seq::empty()
    } else {
        match m.get(off) {
            Option::Some(b) => Seq::cons(b, byte_map_read_window(m, off + 1, (rem - 1) as Nat)),
            Option::None => Seq::empty(),
        }
    }
}

/// Decodes one variable-length (`1..=15` bytes) x86-64 instruction at byte offset `off` inside
/// `ByteMap` by reading a 15-byte window and delegating directly to `tcb::spec::isa::x64::decode::decode`.
pub open(pub) ghost fn x64_decode(m: ByteMap, off: Nat) -> (out: Option<(X64Insn, Nat)>)
    ensures match out {
        Option::Some((insn, len)) => 1 <= len && len <= X64_MAX_INSN_BYTES && (insn.len as Nat) == len,
        Option::None => true,
    }
{
    let win = byte_map_read_window(m, off, X64_MAX_INSN_BYTES);
    tcb_x64_decode_mod::decode(win, 0)
}

/// Converts `Size` to `pcb::corelang::val::W`.
pub open(pub) ghost fn size_to_w(sz: Size) -> W {
    match sz {
        Size::B8 => W::W8,
        Size::B16 => W::W16,
        Size::B32 => W::W32,
        Size::B64 => W::W64,
    }
}

/// Maps a `X64Alu` operator to `pcb::corelang::val::Bin` where applicable.
pub open(pub) ghost fn x64_alu_to_bin(op: X64Alu) -> Option<Bin> {
    match op {
        X64Alu::Add => Option::Some(Bin::Add),
        X64Alu::Sub => Option::Some(Bin::Sub),
        X64Alu::And => Option::Some(Bin::And),
        X64Alu::Or => Option::Some(Bin::Or),
        X64Alu::Xor => Option::Some(Bin::Xor),
        _ => Option::None,
    }
}

/// Lifts a decoded `X64Insn` into `pcb::layout::isa::Rtl` (`Seq<RtlOp>`) for `Isa::lift`.
pub open(pub) ghost fn x64_lift(insn: X64Insn) -> Rtl {
    match insn.kind {
        X64Kind::Nop => Seq::empty(),
        X64Kind::Ret => Seq::singleton(RtlOp::Ret),
        X64Kind::Syscall => Seq::singleton(RtlOp::Svc(0)),
        X64Kind::Ud2 => Seq::singleton(RtlOp::Trap(0)),
        X64Kind::CallRel(rel) => Seq::singleton(RtlOp::CallRel(w_signed_int(Size::B64, rel))),
        X64Kind::CallInd(X64Opnd::Reg(r)) => Seq::singleton(RtlOp::CallReg(r)),
        X64Kind::JmpRel(rel) => Seq::singleton(RtlOp::Branch(w_signed_int(Size::B64, rel))),
        X64Kind::Jcc { cc, rel } => {
            Seq::singleton(RtlOp::CondBranch(cc as Nat, w_signed_int(Size::B64, rel)))
        }
        X64Kind::Mov { sz, dst, src } => match (dst, src) {
            (X64Opnd::Reg(rd), X64Opnd::Reg(rs)) => Seq::singleton(RtlOp::MovReg(rd, rs)),
            (X64Opnd::Reg(rd), X64Opnd::Imm(w)) => {
                Seq::singleton(RtlOp::MovImm(rd, size_to_w(sz), word_nat(w)))
            }
            (X64Opnd::Reg(rd), X64Opnd::Mem(addr)) => match (addr.base, addr.index, addr.rip_rel) {
                (Option::Some(base), Option::None, false) => Seq::singleton(RtlOp::Load(
                    size_to_w(sz),
                    rd,
                    base,
                    w_signed_int(Size::B64, addr.disp),
                )),
                _ => Seq::empty(),
            },
            (X64Opnd::Mem(addr), X64Opnd::Reg(rs)) => match (addr.base, addr.index, addr.rip_rel) {
                (Option::Some(base), Option::None, false) => Seq::singleton(RtlOp::Store(
                    size_to_w(sz),
                    base,
                    rs,
                    w_signed_int(Size::B64, addr.disp),
                )),
                _ => Seq::empty(),
            },
            _ => Seq::empty(),
        },
        X64Kind::Alu { op, sz, dst, src } => match (x64_alu_to_bin(op), dst, src) {
            (Option::Some(b), X64Opnd::Reg(rd), X64Opnd::Reg(rs)) => {
                Seq::singleton(RtlOp::BinOp(b, size_to_w(sz), rd, rd, rs))
            }
            _ => Seq::empty(),
        },
        X64Kind::Imul2 { sz, dst, src } => match src {
            X64Opnd::Reg(rs) => Seq::singleton(RtlOp::BinOp(Bin::Mul, size_to_w(sz), dst, dst, rs)),
            _ => Seq::empty(),
        },
        _ => Seq::empty(),
    }
}

// ---- `layout_check` Comparators & Decoded Step Semantics -----------------------------------------

/// Computes the resolved relative target byte offset `pc_off + insn_len + rel_signed` when non-negative.
pub open(pub) ghost fn x64_rel_target(pc_off: Nat, insn_len: Nat, rel_signed: Int) -> Option<Nat> {
    let tgt = ((pc_off + insn_len) as Int) + rel_signed;
    if tgt < 0 {
        Option::None
    } else {
        Option::Some(tgt as Nat)
    }
}

/// Per-instruction physical-op comparator for `layout_check`.
pub open(pub) ghost fn x64_is_insn(op: X64PhysOp, insn: X64Insn) -> bool {
    match op {
        X64PhysOp::Sel(sop) => match sop {
            X64SelOp::TwoAddrAlu(b, w) => match insn.kind {
                X64Kind::Alu { op: alu, sz, .. } => {
                    size_to_w(sz) == w && x64_alu_to_bin(alu) == Option::Some(b)
                }
                X64Kind::Imul2 { sz, .. } => b == Bin::Mul && size_to_w(sz) == w,
                _ => false,
            },
            X64SelOp::AddTrap(_, w) => match insn.kind {
                X64Kind::Alu { op: X64Alu::Add, sz, .. } => size_to_w(sz) == w,
                _ => false,
            },
            X64SelOp::SubTrap(_, w) => match insn.kind {
                X64Kind::Alu { op: X64Alu::Sub, sz, .. } => size_to_w(sz) == w,
                _ => false,
            },
            X64SelOp::ImulTrap(_, w) => match insn.kind {
                X64Kind::Imul2 { sz, .. } | X64Kind::Mul1 { sz, .. } => size_to_w(sz) == w,
                _ => false,
            },
            X64SelOp::CqoIdiv(sg, w, _) => match insn.kind {
                X64Kind::Div1 { signed, sz, .. } => {
                    size_to_w(sz) == w && signed == sg.beq(Sg::S)
                }
                X64Kind::CqoCdq(sz) => sg == Sg::S && size_to_w(sz) == w,
                _ => false,
            },
            X64SelOp::ShiftCl(b, sg, w) => match insn.kind {
                X64Kind::Shift { op: sop_x, sz, count: X64Opnd::Reg(r), .. } => {
                    size_to_w(sz) == w
                        && r == tcb_x64_conv_mod::X64_RCX
                        && match (b, sg, sop_x) {
                            (Bin::Shl, _, X64Shift::Shl) => true,
                            (Bin::Shr, Sg::U, X64Shift::Shr) => true,
                            (Bin::Shr, Sg::S, X64Shift::Sar) => true,
                            _ => false,
                        }
                }
                _ => false,
            },
            X64SelOp::LeaAddr => match insn.kind {
                X64Kind::Lea { .. } => true,
                _ => false,
            },
            X64SelOp::Lzcnt(w) => match insn.kind {
                X64Kind::UnaryCnt { op: X64CntOp::Lzcnt, sz, .. } => size_to_w(sz) == w,
                _ => false,
            },
            X64SelOp::Tzcnt(w) => match insn.kind {
                X64Kind::UnaryCnt { op: X64CntOp::Tzcnt, sz, .. } => size_to_w(sz) == w,
                _ => false,
            },
            X64SelOp::Popcnt(w) => match insn.kind {
                X64Kind::UnaryCnt { op: X64CntOp::Popcnt, sz, .. } => size_to_w(sz) == w,
                _ => false,
            },
            X64SelOp::Bswap(w) => match insn.kind {
                X64Kind::Bswap { sz, .. } => size_to_w(sz) == w,
                _ => false,
            },
            X64SelOp::Crc32c(w) => match insn.kind {
                X64Kind::Crc32 { src_sz, .. } => size_to_w(src_sz) == w,
                _ => false,
            },
            X64SelOp::Mir(_) => match insn.kind {
                X64Kind::Ud2 => false,
                _ => true,
            },
        },
        X64PhysOp::MovLoadPhys(w, base_reg, off) => match insn.kind {
            X64Kind::Mov {
                sz,
                dst: X64Opnd::Reg(_),
                src: X64Opnd::Mem(addr),
            } => {
                size_to_w(sz) == w
                    && addr.base == Option::Some(base_reg)
                    && addr.index == Option::None
                    && !addr.rip_rel
                    && w_signed_int(Size::B64, addr.disp) == off
            }
            _ => false,
        },
        X64PhysOp::MovStorePhys(w, base_reg, off) => match insn.kind {
            X64Kind::Mov {
                sz,
                dst: X64Opnd::Mem(addr),
                src: X64Opnd::Reg(_),
            } => {
                size_to_w(sz) == w
                    && addr.base == Option::Some(base_reg)
                    && addr.index == Option::None
                    && !addr.rip_rel
                    && w_signed_int(Size::B64, addr.disp) == off
            }
            _ => false,
        },
        X64PhysOp::TrapIf(_, _) => false,
        X64PhysOp::ProbeTouch(_) => match insn.kind {
            X64Kind::Alu {
                op: X64Alu::Or,
                sz: Size::B64,
                dst: X64Opnd::Mem(addr),
                src: X64Opnd::Imm(imm),
            } => {
                addr.base == Option::Some(tcb_x64_conv_mod::X64_RSP)
                    && addr.index == Option::None
                    && !addr.rip_rel
                    && w_signed_int(Size::B64, addr.disp) == 0
                    && word_nat(imm) == 0
            }
            _ => false,
        },
    }
}

/// Classifies in-block conditional trap ops (`X64PhysOp::TrapIf`).
pub open(pub) ghost fn x64_is_trap_if(op: X64PhysOp) -> Option<(TrapKind, Option<Nat>)> {
    match op {
        X64PhysOp::TrapIf(kind, abort_code) => Option::Some((kind, abort_code)),
        _ => Option::None,
    }
}

/// Extracts relative out-of-line `ud2` trap-stub byte offset from a decoded `jcc` (`jo`/`jb`/`je`/..)
/// at `pc_off`.
pub open(pub) ghost fn x64_cond_trap_target(
    op: X64PhysOp,
    pc_off: Nat,
    insn: X64Insn,
) -> Option<Nat> {
    match op {
        X64PhysOp::TrapIf(_, _) => match insn.kind {
            X64Kind::Jcc { rel, .. } => {
                x64_rel_target(pc_off, insn.len as Nat, w_signed_int(Size::B64, rel))
            }
            _ => Option::None,
        },
        _ => Option::None,
    }
}

/// Verifies a decoded out-of-line trap stub instruction (`X64Kind::Ud2` with `imm16 == 0`).
pub open(pub) ghost fn x64_is_trap_insn(
    _kind: TrapKind,
    imm16: Nat,
    _abort_x0: Option<Nat>,
    insn: X64Insn,
) -> bool {
    imm16 == 0
        && match insn.kind {
            X64Kind::Ud2 => true,
            _ => false,
        }
}

/// Verifies a decoded direct or extern call instruction (`call rel32` or `syscall`).
pub open(pub) ghost fn x64_is_call_insn(callee: Callee, _pc_off: Nat, insn: X64Insn) -> bool {
    match (callee, insn.kind) {
        (Callee::Direct(_), X64Kind::CallRel(_)) => true,
        (Callee::Extern(_), X64Kind::CallRel(_)) | (Callee::Extern(_), X64Kind::Syscall) => true,
        _ => false,
    }
}

/// Verifies a decoded indirect call instruction (`call r/m64`).
pub open(pub) ghost fn x64_is_call_ind_insn<Wo: Oracle, X: Exts>(
    _fn_op: Opnd<X64PhysD<Wo, X>>,
    insn: X64Insn,
) -> bool {
    match insn.kind {
        X64Kind::CallInd(_) => true,
        _ => false,
    }
}

/// Verifies a decoded unconditional branch (`jmp rel8/rel32`) targeting `tgt_off` from `pc_off`.
pub open(pub) ghost fn x64_is_jump_insn<Wo: Oracle, X: Exts>(
    _edge: Edge<X64PhysD<Wo, X>>,
    pc_off: Nat,
    tgt_off: Nat,
    insn: X64Insn,
) -> bool {
    match insn.kind {
        X64Kind::JmpRel(rel) => {
            x64_rel_target(pc_off, insn.len as Nat, w_signed_int(Size::B64, rel))
                == Option::Some(tgt_off)
        }
        _ => false,
    }
}

/// Verifies a decoded conditional branch (`jcc rel8/rel32`) targeting `true_off` from `pc_off`.
pub open(pub) ghost fn x64_is_cond_branch_insn<Wo: Oracle, X: Exts>(
    _cond: Opnd<X64PhysD<Wo, X>>,
    _t_edge: Edge<X64PhysD<Wo, X>>,
    pc_off: Nat,
    true_off: Nat,
    insn: X64Insn,
) -> bool {
    match insn.kind {
        X64Kind::Jcc { rel, .. } => {
            x64_rel_target(pc_off, insn.len as Nat, w_signed_int(Size::B64, rel))
                == Option::Some(true_off)
        }
        _ => false,
    }
}

/// Verifies a decoded switch dispatch instruction (`jmp r/m64` jump-table or default `jmp rel32`).
pub open(pub) ghost fn x64_is_switch_insn<Wo: Oracle, X: Exts>(
    _scrut: Opnd<X64PhysD<Wo, X>>,
    pc_off: Nat,
    dflt_off: Nat,
    insn: X64Insn,
) -> bool {
    match insn.kind {
        X64Kind::JmpInd(_) => true,
        X64Kind::JmpRel(rel) => {
            x64_rel_target(pc_off, insn.len as Nat, w_signed_int(Size::B64, rel))
                == Option::Some(dflt_off)
        }
        _ => false,
    }
}

/// Verifies a decoded tail-call instruction (`jmp rel32` or `jmp r/m64`).
pub open(pub) ghost fn x64_is_tail_call_insn(
    _callee: Callee,
    _pc_off: Nat,
    insn: X64Insn,
) -> bool {
    match insn.kind {
        X64Kind::JmpRel(_) | X64Kind::JmpInd(_) => true,
        _ => false,
    }
}

/// Verifies a decoded return instruction (`ret`).
pub open(pub) ghost fn x64_is_return_insn<Wo: Oracle, X: Exts>(
    _rets: Seq<Opnd<X64PhysD<Wo, X>>>,
    insn: X64Insn,
) -> bool {
    match insn.kind {
        X64Kind::Ret => true,
        _ => false,
    }
}

/// Decoded-byte execution semantics for normal x86-64 instructions.
pub open(pub) ghost fn x64_exec_insn<X: Exts>(
    op: X64PhysOp,
    insn: X64Insn,
    args: Seq<Val>,
    st: X64PhysSt,
) -> Step<Val, X64PhysSt> {
    if x64_is_trap_if(op).is_none() && x64_is_insn(op, insn) {
        x64_phys_step_op::<X>(op, args, st)
    } else {
        Step::Stuck
    }
}

/// Decoded-byte execution semantics for conditional traps (`jcc` -> out-of-line `ud2`).
pub open(pub) ghost fn x64_exec_cond_trap<X: Exts>(
    op: X64PhysOp,
    br_insn: X64Insn,
    te: TrapSiteEntry,
    trap_insn: X64Insn,
    args: Seq<Val>,
    st: X64PhysSt,
) -> Step<Val, X64PhysSt> {
    match x64_is_trap_if(op) {
        Option::Some((kind, abort_x0)) => {
            let br_ok = match br_insn.kind {
                X64Kind::Jcc { .. } => true,
                _ => false,
            };
            if br_ok
                && x64_is_trap_insn(te.kind, te.imm16, te.abort_x0, trap_insn)
                && te.kind == kind
                && te.abort_x0 == abort_x0
            {
                x64_phys_step_op::<X>(op, args, st)
            } else {
                Step::Stuck
            }
        }
        Option::None => Step::Stuck,
    }
}

// ---- `X64Isa`: `pcb::layout::isa::Isa` Instance -----------------------------------------------------

/// x86-64 `pcb::layout::isa::Isa` witness connecting `X64PhysD<Wo, X>` to variable-length decoded
/// executable segment bytes via `tcb::spec::isa::x64::{decode, lift, conv}`, SysV ABI, and
/// out-of-line `ud2` trap stubs.
pub ghost struct X64Isa<Wo: Oracle = DefaultOracle, X: Exts = EmptyExts>;

impl<Wo: Oracle, X: Exts> Isa for X64Isa<Wo, X> {
    type Insn = X64Insn;
    type Phys = X64PhysD<Wo, X>;

    open(pub) fn sym_env() -> SymEnv {
        x64_sym_env()
    }

    open(pub) fn decode(m: ByteMap, at_off: Nat) -> Option<(X64Insn, Nat)> {
        x64_decode(m, at_off)
    }

    open(pub) fn lift(insn: X64Insn) -> Rtl {
        x64_lift(insn)
    }

    open(pub) fn conv() -> Conv {
        x64_conv()
    }

    open(pub) fn is(op: X64PhysOp, insn: X64Insn) -> bool {
        x64_is_insn(op, insn)
    }

    open(pub) fn is_trap_if(op: X64PhysOp) -> Option<(TrapKind, Option<Nat>)> {
        x64_is_trap_if(op)
    }

    open(pub) fn cond_trap_target(op: X64PhysOp, pc_off: Nat, insn: X64Insn) -> Option<Nat> {
        x64_cond_trap_target(op, pc_off, insn)
    }

    open(pub) fn is_trap_insn(
        kind: TrapKind,
        imm16: Nat,
        abort_x0: Option<Nat>,
        insn: X64Insn,
    ) -> bool {
        x64_is_trap_insn(kind, imm16, abort_x0, insn)
    }

    open(pub) fn is_call_insn(cal: Callee, pc_off: Nat, insn: X64Insn) -> bool {
        x64_is_call_insn(cal, pc_off, insn)
    }

    open(pub) fn is_call_ind_insn(fn_op: Opnd<X64PhysD<Wo, X>>, insn: X64Insn) -> bool {
        x64_is_call_ind_insn::<Wo, X>(fn_op, insn)
    }

    open(pub) fn can_fallthrough(_edge: Edge<X64PhysD<Wo, X>>) -> bool {
        true
    }

    open(pub) fn is_jump_insn(
        edge: Edge<X64PhysD<Wo, X>>,
        pc_off: Nat,
        tgt_off: Nat,
        insn: X64Insn,
    ) -> bool {
        x64_is_jump_insn::<Wo, X>(edge, pc_off, tgt_off, insn)
    }

    open(pub) fn is_cond_branch_insn(
        cond: Opnd<X64PhysD<Wo, X>>,
        t_edge: Edge<X64PhysD<Wo, X>>,
        pc_off: Nat,
        true_off: Nat,
        insn: X64Insn,
    ) -> bool {
        x64_is_cond_branch_insn::<Wo, X>(cond, t_edge, pc_off, true_off, insn)
    }

    open(pub) fn is_switch_insn(
        scrut: Opnd<X64PhysD<Wo, X>>,
        pc_off: Nat,
        dflt_off: Nat,
        insn: X64Insn,
    ) -> bool {
        x64_is_switch_insn::<Wo, X>(scrut, pc_off, dflt_off, insn)
    }

    open(pub) fn is_tail_call_insn(cal: Callee, pc_off: Nat, insn: X64Insn) -> bool {
        x64_is_tail_call_insn(cal, pc_off, insn)
    }

    open(pub) fn is_return_insn(rets: Seq<Opnd<X64PhysD<Wo, X>>>, insn: X64Insn) -> bool {
        x64_is_return_insn::<Wo, X>(rets, insn)
    }

    open(pub) fn exec_insn(
        op: X64PhysOp,
        insn: X64Insn,
        args: Seq<Val>,
        st: X64PhysSt,
    ) -> Step<Val, X64PhysSt> {
        x64_exec_insn::<X>(op, insn, args, st)
    }

    open(pub) fn exec_cond_trap(
        op: X64PhysOp,
        br_insn: X64Insn,
        te: TrapSiteEntry,
        trap_insn: X64Insn,
        args: Seq<Val>,
        st: X64PhysSt,
    ) -> Step<Val, X64PhysSt> {
        x64_exec_cond_trap::<X>(op, br_insn, te, trap_insn, args, st)
    }

    law decode_local(m1, m2, shift, off, sz, insn)
        by crush([x64_decode, byte_map_read_window, tcb_x64_decode_mod::decode]);

    law is_sound(op, insn, args, st) by crush([x64_exec_insn]);

    law cond_trap_sound(op, kind, abort_x0, pc_off, stub_off, br_insn, trap_insn, te, args, st)
        by crush([x64_exec_cond_trap, x64_cond_trap_target, x64_is_trap_if, x64_is_trap_insn]);

    law layout_sound(fp, img, w, fi, callees, n)
        by crush([
            pcb_layout_sound::<X64Isa<Wo, X>>,
            X64Isa::<Wo, X>::decode_local,
            X64Isa::<Wo, X>::is_sound,
            X64Isa::<Wo, X>::cond_trap_sound,
        ]);
}

// ---- `tcb::spec::isa::x64::{decode, lift, conv}` Bridge Helpers ----------------------------------

/// Decodes one variable-length x86-64 instruction (`1..=15` bytes) at byte offset `at` vithe
/// normative decoder `tcb::spec::isa::x64::decode::decode`.
pub open(pub) ghost fn tcb_x64_decode(
    code: Seq<u8>,
    at: Nat,
) -> (out: Option<(X64Insn, Nat)>)
    ensures match out {
        Option::Some((insn, len)) => 1 <= len && len <= 15 && (insn.len as Nat) == len && at + len <= code.len(),
        Option::None => true,
    }
{
    tcb_x64_decode_mod::decode(code, at)
}

/// Lifts a decoded `X64Insn` into simultaneous-effect `Rtl` via `tcb::spec::isa::x64::lift::lift`.
pub open(pub) ghost fn tcb_x64_lift(insn: X64Insn) -> TcbRtl {
    tcb_x64_lift_mod::lift(insn)
}

/// Returns the normative System V AMD64 calling, stack, trap, and Linux `syscall` convention via
/// `tcb::spec::isa::x64::conv::conv`.
pub open(pub) ghost fn tcb_x64_conv() -> (c: TcbConv)
    ensures c.sp_align == 16 && c.call_pushes_ret && c.red_zone == 128
{
    tcb_x64_conv_mod::conv()
}
