//! Total x86-64 instruction lifter into simultaneous-effect `Rtl` (`tcb/spec/isa/x64/lift.tl`).

use crate::spec::isa::x64::conv::{X64_CF, X64_OF, X64_PF, X64_RAX, X64_RBP, X64_RDI, X64_RDX, X64_RIP, X64_RSP, X64_SF, X64_TSC, X64_ZF};
use crate::spec::isa::x64::decode::{X64Addr, X64Alu, X64CntOp, X64Insn, X64Kind, X64Opnd, X64Shift};
use crate::spec::machine::rtl::{BinOp, CallInfo, Eff, Exp, Rtl, UnOp, WideDivPart, exp_bin, exp_get, exp_imm, exp_ite, exp_read, exp_un, exp_wdiv, rtl_call, rtl_normal, rtl_svc, rtl_trap};
use crate::spec::machine::state::Reg;
use crate::spec::machine::word::{Size, w_bits, w_mask_nat, w_zero, word};

/// Writes `val` to x86-64 GPR `r` at width `sz` (`MergeLow`: preserves upper bits on `B8`/`B16`, zeroes upper 32 on `B32`).
pub open(pub) ghost fn write_reg(sz: Size, r: Reg, val: Exp) -> (e: Eff) ensures (match e { Eff::Set(q, _) => q == r, _ => false }) { Eff::Set(r, exp_bin(BinOp::MergeLow, sz, exp_get(r), val)) }
/// Evaluates effective memory address `a` relative to `next_rip`.
pub open(pub) ghost fn eval_addr(a: &X64Addr, next_rip: Exp) -> (e: Exp) ensures e.depth >= 1 {
    if a.rip_rel { exp_bin(BinOp::Add, Size::B64, next_rip, exp_imm(a.disp)) } else {
        let (base_e, idx_e) = (match a.base { Some(b) => exp_get(b), None => exp_imm(w_zero()) }, match a.index { Some(ix) => if a.scale == 0u8 { exp_get(ix) } else { exp_bin(BinOp::Shl, Size::B64, exp_get(ix), exp_imm(word(a.scale as Nat))) }, None => exp_imm(w_zero()) });
        exp_bin(BinOp::Add, Size::B64, exp_bin(BinOp::Add, Size::B64, base_e, idx_e), exp_imm(a.disp))
    }
}
/// Reads `sz`-wide operand `op` as an `Exp`.
pub open(pub) ghost fn read_opnd(sz: Size, op: &X64Opnd, next_rip: Exp) -> (e: Exp) ensures e.depth >= 1 { match op { X64Opnd::Reg(r) => exp_un(UnOp::Zext, sz, exp_get(*r)), X64Opnd::Mem(a) => exp_read(sz, eval_addr(a, next_rip)), X64Opnd::Imm(w) => exp_un(UnOp::Zext, sz, exp_imm(*w)) } }
/// Writes `val` at width `sz` into destination operand `op` (`Eff::Fault` if `Imm`).
pub open(pub) ghost fn write_opnd(sz: Size, op: &X64Opnd, val: Exp, next_rip: Exp) -> (e: Eff) ensures (match op { X64Opnd::Imm(_) => e == Eff::Fault, _ => true }) { match op { X64Opnd::Reg(r) => write_reg(sz, *r, val), X64Opnd::Mem(a) => Eff::Write(sz, eval_addr(a, next_rip), val), X64Opnd::Imm(_) => Eff::Fault } }
/// Evaluates an x86-64 4-bit condition code (`0..=15`) as a boolean `0`/`1` `Exp` over `RFLAGS`.
pub open(pub) ghost fn x64_cond(cc: u8) -> (e: Exp) ensures cc == 4u8 ==> e == exp_bin(BinOp::CmpNe, Size::B64, exp_get(X64_ZF), exp_imm(w_zero())) {
    let z0 = exp_imm(w_zero());
    let (cf, zf, sf, of, pf, bc) = (exp_bin(BinOp::CmpNe, Size::B64, exp_get(X64_CF), z0), exp_bin(BinOp::CmpNe, Size::B64, exp_get(X64_ZF), z0), exp_bin(BinOp::CmpNe, Size::B64, exp_get(X64_SF), z0), exp_bin(BinOp::CmpNe, Size::B64, exp_get(X64_OF), z0), exp_bin(BinOp::CmpNe, Size::B64, exp_get(X64_PF), z0), (cc >> 1u32) & 7u8);
    let pos = if bc == 0u8 { of } else if bc == 1u8 { cf } else if bc == 2u8 { zf } else if bc == 3u8 { exp_bin(BinOp::Or, Size::B64, cf, zf) } else if bc == 4u8 { sf } else if bc == 5u8 { pf } else if bc == 6u8 { exp_bin(BinOp::CmpNe, Size::B64, sf, of) } else { exp_bin(BinOp::Or, Size::B64, zf, exp_bin(BinOp::CmpNe, Size::B64, sf, of)) };
    if (cc & 1u8) == 1u8 { exp_bin(BinOp::Xor, Size::B64, pos, exp_imm(word(1))) } else { pos }
}
/// Updates `CF`, `ZF`, `SF`, `OF`, and `PF` from an `sz`-wide result `res`.
pub open(pub) ghost fn zsp_flags(sz: Size, res: Exp, cf: Exp, of: Exp) -> (es: Seq<Eff>) ensures es.len() == 5 { Seq::from([Eff::Set(X64_CF, cf), Eff::Set(X64_ZF, exp_un(UnOp::IsZero, sz, res)), Eff::Set(X64_SF, exp_un(UnOp::SignBit, sz, res)), Eff::Set(X64_OF, of), Eff::Set(X64_PF, exp_un(UnOp::Parity8, Size::B8, res))]) }
/// Lifts primary x86-64 ALU operations (`add`, `or`, `adc`, `sbb`, `and`, `sub`, `xor`, `cmp`).
pub open(pub) ghost fn lift_alu(op: X64Alu, sz: Size, dst: &X64Opnd, src: &X64Opnd, nrip: Exp) -> (es: Seq<Eff>) ensures es.len() >= 6 {
    let (a, b, cf_in) = (read_opnd(sz, dst, nrip), read_opnd(sz, src, nrip), exp_bin(BinOp::And, Size::B64, exp_get(X64_CF), exp_imm(word(1))));
    let (res, cf, of, store) = match op {
        X64Alu::Add => (exp_bin(BinOp::Add, sz, a, b), exp_bin(BinOp::AddCarry, sz, a, b), exp_bin(BinOp::AddOverflow, sz, a, b), true),
        X64Alu::Sub => (exp_bin(BinOp::Sub, sz, a, b), exp_bin(BinOp::SubBorrow, sz, a, b), exp_bin(BinOp::SubOverflow, sz, a, b), true),
        X64Alu::Cmp => (exp_bin(BinOp::Sub, sz, a, b), exp_bin(BinOp::SubBorrow, sz, a, b), exp_bin(BinOp::SubOverflow, sz, a, b), false),
        X64Alu::Adc => { let (s1, sa) = (exp_bin(BinOp::Add, sz, a, b), exp_un(UnOp::SignBit, sz, a)); let r = exp_bin(BinOp::Add, sz, s1, cf_in); (r, exp_bin(BinOp::Or, Size::B64, exp_bin(BinOp::AddCarry, sz, a, b), exp_bin(BinOp::AddCarry, sz, s1, cf_in)), exp_bin(BinOp::And, Size::B64, exp_bin(BinOp::CmpEq, Size::B64, sa, exp_un(UnOp::SignBit, sz, b)), exp_bin(BinOp::CmpNe, Size::B64, sa, exp_un(UnOp::SignBit, sz, r))), true) }
        X64Alu::Sbb => { let (d1, sa) = (exp_bin(BinOp::Sub, sz, a, b), exp_un(UnOp::SignBit, sz, a)); let r = exp_bin(BinOp::Sub, sz, d1, cf_in); (r, exp_bin(BinOp::Or, Size::B64, exp_bin(BinOp::SubBorrow, sz, a, b), exp_bin(BinOp::SubBorrow, sz, d1, cf_in)), exp_bin(BinOp::And, Size::B64, exp_bin(BinOp::CmpNe, Size::B64, sa, exp_un(UnOp::SignBit, sz, b)), exp_bin(BinOp::CmpNe, Size::B64, sa, exp_un(UnOp::SignBit, sz, r))), true) }
        X64Alu::And => (exp_bin(BinOp::And, sz, a, b), exp_imm(w_zero()), exp_imm(w_zero()), true),
        X64Alu::Or => (exp_bin(BinOp::Or, sz, a, b), exp_imm(w_zero()), exp_imm(w_zero()), true),
        X64Alu::Xor => (exp_bin(BinOp::Xor, sz, a, b), exp_imm(w_zero()), exp_imm(w_zero()), true),
    };
    (if store { Seq::from([write_opnd(sz, dst, res, nrip)]) } else { Seq::empty() }) ++ zsp_flags(sz, res, cf, of) ++ Seq::from([Eff::Set(X64_RIP, nrip)])
}
/// Lifts `ror`, `shl`, `shr`, and `sar` with x86-64 masked count (`& 63` / `& 31`) and zero-count flag preservation.
pub open(pub) ghost fn lift_shift(op: X64Shift, sz: Size, dst: &X64Opnd, count: &X64Opnd, nrip: Exp) -> (es: Seq<Eff>) ensures es.len() >= 4 {
    let (a, cnt) = (read_opnd(sz, dst, nrip), exp_bin(BinOp::And, Size::B64, read_opnd(Size::B8, count, nrip), exp_imm(word(match sz { Size::B64 => 63, _ => 31 }))));
    let (res, nz, bits) = (exp_bin(match op { X64Shift::Ror => BinOp::Ror, X64Shift::Shl => BinOp::Shl, X64Shift::Shr => BinOp::LShr, X64Shift::Sar => BinOp::AShr }, sz, a, cnt), exp_bin(BinOp::CmpNe, Size::B64, cnt, exp_imm(w_zero())), w_bits(sz));
    let cf_new = match op { X64Shift::Ror => exp_un(UnOp::SignBit, sz, res), X64Shift::Shl => exp_bin(BinOp::And, Size::B64, exp_bin(BinOp::LShr, sz, a, exp_bin(BinOp::Sub, Size::B64, exp_imm(word(bits)), cnt)), exp_imm(word(1))), X64Shift::Shr | X64Shift::Sar => exp_bin(BinOp::And, Size::B64, exp_bin(BinOp::LShr, sz, a, exp_bin(BinOp::Sub, Size::B64, cnt, exp_imm(word(1)))), exp_imm(word(1))) };
    let of_new = match op { X64Shift::Ror => exp_bin(BinOp::Xor, Size::B64, exp_un(UnOp::SignBit, sz, res), exp_bin(BinOp::And, Size::B64, exp_bin(BinOp::LShr, sz, res, exp_imm(word((bits - 2) as Nat))), exp_imm(word(1)))), X64Shift::Shl => exp_bin(BinOp::Xor, Size::B64, exp_un(UnOp::SignBit, sz, res), cf_new), X64Shift::Shr => exp_un(UnOp::SignBit, sz, a), X64Shift::Sar => exp_imm(w_zero()) };
    let fl = match op { X64Shift::Ror => Seq::from([Eff::Set(X64_CF, exp_ite(nz, cf_new, exp_get(X64_CF))), Eff::Set(X64_OF, exp_ite(nz, of_new, exp_get(X64_OF)))]), _ => Seq::from([Eff::Set(X64_CF, exp_ite(nz, cf_new, exp_get(X64_CF))), Eff::Set(X64_ZF, exp_ite(nz, exp_un(UnOp::IsZero, sz, res), exp_get(X64_ZF))), Eff::Set(X64_SF, exp_ite(nz, exp_un(UnOp::SignBit, sz, res), exp_get(X64_SF))), Eff::Set(X64_OF, exp_ite(nz, of_new, exp_get(X64_OF))), Eff::Set(X64_PF, exp_ite(nz, exp_un(UnOp::Parity8, Size::B8, res), exp_get(X64_PF)))]) };
    Seq::from([write_opnd(sz, dst, exp_ite(nz, res, a), nrip)]) ++ fl ++ Seq::from([Eff::Set(X64_RIP, nrip)])
}
/// Lifts 2- and 3-operand truncating signed `imul` with `CF = OF` overflow detection.
pub open(pub) ghost fn lift_imul_trunc(sz: Size, dst: Reg, a: Exp, b: Exp, nrip: Exp) -> (r: Rtl) ensures r.effects.len() == 4 {
    let (lo, hi) = (exp_bin(BinOp::Mul, sz, a, b), exp_bin(BinOp::SMulHi, sz, a, b));
    let ov = exp_bin(BinOp::CmpNe, sz, hi, exp_ite(exp_un(UnOp::SignBit, sz, lo), exp_imm(word(w_mask_nat(sz))), exp_imm(w_zero())));
    rtl_normal(Seq::from([write_reg(sz, dst, lo), Eff::Set(X64_CF, ov), Eff::Set(X64_OF, ov), Eff::Set(X64_RIP, nrip)]))
}
/// Lifts a decoded `X64Insn` into simultaneous-effect `Rtl` (`Isa::lift`).
pub open(pub) ghost fn lift(i: X64Insn) -> (r: Rtl) ensures (match i.kind { X64Kind::Ud2 => r == rtl_trap(exp_get(X64_RIP), 0u16, exp_get(X64_RDI)), _ => true }) {
    let (nrip, rsp) = (exp_bin(BinOp::Add, Size::B64, exp_get(X64_RIP), exp_imm(word(i.len as Nat))), exp_get(X64_RSP));
    match i.kind {
        X64Kind::Nop => rtl_normal(Seq::from([Eff::Set(X64_RIP, nrip)])),
        X64Kind::Syscall => rtl_svc(nrip),
        X64Kind::Ud2 => rtl_trap(exp_get(X64_RIP), 0u16, exp_get(X64_RDI)),
        X64Kind::Rdtsc => { let tsc = exp_get(X64_TSC); rtl_normal(Seq::from([Eff::Set(X64_RAX, exp_un(UnOp::Zext, Size::B32, tsc)), Eff::Set(X64_RDX, exp_un(UnOp::Zext, Size::B32, exp_bin(BinOp::LShr, Size::B64, tsc, exp_imm(word(32))))), Eff::Set(X64_RIP, nrip)])) }
        X64Kind::PushReg(reg) => { let sp1 = exp_bin(BinOp::Sub, Size::B64, rsp, exp_imm(word(8))); rtl_normal(Seq::from([Eff::Write(Size::B64, sp1, exp_get(reg)), Eff::Set(X64_RSP, sp1), Eff::Set(X64_RIP, nrip)])) }
        X64Kind::PushImm(imm) => { let sp1 = exp_bin(BinOp::Sub, Size::B64, rsp, exp_imm(word(8))); rtl_normal(Seq::from([Eff::Write(Size::B64, sp1, exp_imm(imm)), Eff::Set(X64_RSP, sp1), Eff::Set(X64_RIP, nrip)])) }
        X64Kind::PopReg(reg) => { let top = exp_read(Size::B64, rsp); rtl_normal((if reg == X64_RSP { Seq::from([Eff::Set(X64_RSP, top)]) } else { Seq::from([Eff::Set(reg, top), Eff::Set(X64_RSP, exp_bin(BinOp::Add, Size::B64, rsp, exp_imm(word(8))))]) }) ++ Seq::from([Eff::Set(X64_RIP, nrip)])) }
        X64Kind::Leave => { let rbp = exp_get(X64_RBP); rtl_normal(Seq::from([Eff::Set(X64_RBP, exp_read(Size::B64, rbp)), Eff::Set(X64_RSP, exp_bin(BinOp::Add, Size::B64, rbp, exp_imm(word(8)))), Eff::Set(X64_RIP, nrip)])) }
        X64Kind::Ret => rtl_normal(Seq::from([Eff::Set(X64_RSP, exp_bin(BinOp::Add, Size::B64, rsp, exp_imm(word(8)))), Eff::Set(X64_RIP, exp_read(Size::B64, rsp))])),
        X64Kind::Mov { sz, dst, src } => rtl_normal(Seq::from([write_opnd(sz, &dst, read_opnd(sz, &src, nrip), nrip), Eff::Set(X64_RIP, nrip)])),
        X64Kind::MovExt { signed, dst_sz, src_sz, dst, src } => { let raw = read_opnd(src_sz, &src, nrip); rtl_normal(Seq::from([write_reg(dst_sz, dst, if signed { exp_un(UnOp::Sext, src_sz, raw) } else { raw }), Eff::Set(X64_RIP, nrip)])) }
        X64Kind::Lea { sz, dst, addr } => rtl_normal(Seq::from([write_reg(sz, dst, eval_addr(&addr, nrip)), Eff::Set(X64_RIP, nrip)])),
        X64Kind::Alu { op, sz, dst, src } => rtl_normal(lift_alu(op, sz, &dst, &src, nrip)),
        X64Kind::Test { sz, a, b } => rtl_normal(zsp_flags(sz, exp_bin(BinOp::And, sz, read_opnd(sz, &a, nrip), read_opnd(sz, &b, nrip)), exp_imm(w_zero()), exp_imm(w_zero())) ++ Seq::from([Eff::Set(X64_RIP, nrip)])),
        X64Kind::Not { sz, dst } => rtl_normal(Seq::from([write_opnd(sz, &dst, exp_un(UnOp::Not, sz, read_opnd(sz, &dst, nrip)), nrip), Eff::Set(X64_RIP, nrip)])),
        X64Kind::Neg { sz, dst } => { let a = read_opnd(sz, &dst, nrip); let res = exp_un(UnOp::Neg, sz, a); rtl_normal(Seq::from([write_opnd(sz, &dst, res, nrip)]) ++ zsp_flags(sz, res, exp_bin(BinOp::CmpNe, sz, a, exp_imm(w_zero())), exp_bin(BinOp::SubOverflow, sz, exp_imm(w_zero()), a)) ++ Seq::from([Eff::Set(X64_RIP, nrip)])) }
        X64Kind::Mul1 { signed, sz, src } => {
            let (a, b) = (exp_un(UnOp::Zext, sz, exp_get(X64_RAX)), read_opnd(sz, &src, nrip));
            let (lo, hi) = (exp_bin(BinOp::Mul, sz, a, b), exp_bin(if signed { BinOp::SMulHi } else { BinOp::UMulHi }, sz, a, b));
            let ov = exp_bin(BinOp::CmpNe, sz, hi, if signed { exp_ite(exp_un(UnOp::SignBit, sz, lo), exp_imm(word(w_mask_nat(sz))), exp_imm(w_zero())) } else { exp_imm(w_zero()) });
            rtl_normal(Seq::from([write_reg(sz, X64_RAX, lo), write_reg(sz, X64_RDX, hi), Eff::Set(X64_CF, ov), Eff::Set(X64_OF, ov), Eff::Set(X64_RIP, nrip)]))
        }
        X64Kind::Div1 { signed, sz, src } => { let (hi, lo, d) = (exp_un(UnOp::Zext, sz, exp_get(X64_RDX)), exp_un(UnOp::Zext, sz, exp_get(X64_RAX)), read_opnd(sz, &src, nrip)); rtl_normal(Seq::from([Eff::FaultIf(exp_wdiv(WideDivPart::Fault, signed, sz, hi, lo, d)), write_reg(sz, X64_RAX, exp_wdiv(WideDivPart::Quo, signed, sz, hi, lo, d)), write_reg(sz, X64_RDX, exp_wdiv(WideDivPart::Rem, signed, sz, hi, lo, d)), Eff::Set(X64_RIP, nrip)])) }
        X64Kind::Imul2 { sz, dst, src } => lift_imul_trunc(sz, dst, exp_un(UnOp::Zext, sz, exp_get(dst)), read_opnd(sz, &src, nrip), nrip),
        X64Kind::Imul3 { sz, dst, src, imm } => lift_imul_trunc(sz, dst, read_opnd(sz, &src, nrip), exp_un(UnOp::Zext, sz, exp_imm(imm)), nrip),
        X64Kind::CqoCdq(sz) => rtl_normal(Seq::from([write_reg(sz, X64_RDX, exp_ite(exp_un(UnOp::SignBit, sz, exp_get(X64_RAX)), exp_imm(word(w_mask_nat(sz))), exp_imm(w_zero()))), Eff::Set(X64_RIP, nrip)])),
        X64Kind::Shift { op, sz, dst, count } => rtl_normal(lift_shift(op, sz, &dst, &count, nrip)),
        X64Kind::Setcc { cc, dst } => rtl_normal(Seq::from([write_opnd(Size::B8, &dst, x64_cond(cc), nrip), Eff::Set(X64_RIP, nrip)])),
        X64Kind::Cmovcc { cc, sz, dst, src } => rtl_normal((match &src { X64Opnd::Mem(a) => Seq::from([Eff::TouchLoad(sz, eval_addr(a, nrip))]), _ => Seq::empty() }) ++ Seq::from([write_reg(sz, dst, exp_ite(x64_cond(cc), read_opnd(sz, &src, nrip), exp_un(UnOp::Zext, sz, exp_get(dst)))), Eff::Set(X64_RIP, nrip)])),
        X64Kind::JmpRel(rel) => rtl_normal(Seq::from([Eff::Set(X64_RIP, exp_bin(BinOp::Add, Size::B64, nrip, exp_imm(rel)))])),
        X64Kind::JmpInd(target_op) => rtl_normal(Seq::from([Eff::Set(X64_RIP, read_opnd(Size::B64, &target_op, nrip))])),
        X64Kind::Jcc { cc, rel } => rtl_normal(Seq::from([Eff::Set(X64_RIP, exp_ite(x64_cond(cc), exp_bin(BinOp::Add, Size::B64, nrip, exp_imm(rel)), nrip))])),
        X64Kind::CallRel(rel) => { let (tgt, sp1) = (exp_bin(BinOp::Add, Size::B64, nrip, exp_imm(rel)), exp_bin(BinOp::Sub, Size::B64, rsp, exp_imm(word(8)))); rtl_call(Seq::from([Eff::Write(Size::B64, sp1, nrip), Eff::Set(X64_RSP, sp1), Eff::Set(X64_RIP, tgt)]), CallInfo { target: tgt, ret_pc: nrip, caller_sp: rsp }) }
        X64Kind::CallInd(target_op) => { let (tgt, sp1) = (read_opnd(Size::B64, &target_op, nrip), exp_bin(BinOp::Sub, Size::B64, rsp, exp_imm(word(8)))); rtl_call(Seq::from([Eff::Write(Size::B64, sp1, nrip), Eff::Set(X64_RSP, sp1), Eff::Set(X64_RIP, tgt)]), CallInfo { target: tgt, ret_pc: nrip, caller_sp: rsp }) }
        X64Kind::Bswap { sz, reg } => rtl_normal(Seq::from([write_reg(sz, reg, exp_un(UnOp::Bswap, sz, exp_get(reg))), Eff::Set(X64_RIP, nrip)])),
        X64Kind::UnaryCnt { op, sz, dst, src } => {
            let a = read_opnd(sz, &src, nrip); let res = exp_un(match op { X64CntOp::Tzcnt => UnOp::Ctz, X64CntOp::Lzcnt => UnOp::Clz, X64CntOp::Popcnt => UnOp::Popcnt }, sz, a);
            let flags = match op { X64CntOp::Popcnt => Seq::from([Eff::Set(X64_CF, exp_imm(w_zero())), Eff::Set(X64_ZF, exp_un(UnOp::IsZero, sz, a)), Eff::Set(X64_SF, exp_imm(w_zero())), Eff::Set(X64_OF, exp_imm(w_zero())), Eff::Set(X64_PF, exp_imm(w_zero()))]), X64CntOp::Tzcnt | X64CntOp::Lzcnt => Seq::from([Eff::Set(X64_CF, exp_un(UnOp::IsZero, sz, a)), Eff::Set(X64_ZF, exp_un(UnOp::IsZero, sz, res))]) };
            rtl_normal(Seq::from([write_reg(sz, dst, res)]) ++ flags ++ Seq::from([Eff::Set(X64_RIP, nrip)]))
        }
        X64Kind::Crc32 { src_sz, dst, src } => rtl_normal(Seq::from([Eff::Set(dst, exp_bin(BinOp::Crc32c, src_sz, exp_get(dst), read_opnd(src_sz, &src, nrip))), Eff::Set(X64_RIP, nrip)])),
    }
}
/// `ud2` lifts to a single `Trap` recording `(RIP, 0, RDI)`.
pub law lift_ud2_traps(len: u8) ensures lift(X64Insn { kind: X64Kind::Ud2, len }) == rtl_trap(exp_get(X64_RIP), 0u16, exp_get(X64_RDI)) by crush([lift]);
