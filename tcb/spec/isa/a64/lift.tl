//! Total AArch64 (A64) instruction lifter into simultaneous-effect `Rtl` (`tcb/spec/isa/a64/lift.tl`).

use crate::spec::isa::a64::conv::{A64_C, A64_CNTVCT_EL0, A64_LR, A64_N, A64_PC, A64_SP, A64_V, A64_X0, A64_Z};
use crate::spec::isa::a64::decode::{A64Ext, A64Insn, A64Shift, AddrMode, BfmOp, CondSelOp, Data1Op, Data2Op, LoadSign, MovWideOp};
use crate::spec::machine::rtl::{BinOp, CallInfo, Eff, Exp, Rtl, UnOp, exp_bin, exp_get, exp_imm, exp_ite, exp_read, exp_un, rtl_call, rtl_normal, rtl_svc, rtl_trap};
use crate::spec::machine::state::Reg;
use crate::spec::machine::word::{Size, Word, nat_land, nat_shl, nat_shr, w_bytes, w_mask_nat, w_zero, word};

/// Maps 64-bit flag `sf` to `Size::B64` or `Size::B32`.
pub open(pub) ghost fn sz_of(sf: bool) -> (s: Size) ensures sf <==> (s == Size::B64) { if sf { Size::B64 } else { Size::B32 } }
/// Zero-extends sub-64-bit results to 64 bits (`x_d` upper-32 zeroing rule).
pub open(pub) ghost fn zext_res(sz: Size, e: Exp) -> (r: Exp) ensures sz == Size::B64 ==> r == e { match sz { Size::B64 => e, _ => exp_un(UnOp::Zext, sz, e) } }
/// Reads GPR `r` with `31` meaning `xzr`/`wzr` (`0`).
pub open(pub) ghost fn get_zr(r: Reg) -> (e: Exp) ensures r == 31 ==> e == exp_imm(w_zero()) { if r == 31 { exp_imm(w_zero()) } else { exp_get(r) } }
/// Reads GPR `r` with `31` meaning `sp`.
pub open(pub) ghost fn get_sp(r: Reg) -> (e: Exp) ensures r == 31 ==> e == exp_get(A64_SP) { if r == 31 { exp_get(A64_SP) } else { exp_get(r) } }
/// Writes `v` to GPR `r` when `r != 31` (`xzr` discards writes).
pub open(pub) ghost fn set_zr(sz: Size, r: Reg, v: Exp) -> (es: Seq<Eff>) ensures r == 31 ==> es.len() == 0 { if r == 31 { Seq::empty() } else { Seq::from([Eff::Set(r, zext_res(sz, v))]) } }
/// Writes `v` to GPR `r` with `31` targeting `sp`.
pub open(pub) ghost fn set_sp(sz: Size, r: Reg, v: Exp) -> (es: Seq<Eff>) ensures es.len() == 1 { Seq::from([Eff::Set(if r == 31 { A64_SP } else { r }, zext_res(sz, v))]) }
/// Expression `PC + 4` for sequential A64 fallthrough.
pub open(pub) ghost fn pc_plus4() -> (e: Exp) ensures e.depth == 1 { exp_bin(BinOp::Add, Size::B64, exp_get(A64_PC), exp_imm(word(4))) }
/// Applies shifted-register modifier `(sh, amt)` at width `sz`.
pub open(pub) ghost fn apply_shift(sz: Size, e: Exp, sh: A64Shift, amt: Nat) -> (r: Exp) ensures amt == 0 ==> r == zext_res(sz, e) { if amt == 0 { zext_res(sz, e) } else { exp_bin(match sh { A64Shift::Lsl => BinOp::Shl, A64Shift::Lsr => BinOp::LShr, A64Shift::Asr => BinOp::AShr, A64Shift::Ror => BinOp::Ror }, sz, e, exp_imm(word(amt))) } }
/// Applies extended-register modifier `(ext, amt)` at width `sz`.
pub open(pub) ghost fn apply_ext(sz: Size, e: Exp, ext: A64Ext, amt: Nat) -> (r: Exp) ensures r.depth >= e.depth {
    let base = match ext { A64Ext::Uxtb => exp_un(UnOp::Zext, Size::B8, e), A64Ext::Uxth => exp_un(UnOp::Zext, Size::B16, e), A64Ext::Uxtw => exp_un(UnOp::Zext, Size::B32, e), A64Ext::Uxtx => e, A64Ext::Sxtb => zext_res(sz, exp_un(UnOp::Sext, Size::B8, e)), A64Ext::Sxth => zext_res(sz, exp_un(UnOp::Sext, Size::B16, e)), A64Ext::Sxtw => zext_res(sz, exp_un(UnOp::Sext, Size::B32, e)), A64Ext::Sxtx => zext_res(sz, e) };
    if amt == 0 { zext_res(sz, base) } else { exp_bin(BinOp::Shl, sz, base, exp_imm(word(amt))) }
}
/// Evaluates an A64 4-bit condition code (`0..=15`) as a boolean `0`/`1` `Exp` over `N`, `Z`, `C`, `V`.
pub open(pub) ghost fn a64_cond(cond: Nat) -> (e: Exp) ensures (14 <= cond && cond < 16) ==> e == exp_imm(word(1)) {
    let (z0, n, z, c, v, bc) = (exp_imm(w_zero()), exp_get(A64_N), exp_get(A64_Z), exp_get(A64_C), exp_get(A64_V), nat_land(nat_shr(cond, 1), 7));
    let pos = if bc == 0 { exp_bin(BinOp::CmpNe, Size::B64, z, z0) } else if bc == 1 { exp_bin(BinOp::CmpNe, Size::B64, c, z0) } else if bc == 2 { exp_bin(BinOp::CmpNe, Size::B64, n, z0) } else if bc == 3 { exp_bin(BinOp::CmpNe, Size::B64, v, z0) } else if bc == 4 { exp_bin(BinOp::And, Size::B64, exp_bin(BinOp::CmpNe, Size::B64, c, z0), exp_bin(BinOp::CmpEq, Size::B64, z, z0)) } else if bc == 5 { exp_bin(BinOp::CmpEq, Size::B64, n, v) } else if bc == 6 { exp_bin(BinOp::And, Size::B64, exp_bin(BinOp::CmpEq, Size::B64, z, z0), exp_bin(BinOp::CmpEq, Size::B64, n, v)) } else { exp_imm(word(1)) };
    if bc < 7 && nat_land(cond, 1) == 1 { exp_bin(BinOp::Xor, Size::B64, pos, exp_imm(word(1))) } else { pos }
}
/// Lifts `add`/`adds`/`sub`/`subs` destination, optional `NZCV` flags, and `PC + 4`.
pub open(pub) ghost fn addsub_effects(sf: bool, sub: bool, set_flags: bool, rd: Reg, a: Exp, b: Exp) -> (es: Seq<Eff>) ensures es.len() >= 1 {
    let sz = sz_of(sf); let res = exp_bin(if sub { BinOp::Sub } else { BinOp::Add }, sz, a, b);
    let flags = if !set_flags { Seq::empty() } else { Seq::from([Eff::Set(A64_N, exp_un(UnOp::SignBit, sz, res)), Eff::Set(A64_Z, exp_un(UnOp::IsZero, sz, res)), Eff::Set(A64_C, if sub { exp_bin(BinOp::CmpUle, sz, b, a) } else { exp_bin(BinOp::AddCarry, sz, a, b) }), Eff::Set(A64_V, exp_bin(if sub { BinOp::SubOverflow } else { BinOp::AddOverflow }, sz, a, b))]) };
    (if set_flags { set_zr(sz, rd, res) } else { set_sp(sz, rd, res) }) ++ flags ++ Seq::from([Eff::Set(A64_PC, pc_plus4())])
}
/// Lifts `and`/`orr`/`eor`/`ands` destination, optional `NZCV` flags, and `PC + 4`.
pub open(pub) ghost fn logic_effects(sf: bool, opc: Nat, rd: Reg, a: Exp, b: Exp) -> (es: Seq<Eff>) ensures es.len() >= 1 {
    let sz = sz_of(sf); let res = exp_bin(if opc == 1 { BinOp::Or } else if opc == 2 { BinOp::Xor } else { BinOp::And }, sz, a, b);
    let flags = if opc != 3 { Seq::empty() } else { Seq::from([Eff::Set(A64_N, exp_un(UnOp::SignBit, sz, res)), Eff::Set(A64_Z, exp_un(UnOp::IsZero, sz, res)), Eff::Set(A64_C, exp_imm(w_zero())), Eff::Set(A64_V, exp_imm(w_zero()))]) };
    (if opc == 3 { set_zr(sz, rd, res) } else { set_sp(sz, rd, res) }) ++ flags ++ Seq::from([Eff::Set(A64_PC, pc_plus4())])
}
/// Lifts `sbfm`, `bfm`, and `ubfm` bitfield operations.
pub open(pub) ghost fn lift_bitfield(sf: bool, op: BfmOp, rd: Reg, rn: Reg, immr: Nat, imms: Nat) -> (e: Exp) ensures e.depth >= 0 {
    let (sz, dsize) = (sz_of(sf), if sf { 64 as Nat } else { 32 as Nat });
    let (r, s, src, dst) = (immr % dsize, imms % dsize, get_zr(rn), get_zr(rd));
    let (pos, width, field) = if s >= r { let (w, sh) = (((s - r) + 1) as Nat, if r == 0 { src } else { exp_bin(BinOp::LShr, sz, src, exp_imm(word(r))) }); (0 as Nat, w, exp_bin(BinOp::And, Size::B64, sh, exp_imm(word((2.pow(w) - 1) as Nat)))) }
        else { let (w, k) = (s + 1, (dsize - r) as Nat); (k, w, exp_bin(BinOp::Shl, sz, exp_bin(BinOp::And, Size::B64, src, exp_imm(word((2.pow(w) - 1) as Nat))), exp_imm(word(k)))) };
    match op {
        BfmOp::Ubfm => zext_res(sz, field),
        BfmOp::Bfm => zext_res(sz, exp_bin(BinOp::Or, sz, exp_bin(BinOp::And, sz, dst, exp_imm(word(w_mask_nat(sz).saturating_sub(nat_shl((2.pow(width) - 1) as Nat, pos))))), field)),
        BfmOp::Sbfm => { let (sbit, hmask) = (exp_bin(BinOp::And, Size::B64, exp_bin(BinOp::LShr, sz, src, exp_imm(word(s))), exp_imm(word(1))), if pos + width >= dsize { 0 } else { w_mask_nat(sz).saturating_sub((2.pow(pos + width) - 1) as Nat) }); zext_res(sz, exp_bin(BinOp::Or, sz, field, exp_ite(sbit, exp_imm(word(hmask)), exp_imm(w_zero())))) }
    }
}
/// Zero- or sign-extends a loaded `sz`-wide memory `Exp` according to `sign`.
pub open(pub) ghost fn extend_load(sz: Size, sign: LoadSign, raw: Exp) -> (e: Exp) ensures sign == LoadSign::Unsigned ==> e == raw { match sign { LoadSign::Unsigned => raw, LoadSign::Signed64 => exp_un(UnOp::Sext, sz, raw), LoadSign::Signed32 => exp_un(UnOp::Zext, Size::B32, exp_un(UnOp::Sext, sz, raw)) } }
/// Computes effective address and optional base-register writeback for `Offset`/`PreIndex`/`PostIndex`.
pub open(pub) ghost fn addr_and_wb(rn: Reg, offset: Word, mode: AddrMode) -> (out: (Exp, Seq<Eff>)) ensures (match mode { AddrMode::Offset => out.1.len() == 0, _ => out.1.len() == 1 }) {
    let (base, sum) = (get_sp(rn), exp_bin(BinOp::Add, Size::B64, get_sp(rn), exp_imm(offset)));
    match mode { AddrMode::Offset => (sum, Seq::empty()), AddrMode::PreIndex => (sum, set_sp(Size::B64, rn, sum)), AddrMode::PostIndex => (base, set_sp(Size::B64, rn, sum)) }
}
/// Lifts a decoded `A64Insn` into simultaneous-effect `Rtl` (`Isa::lift`).
pub open(pub) ghost fn lift(i: A64Insn) -> (r: Rtl) ensures (match i { A64Insn::SvcZero => r == rtl_svc(pc_plus4()), _ => true }) {
    let npc = pc_plus4();
    match i {
        A64Insn::Nop => rtl_normal(Seq::from([Eff::Set(A64_PC, npc)])),
        A64Insn::SvcZero => rtl_svc(npc),
        A64Insn::Brk(imm) => rtl_trap(exp_get(A64_PC), imm, exp_get(A64_X0)),
        A64Insn::MrsCntvct(rt) => rtl_normal(set_zr(Size::B64, rt, exp_get(A64_CNTVCT_EL0)) ++ Seq::from([Eff::Set(A64_PC, npc)])),
        A64Insn::Adr { page, rd, offset } => rtl_normal(set_zr(Size::B64, rd, exp_bin(BinOp::Add, Size::B64, if page { exp_bin(BinOp::And, Size::B64, exp_get(A64_PC), exp_imm(word(0xffff_ffff_ffff_f000))) } else { exp_get(A64_PC) }, exp_imm(offset))) ++ Seq::from([Eff::Set(A64_PC, npc)])),
        A64Insn::AddSubImm { sf, sub, set_flags, rd, rn, imm } => rtl_normal(addsub_effects(sf, sub, set_flags, rd, get_sp(rn), exp_imm(imm))),
        A64Insn::AddSubShift { sf, sub, set_flags, rd, rn, rm, shift, amount } => rtl_normal(addsub_effects(sf, sub, set_flags, rd, get_zr(rn), apply_shift(sz_of(sf), get_zr(rm), shift, amount))),
        A64Insn::AddSubExt { sf, sub, set_flags, rd, rn, rm, ext, amount } => rtl_normal(addsub_effects(sf, sub, set_flags, rd, get_sp(rn), apply_ext(sz_of(sf), get_zr(rm), ext, amount))),
        A64Insn::LogicImm { sf, opc, rd, rn, imm } => rtl_normal(logic_effects(sf, opc, rd, get_zr(rn), exp_imm(imm))),
        A64Insn::LogicReg { sf, opc, inv_rm, rd, rn, rm, shift, amount } => { let srm = apply_shift(sz_of(sf), get_zr(rm), shift, amount); rtl_normal(logic_effects(sf, opc, rd, get_zr(rn), if inv_rm { exp_un(UnOp::Not, sz_of(sf), srm) } else { srm })) }
        A64Insn::MovWide { sf, op, rd, imm16, hw } => {
            let (sz, sh, shifted) = (sz_of(sf), hw * 16, word(nat_shl(imm16, hw * 16)));
            let val = match op { MovWideOp::Movz => exp_imm(shifted), MovWideOp::Movn => exp_un(UnOp::Not, sz, exp_imm(shifted)), MovWideOp::Movk => exp_bin(BinOp::Or, sz, exp_bin(BinOp::And, sz, get_zr(rd), exp_imm(word(w_mask_nat(sz).saturating_sub(nat_shl(0xffff, sh))))), exp_imm(shifted)) };
            rtl_normal(set_zr(sz, rd, val) ++ Seq::from([Eff::Set(A64_PC, npc)]))
        }
        A64Insn::Bitfield { sf, op, rd, rn, immr, imms } => rtl_normal(set_zr(sz_of(sf), rd, lift_bitfield(sf, op, rd, rn, immr, imms)) ++ Seq::from([Eff::Set(A64_PC, npc)])),
        A64Insn::Extr { sf, rd, rn, rm, lsb } => {
            let (sz, dsize) = (sz_of(sf), if sf { 64 as Nat } else { 32 as Nat });
            rtl_normal(set_zr(sz, rd, if rn == rm { exp_bin(BinOp::Ror, sz, get_zr(rn), exp_imm(word(lsb))) } else if lsb == 0 { get_zr(rm) } else { exp_bin(BinOp::Or, sz, exp_bin(BinOp::Shl, sz, get_zr(rn), exp_imm(word((dsize - lsb) as Nat))), exp_bin(BinOp::LShr, sz, get_zr(rm), exp_imm(word(lsb)))) }) ++ Seq::from([Eff::Set(A64_PC, npc)]))
        }
        A64Insn::Data1 { sf, op, rd, rn } => rtl_normal(set_zr(sz_of(sf), rd, exp_un(match op { Data1Op::Rbit => UnOp::Rbit, Data1Op::Rev => UnOp::Bswap, Data1Op::Clz => UnOp::Clz }, sz_of(sf), get_zr(rn))) ++ Seq::from([Eff::Set(A64_PC, npc)])),
        A64Insn::Data2 { sf, op, rd, rn, rm } => {
            let sz = sz_of(sf);
            let (osz, val) = match op { Data2Op::UDiv => (sz, exp_bin(BinOp::UDiv, sz, get_zr(rn), get_zr(rm))), Data2Op::SDiv => (sz, exp_bin(BinOp::SDiv, sz, get_zr(rn), get_zr(rm))), Data2Op::Lslv => (sz, exp_bin(BinOp::Shl, sz, get_zr(rn), get_zr(rm))), Data2Op::Lsrv => (sz, exp_bin(BinOp::LShr, sz, get_zr(rn), get_zr(rm))), Data2Op::Asrv => (sz, exp_bin(BinOp::AShr, sz, get_zr(rn), get_zr(rm))), Data2Op::Rorv => (sz, exp_bin(BinOp::Ror, sz, get_zr(rn), get_zr(rm))), Data2Op::Crc32(csz) => (Size::B32, exp_bin(BinOp::Crc32, csz, get_zr(rn), get_zr(rm))), Data2Op::Crc32c(csz) => (Size::B32, exp_bin(BinOp::Crc32c, csz, get_zr(rn), get_zr(rm))) };
            rtl_normal(set_zr(osz, rd, val) ++ Seq::from([Eff::Set(A64_PC, npc)]))
        }
        A64Insn::MulAdd { sf, sub, rd, rn, rm, ra } => { let sz = sz_of(sf); rtl_normal(set_zr(sz, rd, exp_bin(if sub { BinOp::Sub } else { BinOp::Add }, sz, get_zr(ra), exp_bin(BinOp::Mul, sz, get_zr(rn), get_zr(rm)))) ++ Seq::from([Eff::Set(A64_PC, npc)])) }
        A64Insn::MulWide { signed, high, sub, rd, rn, rm, ra } => {
            let eop = if signed { UnOp::Sext } else { UnOp::Zext };
            rtl_normal(set_zr(Size::B64, rd, if high { exp_bin(if signed { BinOp::SMulHi } else { BinOp::UMulHi }, Size::B64, get_zr(rn), get_zr(rm)) } else { exp_bin(if sub { BinOp::Sub } else { BinOp::Add }, Size::B64, get_zr(ra), exp_bin(BinOp::Mul, Size::B64, exp_un(eop, Size::B32, get_zr(rn)), exp_un(eop, Size::B32, get_zr(rm)))) }) ++ Seq::from([Eff::Set(A64_PC, npc)]))
        }
        A64Insn::CondSel { sf, op, rd, rn, rm, cond } => { let (sz, fb) = (sz_of(sf), get_zr(rm)); rtl_normal(set_zr(sz, rd, exp_ite(a64_cond(cond), get_zr(rn), match op { CondSelOp::Sel => fb, CondSelOp::Inc => exp_bin(BinOp::Add, sz, fb, exp_imm(word(1))), CondSelOp::Inv => exp_un(UnOp::Not, sz, fb), CondSelOp::Neg => exp_un(UnOp::Neg, sz, fb) })) ++ Seq::from([Eff::Set(A64_PC, npc)])) }
        A64Insn::LoadImm { sz, sign, mode, rt, rn, offset } => { let (a, wb) = addr_and_wb(rn, offset, mode); rtl_normal(set_zr(Size::B64, rt, extend_load(sz, sign, exp_read(sz, a))) ++ wb ++ Seq::from([Eff::Set(A64_PC, npc)])) }
        A64Insn::StoreImm { sz, mode, rt, rn, offset } => { let (a, wb) = addr_and_wb(rn, offset, mode); rtl_normal(Seq::from([Eff::Write(sz, a, get_zr(rt))]) ++ wb ++ Seq::from([Eff::Set(A64_PC, npc)])) }
        A64Insn::LoadReg { sz, sign, rt, rn, rm, ext, scale } => rtl_normal(set_zr(Size::B64, rt, extend_load(sz, sign, exp_read(sz, exp_bin(BinOp::Add, Size::B64, get_sp(rn), apply_ext(Size::B64, get_zr(rm), ext, scale))))) ++ Seq::from([Eff::Set(A64_PC, npc)])),
        A64Insn::StoreReg { sz, rt, rn, rm, ext, scale } => rtl_normal(Seq::from([Eff::Write(sz, exp_bin(BinOp::Add, Size::B64, get_sp(rn), apply_ext(Size::B64, get_zr(rm), ext, scale)), get_zr(rt)), Eff::Set(A64_PC, npc)])),
        A64Insn::LoadPair { sz, signed64, mode, rt, rt2, rn, offset } => { let (a1, wb) = addr_and_wb(rn, offset, mode); let (a2, sign) = (exp_bin(BinOp::Add, Size::B64, a1, exp_imm(word(w_bytes(sz)))), if signed64 { LoadSign::Signed64 } else { LoadSign::Unsigned }); rtl_normal(set_zr(Size::B64, rt, extend_load(sz, sign, exp_read(sz, a1))) ++ set_zr(Size::B64, rt2, extend_load(sz, sign, exp_read(sz, a2))) ++ wb ++ Seq::from([Eff::Set(A64_PC, npc)])) }
        A64Insn::StorePair { sz, mode, rt, rt2, rn, offset } => { let (a1, wb) = addr_and_wb(rn, offset, mode); rtl_normal(Seq::from([Eff::Write(sz, a1, get_zr(rt)), Eff::Write(sz, exp_bin(BinOp::Add, Size::B64, a1, exp_imm(word(w_bytes(sz)))), get_zr(rt2))]) ++ wb ++ Seq::from([Eff::Set(A64_PC, npc)])) }
        A64Insn::Branch { link, offset } => { let tgt = exp_bin(BinOp::Add, Size::B64, exp_get(A64_PC), exp_imm(offset)); if link { rtl_call(Seq::from([Eff::Set(A64_LR, npc), Eff::Set(A64_PC, tgt)]), CallInfo { target: tgt, ret_pc: npc, caller_sp: exp_get(A64_SP) }) } else { rtl_normal(Seq::from([Eff::Set(A64_PC, tgt)])) } }
        A64Insn::BranchCond { cond, offset } => rtl_normal(Seq::from([Eff::Set(A64_PC, exp_ite(a64_cond(cond), exp_bin(BinOp::Add, Size::B64, exp_get(A64_PC), exp_imm(offset)), npc))])),
        A64Insn::CmpBranch { sf, nonzero, rt, offset } => rtl_normal(Seq::from([Eff::Set(A64_PC, exp_ite(exp_bin(if nonzero { BinOp::CmpNe } else { BinOp::CmpEq }, sz_of(sf), get_zr(rt), exp_imm(w_zero())), exp_bin(BinOp::Add, Size::B64, exp_get(A64_PC), exp_imm(offset)), npc))])),
        A64Insn::TestBranch { nonzero, rt, bit, offset } => { let masked = exp_bin(BinOp::And, Size::B64, exp_bin(BinOp::LShr, Size::B64, get_zr(rt), exp_imm(word(bit))), exp_imm(word(1))); rtl_normal(Seq::from([Eff::Set(A64_PC, exp_ite(exp_bin(if nonzero { BinOp::CmpNe } else { BinOp::CmpEq }, Size::B64, masked, exp_imm(w_zero())), exp_bin(BinOp::Add, Size::B64, exp_get(A64_PC), exp_imm(offset)), npc))])) }
        A64Insn::BranchReg { op, rn } => { let tgt = get_zr(rn); if op == 1 { rtl_call(Seq::from([Eff::Set(A64_LR, npc), Eff::Set(A64_PC, tgt)]), CallInfo { target: tgt, ret_pc: npc, caller_sp: exp_get(A64_SP) }) } else { rtl_normal(Seq::from([Eff::Set(A64_PC, tgt)])) } }
    }
}
/// `brk #imm` lifts to a single `Trap` recording `(PC, imm, X0)`.
pub law lift_brk_traps(imm: u16) ensures lift(A64Insn::Brk(imm)) == rtl_trap(exp_get(A64_PC), imm, exp_get(A64_X0)) by crush([lift]);
