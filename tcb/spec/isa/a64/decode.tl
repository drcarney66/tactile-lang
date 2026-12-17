//! Total AArch64 (A64) instruction word decoder (`tcb/spec/isa/a64/decode.tl`).

use crate::spec::machine::state::Reg;
use crate::spec::machine::word::{Size, Word, nat_land, nat_lor, nat_shl, nat_shr, w_signed_imm, word, word_nat};

/// Shift kind for shifted-register arithmetic and logical operands.
pub ghost enum A64Shift { Lsl, Lsr, Asr, Ror }
/// Extension mode for extended-register arithmetic and register-offset memory addressing.
pub ghost enum A64Ext { Uxtb, Uxth, Uxtw, Uxtx, Sxtb, Sxth, Sxtw, Sxtx }
/// Bitfield family (`sbfm`, `bfm`, `ubfm`).
pub ghost enum BfmOp { Sbfm, Bfm, Ubfm }
/// Wide immediate move family (`movn`, `movz`, `movk`).
pub ghost enum MovWideOp { Movn, Movz, Movk }
/// Conditional-select secondary operation on the false arm (`csel`, `csinc`, `csinv`, `csneg`).
pub ghost enum CondSelOp { Sel, Inc, Inv, Neg }
/// Single-source integer operation (`rbit`, `rev`, `clz`).
pub ghost enum Data1Op { Rbit, Rev, Clz }
/// Two-source integer operation (`udiv`, `sdiv`, shifts, `crc32*`, `crc32c*`).
pub ghost enum Data2Op { UDiv, SDiv, Lslv, Lsrv, Asrv, Rorv, Crc32(Size), Crc32c(Size) }
/// Addressing writeback mode for single-register and pair loads/stores.
pub ghost enum AddrMode { Offset, PreIndex, PostIndex }
/// Load extension mode (unsigned zero-extension vs signed 32-bit or 64-bit extension).
pub ghost enum LoadSign { Unsigned, Signed64, Signed32 }
/// Decoded A64 instruction in the integer/system subset.
pub ghost enum A64Insn {
    Nop, SvcZero, Brk(u16), MrsCntvct(Reg),
    AddSubImm { sf: bool, sub: bool, set_flags: bool, rd: Reg, rn: Reg, imm: Word }, AddSubShift { sf: bool, sub: bool, set_flags: bool, rd: Reg, rn: Reg, rm: Reg, shift: A64Shift, amount: Nat },
    AddSubExt { sf: bool, sub: bool, set_flags: bool, rd: Reg, rn: Reg, rm: Reg, ext: A64Ext, amount: Nat }, LogicImm { sf: bool, opc: Nat, rd: Reg, rn: Reg, imm: Word },
    LogicReg { sf: bool, opc: Nat, inv_rm: bool, rd: Reg, rn: Reg, rm: Reg, shift: A64Shift, amount: Nat }, MovWide { sf: bool, op: MovWideOp, rd: Reg, imm16: Nat, hw: Nat },
    Bitfield { sf: bool, op: BfmOp, rd: Reg, rn: Reg, immr: Nat, imms: Nat }, Extr { sf: bool, rd: Reg, rn: Reg, rm: Reg, lsb: Nat },
    Data1 { sf: bool, op: Data1Op, rd: Reg, rn: Reg }, Data2 { sf: bool, op: Data2Op, rd: Reg, rn: Reg, rm: Reg },
    MulAdd { sf: bool, sub: bool, rd: Reg, rn: Reg, rm: Reg, ra: Reg }, MulWide { signed: bool, high: bool, sub: bool, rd: Reg, rn: Reg, rm: Reg, ra: Reg },
    CondSel { sf: bool, op: CondSelOp, rd: Reg, rn: Reg, rm: Reg, cond: Nat },
    LoadImm { sz: Size, sign: LoadSign, mode: AddrMode, rt: Reg, rn: Reg, offset: Word }, StoreImm { sz: Size, mode: AddrMode, rt: Reg, rn: Reg, offset: Word },
    LoadReg { sz: Size, sign: LoadSign, rt: Reg, rn: Reg, rm: Reg, ext: A64Ext, scale: Nat }, StoreReg { sz: Size, rt: Reg, rn: Reg, rm: Reg, ext: A64Ext, scale: Nat },
    LoadPair { sz: Size, signed64: bool, mode: AddrMode, rt: Reg, rt2: Reg, rn: Reg, offset: Word }, StorePair { sz: Size, mode: AddrMode, rt: Reg, rt2: Reg, rn: Reg, offset: Word },
    Adr { page: bool, rd: Reg, offset: Word }, Branch { link: bool, offset: Word }, BranchCond { cond: Nat, offset: Word },
    CmpBranch { sf: bool, nonzero: bool, rt: Reg, offset: Word }, TestBranch { nonzero: bool, rt: Reg, bit: Nat, offset: Word }, BranchReg { op: Nat, rn: Reg },
}
/// Extracts bit slice `w[hi:lo]` (`lo <= hi < 32`) as a `Nat`.
pub open(pub) ghost fn bits(w: u32, hi: Nat, lo: Nat) -> (b: Nat) requires lo <= hi && hi < 32 ensures b < 2.pow(((hi - lo) + 1) as Nat) { nat_shr(w as Nat, lo) % 2.pow(((hi - lo) + 1) as Nat) }
/// Sign-extends `width`-bit `val` to 64 bits and shifts left by `sh`.
pub open(pub) ghost fn sext_shl(width: Nat, val: Nat, sh: Nat) -> (r: Word) requires 1 <= width && width <= 32 ensures word_nat(r) < 2.pow(64) { word(nat_shl(word_nat(w_signed_imm(width, val)), sh)) }
/// Decodes 2-bit shift selector `s` into `A64Shift`.
pub open(pub) ghost fn decode_shift(s: Nat) -> (sh: A64Shift) ensures s == 0 ==> sh == A64Shift::Lsl { if s == 0 { A64Shift::Lsl } else if s == 1 { A64Shift::Lsr } else if s == 2 { A64Shift::Asr } else { A64Shift::Ror } }
/// Decodes 3-bit extension selector `o` into `A64Ext`.
pub open(pub) ghost fn decode_ext(o: Nat) -> (e: A64Ext) ensures o == 0 ==> e == A64Ext::Uxtb { if o == 0 { A64Ext::Uxtb } else if o == 1 { A64Ext::Uxth } else if o == 2 { A64Ext::Uxtw } else if o == 3 { A64Ext::Uxtx } else if o == 4 { A64Ext::Sxtb } else if o == 5 { A64Ext::Sxth } else if o == 6 { A64Ext::Sxtw } else { A64Ext::Sxtx } }
/// Decodes 2-bit log2 byte width `sz` (`0..=3`) into `Size`.
pub open(pub) ghost fn decode_size2(sz: Nat) -> (s: Size) ensures sz == 3 ==> s == Size::B64 { if sz == 0 { Size::B8 } else if sz == 1 { Size::B16 } else if sz == 2 { Size::B32 } else { Size::B64 } }
/// Replicates `esize`-bit pattern `pat` across `total` bits.
pub open(pub) ghost fn replicate_elem(pat: Nat, esize: Nat, total: Nat) -> (r: Nat) ensures (esize == 0 || total == 0) ==> r == 0 decreases total { if esize == 0 || total == 0 { 0 } else if total <= esize { pat } else { nat_lor(pat, nat_shl(replicate_elem(pat, esize, (total - esize) as Nat), esize)) } }
/// Decodes A64 logical bitmask immediate `(sf, N, immr, imms)` (`DecodeBitMasks` in ARMv8-A).
pub open(pub) ghost fn decode_bitmask(sf: bool, n_bit: Nat, immr: Nat, imms: Nat) -> (out: Option<Word>) ensures (!sf && n_bit == 1) ==> out.is_none() {
    if !sf && n_bit == 1 { return None; }
    let inv = (0x3f - (imms % 64)) as Nat;
    let len_opt: Option<Nat> = if n_bit == 1 { Some(6) } else if nat_land(inv, 0x20) != 0 { Some(5) } else if nat_land(inv, 0x10) != 0 { Some(4) } else if nat_land(inv, 0x08) != 0 { Some(3) } else if nat_land(inv, 0x04) != 0 { Some(2) } else if nat_land(inv, 0x02) != 0 { Some(1) } else { None };
    let Some(len) = len_opt else { return None; };
    let (esize, levels) = (2.pow(len), (2.pow(len) - 1) as Nat);
    let s = nat_land(imms, levels);
    if s == levels { return None; }
    let (ones, rk) = ((2.pow(s + 1) - 1) as Nat, nat_land(immr, levels) % esize);
    Some(word(replicate_elem(if rk == 0 { ones } else { nat_lor(nat_shr(ones, rk), nat_shl(ones, (esize - rk) as Nat) % 2.pow(esize)) }, esize, if sf { 64 } else { 32 })))
}
/// Decodes load/store `(sz_bits, opc)` into `(is_store, LoadSign)`.
pub open(pub) ghost fn decode_ldst_opc(sz_bits: Nat, opc: Nat) -> (res: Option<(bool, LoadSign)>) ensures opc == 0 ==> res == Some((true, LoadSign::Unsigned)) {
    if opc == 0 { Some((true, LoadSign::Unsigned)) } else if opc == 1 { Some((false, LoadSign::Unsigned)) } else if opc == 2 && sz_bits < 3 { Some((false, LoadSign::Signed64)) } else if opc == 3 && sz_bits < 2 { Some((false, LoadSign::Signed32)) } else { None }
}
/// Decodes one little-endian 32-bit A64 instruction word (`None` if outside the verified subset).
pub open(pub) ghost fn decode_word(w: u32) -> (out: Option<A64Insn>) ensures w == 0xd503_201fu32 ==> out == Some(A64Insn::Nop) {
    let (sf, rd, rn, rm) = (bits(w, 31, 31) == 1, bits(w, 4, 0), bits(w, 9, 5), bits(w, 20, 16));
    if w == 0xd503_201fu32 { Some(A64Insn::Nop) } else if w == 0xd400_0001u32 { Some(A64Insn::SvcZero) } else if (w & 0xffe0_001fu32) == 0xd420_0000u32 { Some(A64Insn::Brk(u16::narrow(bits(w, 20, 5)))) } else if (w & 0xffff_ffe0u32) == 0xd53b_e040u32 { Some(A64Insn::MrsCntvct(rd)) }
    else if bits(w, 31, 25) == 0x6b && bits(w, 20, 10) == 0x7c0 && rd == 0 && bits(w, 24, 21) <= 2 { Some(A64Insn::BranchReg { op: bits(w, 24, 21), rn }) }
    else if bits(w, 30, 26) == 0x05 { Some(A64Insn::Branch { link: sf, offset: sext_shl(26, bits(w, 25, 0), 2) }) }
    else if bits(w, 31, 24) == 0x54 && bits(w, 4, 4) == 0 { Some(A64Insn::BranchCond { cond: bits(w, 3, 0), offset: sext_shl(19, bits(w, 23, 5), 2) }) }
    else if bits(w, 30, 25) == 0x1a { Some(A64Insn::CmpBranch { sf, nonzero: bits(w, 24, 24) == 1, rt: rd, offset: sext_shl(19, bits(w, 23, 5), 2) }) }
    else if bits(w, 30, 25) == 0x1b { Some(A64Insn::TestBranch { nonzero: bits(w, 24, 24) == 1, rt: rd, bit: nat_lor(nat_shl(bits(w, 31, 31), 5), bits(w, 23, 19)), offset: sext_shl(14, bits(w, 18, 5), 2) }) }
    else if bits(w, 28, 24) == 0x10 { Some(A64Insn::Adr { page: sf, rd, offset: sext_shl(21, nat_lor(nat_shl(bits(w, 23, 5), 2), bits(w, 30, 29)), if sf { 12 } else { 0 }) }) }
    else if bits(w, 28, 23) == 0x22 { Some(A64Insn::AddSubImm { sf, sub: bits(w, 30, 30) == 1, set_flags: bits(w, 29, 29) == 1, rd, rn, imm: word((bits(w, 21, 10) * (if bits(w, 22, 22) == 1 { 4096 } else { 1 })) as Nat) }) }
    else if bits(w, 28, 24) == 0x0b && bits(w, 21, 21) == 0 { let (sh, amt) = (bits(w, 23, 22), bits(w, 15, 10)); if sh == 3 || (!sf && amt >= 32) { None } else { Some(A64Insn::AddSubShift { sf, sub: bits(w, 30, 30) == 1, set_flags: bits(w, 29, 29) == 1, rd, rn, rm, shift: decode_shift(sh), amount: amt }) } }
    else if bits(w, 28, 21) == 0x59 && bits(w, 12, 10) <= 4 { Some(A64Insn::AddSubExt { sf, sub: bits(w, 30, 30) == 1, set_flags: bits(w, 29, 29) == 1, rd, rn, rm, ext: decode_ext(bits(w, 15, 13)), amount: bits(w, 12, 10) }) }
    else if bits(w, 28, 23) == 0x24 { match decode_bitmask(sf, bits(w, 22, 22), bits(w, 21, 16), bits(w, 15, 10)) { Some(imm) => Some(A64Insn::LogicImm { sf, opc: bits(w, 30, 29), rd, rn, imm }), None => None } }
    else if bits(w, 28, 24) == 0x0a && (sf || bits(w, 15, 10) < 32) { Some(A64Insn::LogicReg { sf, opc: bits(w, 30, 29), inv_rm: bits(w, 21, 21) == 1, rd, rn, rm, shift: decode_shift(bits(w, 23, 22)), amount: bits(w, 15, 10) }) }
    else if bits(w, 28, 23) == 0x25 { let (opc, hw) = (bits(w, 30, 29), bits(w, 22, 21)); if opc == 1 || (!sf && hw >= 2) { None } else { Some(A64Insn::MovWide { sf, op: if opc == 0 { MovWideOp::Movn } else if opc == 2 { MovWideOp::Movz } else { MovWideOp::Movk }, rd, imm16: bits(w, 20, 5), hw }) } }
    else if bits(w, 28, 23) == 0x26 { let (opc, immr, imms) = (bits(w, 30, 29), bits(w, 21, 16), bits(w, 15, 10)); if opc == 3 || (bits(w, 22, 22) == 1) != sf || (!sf && (immr >= 32 || imms >= 32)) { None } else { Some(A64Insn::Bitfield { sf, op: if opc == 0 { BfmOp::Sbfm } else if opc == 1 { BfmOp::Bfm } else { BfmOp::Ubfm }, rd, rn, immr, imms }) } }
    else if bits(w, 30, 23) == 0x27 && bits(w, 21, 21) == 0 { let lsb = bits(w, 15, 10); if (bits(w, 22, 22) == 1) != sf || (!sf && lsb >= 32) { None } else { Some(A64Insn::Extr { sf, rd, rn, rm, lsb }) } }
    else if bits(w, 30, 21) == 0x2d6 && bits(w, 20, 16) == 0 { let opc = bits(w, 15, 10); if opc == 0 { Some(A64Insn::Data1 { sf, op: Data1Op::Rbit, rd, rn }) } else if (!sf && opc == 2) || (sf && opc == 3) { Some(A64Insn::Data1 { sf, op: Data1Op::Rev, rd, rn }) } else if opc == 4 { Some(A64Insn::Data1 { sf, op: Data1Op::Clz, rd, rn }) } else { None } }
    else if bits(w, 30, 21) == 0x0d6 {
        let opc = bits(w, 15, 10);
        let d2 = if opc == 2 { Some(Data2Op::UDiv) } else if opc == 3 { Some(Data2Op::SDiv) } else if opc == 8 { Some(Data2Op::Lslv) } else if opc == 9 { Some(Data2Op::Lsrv) } else if opc == 10 { Some(Data2Op::Asrv) } else if opc == 11 { Some(Data2Op::Rorv) } else if (!sf && (16 <= opc && opc <= 18)) || (sf && opc == 19) { Some(Data2Op::Crc32(decode_size2((opc - 16) as Nat))) } else if (!sf && (20 <= opc && opc <= 22)) || (sf && opc == 23) { Some(Data2Op::Crc32c(decode_size2((opc - 20) as Nat))) } else { None };
        match d2 { Some(op) => Some(A64Insn::Data2 { sf, op, rd, rn, rm }), None => None }
    } else if bits(w, 30, 24) == 0x1b {
        let (op31, o0, ra) = (bits(w, 23, 21), bits(w, 15, 15) == 1, bits(w, 14, 10));
        if op31 == 0 { Some(A64Insn::MulAdd { sf, sub: o0, rd, rn, rm, ra }) } else if sf && (op31 == 1 || op31 == 5) { Some(A64Insn::MulWide { signed: op31 == 1, high: false, sub: o0, rd, rn, rm, ra }) } else if sf && !o0 && ra == 31 && (op31 == 2 || op31 == 6) { Some(A64Insn::MulWide { signed: op31 == 2, high: true, sub: false, rd, rn, rm, ra }) } else { None }
    } else if bits(w, 29, 21) == 0x0d4 && bits(w, 11, 11) == 0 { Some(A64Insn::CondSel { sf, op: match (bits(w, 30, 30), bits(w, 10, 10)) { (0, 0) => CondSelOp::Sel, (0, 1) => CondSelOp::Inc, (1, 0) => CondSelOp::Inv, _ => CondSelOp::Neg }, rd, rn, rm, cond: bits(w, 15, 12) }) }
    else if bits(w, 29, 24) == 0x39 {
        let (sz_b, sz, off) = (bits(w, 31, 30), decode_size2(bits(w, 31, 30)), word(nat_shl(bits(w, 21, 10), bits(w, 31, 30))));
        match decode_ldst_opc(sz_b, bits(w, 23, 22)) { Some((true, _)) => Some(A64Insn::StoreImm { sz, mode: AddrMode::Offset, rt: rd, rn, offset: off }), Some((false, sign)) => Some(A64Insn::LoadImm { sz, sign, mode: AddrMode::Offset, rt: rd, rn, offset: off }), None => None }
    } else if bits(w, 29, 24) == 0x38 && bits(w, 21, 21) == 0 {
        let (sz_b, sz, kind) = (bits(w, 31, 30), decode_size2(bits(w, 31, 30)), bits(w, 11, 10));
        let mode_opt = if kind == 0 { Some(AddrMode::Offset) } else if kind == 1 { Some(AddrMode::PostIndex) } else if kind == 3 { Some(AddrMode::PreIndex) } else { None };
        match (mode_opt, decode_ldst_opc(sz_b, bits(w, 23, 22))) { (Some(mode), Some((is_store, sign))) => if kind != 0 && rn == rd && rn != 31 { None } else { let off = w_signed_imm(9, bits(w, 20, 12)); if is_store { Some(A64Insn::StoreImm { sz, mode, rt: rd, rn, offset: off }) } else { Some(A64Insn::LoadImm { sz, sign, mode, rt: rd, rn, offset: off }) } }, _ => None }
    } else if bits(w, 29, 24) == 0x38 && bits(w, 21, 21) == 1 && bits(w, 11, 10) == 2 {
        let (sz_b, sz, opt) = (bits(w, 31, 30), decode_size2(bits(w, 31, 30)), bits(w, 15, 13));
        if opt != 2 && opt != 3 && opt != 6 && opt != 7 { None } else { let scale = if bits(w, 12, 12) == 1 { sz_b } else { 0 }; match decode_ldst_opc(sz_b, bits(w, 23, 22)) { Some((true, _)) => Some(A64Insn::StoreReg { sz, rt: rd, rn, rm, ext: decode_ext(opt), scale }), Some((false, sign)) => Some(A64Insn::LoadReg { sz, sign, rt: rd, rn, rm, ext: decode_ext(opt), scale }), None => None } }
    } else if bits(w, 29, 25) == 0x14 {
        let (opc, kind, is_load, rt2) = (bits(w, 31, 30), bits(w, 24, 23), bits(w, 22, 22) == 1, bits(w, 14, 10));
        let mode_opt = if kind == 1 { Some(AddrMode::PostIndex) } else if kind == 2 { Some(AddrMode::Offset) } else if kind == 3 { Some(AddrMode::PreIndex) } else { None };
        let sz_opt = if opc == 0 { Some((Size::B32, 2 as Nat, false)) } else if opc == 1 && is_load { Some((Size::B32, 2 as Nat, true)) } else if opc == 2 { Some((Size::B64, 3 as Nat, false)) } else { None };
        let clash = (is_load && rd == rt2 && rd != 31) || ((kind == 1 || kind == 3) && rn != 31 && (rn == rd || rn == rt2));
        match (mode_opt, sz_opt) { (Some(mode), Some((sz, sh, signed64))) => if clash { None } else { let off = sext_shl(7, bits(w, 21, 15), sh); if is_load { Some(A64Insn::LoadPair { sz, signed64, mode, rt: rd, rt2, rn, offset: off }) } else { Some(A64Insn::StorePair { sz, mode, rt: rd, rt2, rn, offset: off }) } }, _ => None }
    } else { None }
}
/// Decodes one A64 instruction at byte offset `at` in `code`, always returning byte length `4` (`Isa::decode`).
pub open(pub) ghost fn decode(code: Seq<u8>, at: Nat) -> (out: Option<(A64Insn, Nat)>) ensures (match out { Some((_, len)) => len == 4 && at + 4 <= code.len(), None => true }) {
    if at + 4 > code.len() { None } else { match decode_word(((code[at] as u32) | ((code[at + 1] as u32) << 8u32)) | (((code[at + 2] as u32) << 16u32) | ((code[at + 3] as u32) << 24u32))) { Some(insn) => Some((insn, 4)), None => None } }
}
