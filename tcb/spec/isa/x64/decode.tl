//! Total x86-64 variable-length instruction decoder (`tcb/spec/isa/x64/decode.tl`).

use crate::spec::isa::x64::conv::{X64_RAX, X64_RCX};
use crate::spec::machine::state::Reg;
use crate::spec::machine::word::{Size, Word, w_signed_imm, word};

/// Primary binary ALU operation family (`0..=7`).
pub ghost enum X64Alu { Add, Or, Adc, Sbb, And, Sub, Xor, Cmp }
/// Shift / rotate operation family.
pub ghost enum X64Shift { Ror, Shl, Shr, Sar }
/// Deterministic bit-counting extension operation (`tzcnt`, `lzcnt`, `popcnt`).
pub ghost enum X64CntOp { Tzcnt, Lzcnt, Popcnt }
/// Effective memory address `[base + index * (1 << scale) + disp]` (or `[RIP_next + disp]` when `rip_rel`).
pub ghost struct X64Addr { pub base: Option<Reg>, pub index: Option<Reg>, pub scale: u8, pub disp: Word, pub rip_rel: bool }
/// Decoded x86-64 operand (register, memory effective address, or immediate word).
pub ghost enum X64Opnd { Reg(Reg), Mem(X64Addr), Imm(Word) }
/// Decoded x86-64 instruction payload.
pub ghost enum X64Kind {
    Nop, PushReg(Reg), PushImm(Word), PopReg(Reg), Leave, Ret, Syscall, Ud2, Rdtsc, CqoCdq(Size),
    Mov { sz: Size, dst: X64Opnd, src: X64Opnd }, MovExt { signed: bool, dst_sz: Size, src_sz: Size, dst: Reg, src: X64Opnd },
    Lea { sz: Size, dst: Reg, addr: X64Addr }, Alu { op: X64Alu, sz: Size, dst: X64Opnd, src: X64Opnd },
    Test { sz: Size, a: X64Opnd, b: X64Opnd }, Not { sz: Size, dst: X64Opnd }, Neg { sz: Size, dst: X64Opnd },
    Mul1 { signed: bool, sz: Size, src: X64Opnd }, Div1 { signed: bool, sz: Size, src: X64Opnd },
    Imul2 { sz: Size, dst: Reg, src: X64Opnd }, Imul3 { sz: Size, dst: Reg, src: X64Opnd, imm: Word },
    Shift { op: X64Shift, sz: Size, dst: X64Opnd, count: X64Opnd }, Setcc { cc: u8, dst: X64Opnd }, Cmovcc { cc: u8, sz: Size, dst: Reg, src: X64Opnd },
    JmpRel(Word), JmpInd(X64Opnd), Jcc { cc: u8, rel: Word }, CallRel(Word), CallInd(X64Opnd),
    Bswap { sz: Size, reg: Reg }, UnaryCnt { op: X64CntOp, sz: Size, dst: Reg, src: X64Opnd }, Crc32 { src_sz: Size, dst: Reg, src: X64Opnd },
}
/// Decoded x86-64 instruction paired with its exact byte length (`1 <= len <= 15`).
pub ghost struct X64Insn { pub kind: X64Kind, pub len: u8 }
/// Legacy/REX prefix state accumulated before an x86-64 primary opcode byte.
pub ghost struct Prefixes { pub p66: bool, pub pf2: bool, pub pf3: bool, pub has_rex: bool, pub rex: u8 }
/// Whether `REX.W` is set in `p`.
pub open(pub) ghost fn rex_w(p: &Prefixes) -> (w: bool) ensures !p.has_rex ==> !w { p.has_rex && ((p.rex >> 3u32) & 1u8) == 1u8 }
/// `REX.R << 3` (`0` or `8`).
pub open(pub) ghost fn rex_r(p: &Prefixes) -> (b: Nat) ensures b == 0 || b == 8 { if p.has_rex { (((p.rex >> 2u32) & 1u8) << 3u32) as Nat } else { 0 } }
/// `REX.X << 3` (`0` or `8`).
pub open(pub) ghost fn rex_x(p: &Prefixes) -> (b: Nat) ensures b == 0 || b == 8 { if p.has_rex { (((p.rex >> 1u32) & 1u8) << 3u32) as Nat } else { 0 } }
/// `REX.B << 3` (`0` or `8`).
pub open(pub) ghost fn rex_b(p: &Prefixes) -> (b: Nat) ensures b == 0 || b == 8 { if p.has_rex { ((p.rex & 1u8) << 3u32) as Nat } else { 0 } }
/// Operand width selected by `REX.W` and `0x66`.
pub open(pub) ghost fn op_size(p: &Prefixes) -> (sz: Size) ensures rex_w(p) ==> sz == Size::B64 { if rex_w(p) { Size::B64 } else if p.p66 { Size::B16 } else { Size::B32 } }
/// Rejects `AH`..`BH` high-byte encodings when no REX prefix is present.
pub open(pub) ghost fn ok_reg8(p: &Prefixes, r: Reg) -> (ok: bool) ensures p.has_rex ==> ok { p.has_rex || r < 4 }
/// Maps 3-bit ALU group index `k` (`0..=7`) to `X64Alu`.
pub open(pub) ghost fn alu_of(k: u8) -> (op: X64Alu) ensures k == 0u8 ==> op == X64Alu::Add { if k == 0u8 { X64Alu::Add } else if k == 1u8 { X64Alu::Or } else if k == 2u8 { X64Alu::Adc } else if k == 3u8 { X64Alu::Sbb } else if k == 4u8 { X64Alu::And } else if k == 5u8 { X64Alu::Sub } else if k == 6u8 { X64Alu::Xor } else { X64Alu::Cmp } }
/// Reads one byte at `pos`, advancing cursor to `pos + 1`.
pub open(pub) ghost fn read_u8(code: Seq<u8>, pos: Nat) -> (res: Option<(u8, Nat)>) ensures (match res { Some((_, p)) => p == pos + 1, None => true }) { if pos + 1 > code.len() { None } else { Some((code[pos], pos + 1)) } }
/// Reads little-endian `u16` at `pos`, advancing cursor to `pos + 2`.
pub open(pub) ghost fn read_u16(code: Seq<u8>, pos: Nat) -> (res: Option<(u16, Nat)>) ensures (match res { Some((_, p)) => p == pos + 2, None => true }) { if pos + 2 > code.len() { None } else { Some(((code[pos] as u16) | ((code[pos + 1] as u16) << 8u32), pos + 2)) } }
/// Reads little-endian `u32` at `pos`, advancing cursor to `pos + 4`.
pub open(pub) ghost fn read_u32(code: Seq<u8>, pos: Nat) -> (res: Option<(u32, Nat)>) ensures (match res { Some((_, p)) => p == pos + 4, None => true }) { if pos + 4 > code.len() { None } else { Some((((code[pos] as u32) | ((code[pos + 1] as u32) << 8u32)) | (((code[pos + 2] as u32) << 16u32) | ((code[pos + 3] as u32) << 24u32)), pos + 4)) } }
/// Reads little-endian `u64` at `pos`, advancing cursor to `pos + 8`.
pub open(pub) ghost fn read_u64(code: Seq<u8>, pos: Nat) -> (res: Option<(u64, Nat)>) ensures (match res { Some((_, p)) => p == pos + 8, None => true }) { match (read_u32(code, pos), read_u32(code, pos + 4)) { (Some((lo, _)), Some((hi, p2))) => Some(((lo as u64) | ((hi as u64) << 32u32), p2)), _ => None } }
/// Reads an `8`-, `16`-, or `32`-bit immediate at `pos` (32-bit sign-extended for `B64`).
pub open(pub) ghost fn read_imm_sext(code: Seq<u8>, pos: Nat, sz: Size) -> (res: Option<(Word, Nat)>) ensures (match res { Some((_, p)) => p > pos, None => true }) {
    match sz { Size::B8 => match read_u8(code, pos) { Some((v, p)) => Some((w_signed_imm(8, v as Nat), p)), None => None }, Size::B16 => match read_u16(code, pos) { Some((v, p)) => Some((w_signed_imm(16, v as Nat), p)), None => None }, Size::B32 | Size::B64 => match read_u32(code, pos) { Some((v, p)) => Some((w_signed_imm(32, v as Nat), p)), None => None } }
}
/// Parses up to `rem` legacy (`0x66`, `0xF2`, `0xF3`) and `REX` (`0x40..=0x4F`) prefixes.
pub open(pub) ghost fn parse_prefixes(code: Seq<u8>, pos: Nat, rem: Nat, acc: Prefixes) -> (res: Option<(Prefixes, Nat)>) ensures (match res { Some((_, p)) => p >= pos, None => true }) decreases rem {
    if rem == 0 || pos >= code.len() { Some((acc, pos)) } else {
        let b = code[pos];
        if acc.has_rex { if b == 0x66u8 || b == 0xf2u8 || b == 0xf3u8 || (0x40u8 <= b && b <= 0x4fu8) { None } else { Some((acc, pos)) } }
        else if b == 0x66u8 { parse_prefixes(code, pos + 1, (rem - 1) as Nat, Prefixes { p66: true, ..acc }) } else if b == 0xf2u8 && !acc.pf3 { parse_prefixes(code, pos + 1, (rem - 1) as Nat, Prefixes { pf2: true, ..acc }) }
        else if b == 0xf3u8 && !acc.pf2 { parse_prefixes(code, pos + 1, (rem - 1) as Nat, Prefixes { pf3: true, ..acc }) } else if 0x40u8 <= b && b <= 0x4fu8 { Some((Prefixes { has_rex: true, rex: b, ..acc }, pos + 1)) } else { Some((acc, pos)) }
    }
}
/// Decodes `ModR/M` + optional `SIB` + displacement starting at `pos`.
pub open(pub) ghost fn decode_modrm(code: Seq<u8>, pos: Nat, p: &Prefixes, rm_is_byte: bool) -> (res: Option<(Reg, X64Opnd, Nat)>) ensures (match res { Some((_, _, q)) => q > pos, None => true }) {
    let Some((mrm, p1)) = read_u8(code, pos) else { return None; };
    let (md, reg, rm_lo, rm_full) = ((mrm >> 6u32) & 3u8, (((mrm >> 3u32) & 7u8) as Nat) + rex_r(p), mrm & 7u8, ((mrm & 7u8) as Nat) + rex_b(p));
    if md == 3u8 { return if rm_is_byte && !ok_reg8(p, rm_full) { None } else { Some((reg, X64Opnd::Reg(rm_full), p1)) }; }
    if md == 0u8 && rm_lo == 5u8 { return match read_u32(code, p1) { Some((d32, p2)) => Some((reg, X64Opnd::Mem(X64Addr { base: None, index: None, scale: 0u8, disp: w_signed_imm(32, d32 as Nat), rip_rel: true }), p2)), None => None }; }
    if rm_lo == 4u8 {
        let Some((sib, p2)) = read_u8(code, p1) else { return None; };
        let (scale, idx_f, base_lo, base_f) = ((sib >> 6u32) & 3u8, (((sib >> 3u32) & 7u8) as Nat) + rex_x(p), sib & 7u8, ((sib & 7u8) as Nat) + rex_b(p));
        let index = if idx_f == 4 { None } else { Some(idx_f) };
        if md == 0u8 && base_lo == 5u8 { match read_u32(code, p2) { Some((d32, p3)) => Some((reg, X64Opnd::Mem(X64Addr { base: None, index, scale, disp: w_signed_imm(32, d32 as Nat), rip_rel: false }), p3)), None => None } }
        else if md == 0u8 { Some((reg, X64Opnd::Mem(X64Addr { base: Some(base_f), index, scale, disp: word(0), rip_rel: false }), p2)) }
        else if md == 1u8 { match read_u8(code, p2) { Some((d8, p3)) => Some((reg, X64Opnd::Mem(X64Addr { base: Some(base_f), index, scale, disp: w_signed_imm(8, d8 as Nat), rip_rel: false }), p3)), None => None } }
        else { match read_u32(code, p2) { Some((d32, p3)) => Some((reg, X64Opnd::Mem(X64Addr { base: Some(base_f), index, scale, disp: w_signed_imm(32, d32 as Nat), rip_rel: false }), p3)), None => None } }
    } else if md == 0u8 { Some((reg, X64Opnd::Mem(X64Addr { base: Some(rm_full), index: None, scale: 0u8, disp: word(0), rip_rel: false }), p1)) }
    else if md == 1u8 { match read_u8(code, p1) { Some((d8, p2)) => Some((reg, X64Opnd::Mem(X64Addr { base: Some(rm_full), index: None, scale: 0u8, disp: w_signed_imm(8, d8 as Nat), rip_rel: false }), p2)), None => None } }
    else { match read_u32(code, p1) { Some((d32, p2)) => Some((reg, X64Opnd::Mem(X64Addr { base: Some(rm_full), index: None, scale: 0u8, disp: w_signed_imm(32, d32 as Nat), rip_rel: false }), p2)), None => None } }
}
/// Decodes two-byte (`0x0F ...`) and three-byte (`0xF2 0x0F 0x38 ...`) x86-64 opcodes.
pub open(pub) ghost fn decode_0f(code: Seq<u8>, pos: Nat, p: &Prefixes) -> (res: Option<(X64Kind, Nat)>) ensures (match res { Some((_, q)) => q > pos, None => true }) {
    let sz = op_size(p);
    let Some((op2, p1)) = read_u8(code, pos) else { return None; };
    if p.pf2 {
        if op2 != 0x38u8 { None } else { match read_u8(code, p1) { Some((0xf0u8, p2)) => match decode_modrm(code, p2, p, true) { Some((reg, rm, p3)) => Some((X64Kind::Crc32 { src_sz: Size::B8, dst: reg, src: rm }, p3)), None => None }, Some((0xf1u8, p2)) => match decode_modrm(code, p2, p, false) { Some((reg, rm, p3)) => Some((X64Kind::Crc32 { src_sz: sz, dst: reg, src: rm }, p3)), None => None }, _ => None } }
    } else if p.pf3 {
        let cop_opt = if op2 == 0xb8u8 { Some(X64CntOp::Popcnt) } else if op2 == 0xbcu8 { Some(X64CntOp::Tzcnt) } else if op2 == 0xbdu8 { Some(X64CntOp::Lzcnt) } else { None };
        match (cop_opt, decode_modrm(code, p1, p, false)) { (Some(cop), Some((reg, rm, p2))) => Some((X64Kind::UnaryCnt { op: cop, sz, dst: reg, src: rm }, p2)), _ => None }
    } else if op2 == 0x05u8 { Some((X64Kind::Syscall, p1)) } else if op2 == 0x0bu8 { Some((X64Kind::Ud2, p1)) } else if op2 == 0x31u8 { Some((X64Kind::Rdtsc, p1)) }
    else if op2 == 0x1fu8 { match decode_modrm(code, p1, p, false) { Some((ext, _, p2)) => if (ext % 8) == 0 { Some((X64Kind::Nop, p2)) } else { None }, None => None } }
    else if 0x40u8 <= op2 && op2 <= 0x4fu8 { match decode_modrm(code, p1, p, false) { Some((reg, rm, p2)) => Some((X64Kind::Cmovcc { cc: op2 & 0xfu8, sz, dst: reg, src: rm }, p2)), None => None } }
    else if 0x80u8 <= op2 && op2 <= 0x8fu8 { match read_u32(code, p1) { Some((d32, p2)) => Some((X64Kind::Jcc { cc: op2 & 0xfu8, rel: w_signed_imm(32, d32 as Nat) }, p2)), None => None } }
    else if 0x90u8 <= op2 && op2 <= 0x9fu8 { match decode_modrm(code, p1, p, true) { Some((_, rm, p2)) => Some((X64Kind::Setcc { cc: op2 & 0xfu8, dst: rm }, p2)), None => None } }
    else if op2 == 0xafu8 { match decode_modrm(code, p1, p, false) { Some((reg, rm, p2)) => Some((X64Kind::Imul2 { sz, dst: reg, src: rm }, p2)), None => None } }
    else if op2 == 0xb6u8 || op2 == 0xb7u8 || op2 == 0xbeu8 || op2 == 0xbfu8 {
        let (is_b8, signed) = (op2 == 0xb6u8 || op2 == 0xbeu8, op2 == 0xbeu8 || op2 == 0xbfu8);
        match decode_modrm(code, p1, p, is_b8) { Some((reg, rm, p2)) => Some((X64Kind::MovExt { signed, dst_sz: sz, src_sz: if is_b8 { Size::B8 } else { Size::B16 }, dst: reg, src: rm }, p2)), None => None }
    } else if 0xc8u8 <= op2 && op2 <= 0xcfu8 && !p.p66 { Some((X64Kind::Bswap { sz: if rex_w(p) { Size::B64 } else { Size::B32 }, reg: ((op2 & 7u8) as Nat) + rex_b(p) }, p1)) } else { None }
}
/// Decodes primary opcode byte at `pos` under prefix state `p`.
pub open(pub) ghost fn decode_one(code: Seq<u8>, pos: Nat, p: &Prefixes) -> (res: Option<(X64Kind, Nat)>) ensures (match res { Some((_, q)) => q > pos, None => true }) {
    let sz = op_size(p);
    let Some((op, p1)) = read_u8(code, pos) else { return None; };
    if op == 0x0fu8 { decode_0f(code, p1, p) } else if p.pf2 || (p.pf3 && op != 0x90u8) { None } else if op == 0x90u8 && rex_b(p) == 0 { Some((X64Kind::Nop, p1)) }
    else if 0x50u8 <= op && op <= 0x57u8 { Some((X64Kind::PushReg(((op & 7u8) as Nat) + rex_b(p)), p1)) } else if 0x58u8 <= op && op <= 0x5fu8 { Some((X64Kind::PopReg(((op & 7u8) as Nat) + rex_b(p)), p1)) }
    else if op == 0x6au8 { match read_u8(code, p1) { Some((v, p2)) => Some((X64Kind::PushImm(w_signed_imm(8, v as Nat)), p2)), None => None } } else if op == 0x68u8 { match read_u32(code, p1) { Some((v, p2)) => Some((X64Kind::PushImm(w_signed_imm(32, v as Nat)), p2)), None => None } }
    else if op == 0xc9u8 { Some((X64Kind::Leave, p1)) } else if op == 0xc3u8 { Some((X64Kind::Ret, p1)) } else if op == 0x99u8 { Some((X64Kind::CqoCdq(sz), p1)) }
    else if op <= 0x3du8 && (op & 7u8) <= 5u8 {
        let (alu, form) = (alu_of((op >> 3u32) & 7u8), op & 7u8);
        if form == 4u8 { match read_u8(code, p1) { Some((v, p2)) => Some((X64Kind::Alu { op: alu, sz: Size::B8, dst: X64Opnd::Reg(X64_RAX), src: X64Opnd::Imm(word(v as Nat)) }, p2)), None => None } }
        else if form == 5u8 { match read_imm_sext(code, p1, sz) { Some((imm, p2)) => Some((X64Kind::Alu { op: alu, sz, dst: X64Opnd::Reg(X64_RAX), src: X64Opnd::Imm(imm) }, p2)), None => None } }
        else { let (is_b8, asz) = ((form & 1u8) == 0u8, if (form & 1u8) == 0u8 { Size::B8 } else { sz }); match decode_modrm(code, p1, p, is_b8) { Some((reg, rm, p2)) => if is_b8 && !ok_reg8(p, reg) { None } else if (form & 2u8) == 0u8 { Some((X64Kind::Alu { op: alu, sz: asz, dst: rm, src: X64Opnd::Reg(reg) }, p2)) } else { Some((X64Kind::Alu { op: alu, sz: asz, dst: X64Opnd::Reg(reg), src: rm }, p2)) }, None => None } }
    } else if op == 0x80u8 || op == 0x81u8 || op == 0x83u8 {
        let (is_b8, asz, isz) = (op == 0x80u8, if op == 0x80u8 { Size::B8 } else { sz }, if op == 0x81u8 { sz } else { Size::B8 });
        match decode_modrm(code, p1, p, is_b8) { Some((ext, rm, p2)) => match read_imm_sext(code, p2, isz) { Some((imm, p3)) => Some((X64Kind::Alu { op: alu_of(u8::narrow(ext % 8)), sz: asz, dst: rm, src: X64Opnd::Imm(imm) }, p3)), None => None }, None => None }
    } else if op == 0x84u8 || op == 0x85u8 { let is_b8 = op == 0x84u8; match decode_modrm(code, p1, p, is_b8) { Some((reg, rm, p2)) => if is_b8 && !ok_reg8(p, reg) { None } else { Some((X64Kind::Test { sz: if is_b8 { Size::B8 } else { sz }, a: rm, b: X64Opnd::Reg(reg) }, p2)) }, None => None } }
    else if op == 0xa8u8 || op == 0xa9u8 { let tsz = if op == 0xa8u8 { Size::B8 } else { sz }; match read_imm_sext(code, p1, tsz) { Some((imm, p2)) => Some((X64Kind::Test { sz: tsz, a: X64Opnd::Reg(X64_RAX), b: X64Opnd::Imm(imm) }, p2)), None => None } }
    else if op == 0x88u8 || op == 0x89u8 || op == 0x8au8 || op == 0x8bu8 { let (is_b8, msz) = ((op & 1u8) == 0u8, if (op & 1u8) == 0u8 { Size::B8 } else { sz }); match decode_modrm(code, p1, p, is_b8) { Some((reg, rm, p2)) => if is_b8 && !ok_reg8(p, reg) { None } else if (op & 2u8) == 0u8 { Some((X64Kind::Mov { sz: msz, dst: rm, src: X64Opnd::Reg(reg) }, p2)) } else { Some((X64Kind::Mov { sz: msz, dst: X64Opnd::Reg(reg), src: rm }, p2)) }, None => None } }
    else if 0xb0u8 <= op && op <= 0xb7u8 { let r = ((op & 7u8) as Nat) + rex_b(p); if !ok_reg8(p, r) { None } else { match read_u8(code, p1) { Some((v, p2)) => Some((X64Kind::Mov { sz: Size::B8, dst: X64Opnd::Reg(r), src: X64Opnd::Imm(word(v as Nat)) }, p2)), None => None } } }
    else if 0xb8u8 <= op && op <= 0xbfu8 {
        let r = ((op & 7u8) as Nat) + rex_b(p);
        if rex_w(p) { match read_u64(code, p1) { Some((v, p2)) => Some((X64Kind::Mov { sz: Size::B64, dst: X64Opnd::Reg(r), src: X64Opnd::Imm(word(v as Nat)) }, p2)), None => None } } else if p.p66 { match read_u16(code, p1) { Some((v, p2)) => Some((X64Kind::Mov { sz: Size::B16, dst: X64Opnd::Reg(r), src: X64Opnd::Imm(word(v as Nat)) }, p2)), None => None } } else { match read_u32(code, p1) { Some((v, p2)) => Some((X64Kind::Mov { sz: Size::B32, dst: X64Opnd::Reg(r), src: X64Opnd::Imm(word(v as Nat)) }, p2)), None => None } }
    } else if op == 0xc6u8 || op == 0xc7u8 { let (is_b8, msz) = (op == 0xc6u8, if op == 0xc6u8 { Size::B8 } else { sz }); match decode_modrm(code, p1, p, is_b8) { Some((ext, rm, p2)) => if (ext % 8) != 0 { None } else { match read_imm_sext(code, p2, msz) { Some((imm, p3)) => Some((X64Kind::Mov { sz: msz, dst: rm, src: X64Opnd::Imm(imm) }, p3)), None => None } }, None => None } }
    else if op == 0x63u8 && rex_w(p) { match decode_modrm(code, p1, p, false) { Some((reg, rm, p2)) => Some((X64Kind::MovExt { signed: true, dst_sz: Size::B64, src_sz: Size::B32, dst: reg, src: rm }, p2)), None => None } }
    else if op == 0x8du8 && !p.p66 { match decode_modrm(code, p1, p, false) { Some((reg, X64Opnd::Mem(addr), p2)) => Some((X64Kind::Lea { sz, dst: reg, addr }, p2)), _ => None } }
    else if op == 0x69u8 || op == 0x6bu8 { match decode_modrm(code, p1, p, false) { Some((reg, rm, p2)) => match read_imm_sext(code, p2, if op == 0x69u8 { sz } else { Size::B8 }) { Some((imm, p3)) => Some((X64Kind::Imul3 { sz, dst: reg, src: rm, imm }, p3)), None => None }, None => None } }
    else if op == 0xc0u8 || op == 0xc1u8 || (0xd0u8 <= op && op <= 0xd3u8) {
        let (is_b8, ssz) = ((op & 1u8) == 0u8, if (op & 1u8) == 0u8 { Size::B8 } else { sz });
        match decode_modrm(code, p1, p, is_b8) {
            Some((ext_r, rm, p2)) => {
                let ext = ext_r % 8;
                let sop_opt = if ext == 1 { Some(X64Shift::Ror) } else if ext == 4 { Some(X64Shift::Shl) } else if ext == 5 { Some(X64Shift::Shr) } else if ext == 7 { Some(X64Shift::Sar) } else { None };
                match sop_opt { None => None, Some(sop) => if op <= 0xc1u8 { match read_u8(code, p2) { Some((k, p3)) => Some((X64Kind::Shift { op: sop, sz: ssz, dst: rm, count: X64Opnd::Imm(word(k as Nat)) }, p3)), None => None } } else if op <= 0xd1u8 { Some((X64Kind::Shift { op: sop, sz: ssz, dst: rm, count: X64Opnd::Imm(word(1)) }, p2)) } else { Some((X64Kind::Shift { op: sop, sz: ssz, dst: rm, count: X64Opnd::Reg(X64_RCX) }, p2)) } }
            }
            None => None,
        }
    } else if op == 0xf6u8 || op == 0xf7u8 {
        let (is_b8, usz, wide_ok) = (op == 0xf6u8, if op == 0xf6u8 { Size::B8 } else { sz }, op == 0xf7u8 && !p.p66);
        match decode_modrm(code, p1, p, is_b8) { Some((ext_r, rm, p2)) => match ext_r % 8 { 0 => match read_imm_sext(code, p2, usz) { Some((imm, p3)) => Some((X64Kind::Test { sz: usz, a: rm, b: X64Opnd::Imm(imm) }, p3)), None => None }, 2 => Some((X64Kind::Not { sz: usz, dst: rm }, p2)), 3 => Some((X64Kind::Neg { sz: usz, dst: rm }, p2)), 4 => if wide_ok { Some((X64Kind::Mul1 { signed: false, sz: usz, src: rm }, p2)) } else { None }, 5 => if wide_ok { Some((X64Kind::Mul1 { signed: true, sz: usz, src: rm }, p2)) } else { None }, 6 => if wide_ok { Some((X64Kind::Div1 { signed: false, sz: usz, src: rm }, p2)) } else { None }, 7 => if wide_ok { Some((X64Kind::Div1 { signed: true, sz: usz, src: rm }, p2)) } else { None }, _ => None }, None => None }
    } else if 0x70u8 <= op && op <= 0x7fu8 { match read_u8(code, p1) { Some((d8, p2)) => Some((X64Kind::Jcc { cc: op & 0xfu8, rel: w_signed_imm(8, d8 as Nat) }, p2)), None => None } }
    else if op == 0xebu8 { match read_u8(code, p1) { Some((d8, p2)) => Some((X64Kind::JmpRel(w_signed_imm(8, d8 as Nat)), p2)), None => None } } else if op == 0xe9u8 { match read_u32(code, p1) { Some((d32, p2)) => Some((X64Kind::JmpRel(w_signed_imm(32, d32 as Nat)), p2)), None => None } } else if op == 0xe8u8 { match read_u32(code, p1) { Some((d32, p2)) => Some((X64Kind::CallRel(w_signed_imm(32, d32 as Nat)), p2)), None => None } }
    else if op == 0xffu8 { match decode_modrm(code, p1, p, false) { Some((ext, rm, p2)) => if (ext % 8) == 2 { Some((X64Kind::CallInd(rm), p2)) } else if (ext % 8) == 4 { Some((X64Kind::JmpInd(rm), p2)) } else { None }, None => None } } else { None }
}
/// Decodes one variable-length x86-64 instruction at `at`, enforcing `1 <= len <= 15` (`Isa::decode`).
pub open(pub) ghost fn decode(code: Seq<u8>, at: Nat) -> (out: Option<(X64Insn, Nat)>) ensures (match out { Some((insn, len)) => 1 <= len && len <= 15 && (insn.len as Nat) == len && at + len <= code.len(), None => true }) {
    let Some((p, p_op)) = parse_prefixes(code, at, 4, Prefixes { p66: false, pf2: false, pf3: false, has_rex: false, rex: 0u8 }) else { return None; };
    let Some((kind, p_end)) = decode_one(code, p_op, &p) else { return None; };
    if p_end > at && p_end <= code.len() && (p_end - at) <= 15 { let len = (p_end - at) as Nat; Some((X64Insn { kind, len: u8::narrow(len) }, len)) } else { None }
}
