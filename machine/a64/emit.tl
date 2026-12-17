//! Untrusted AArch64 (A64) machine-code encoder verified by `layout_check` decode-and-compare
//! (`machine/a64/emit.tl`).
//!
//! Implements:
//! - Range-checked 32-bit A64 instruction word encoders (never silently masking out-of-range
//!   immediates or branch displacements; every emitted byte sequence is
//!   re-decoded and verified by `pcb::layout::layout::layout_check::<A64Isa>`);
//! - Emits relocatable per-function code bytes, symbolic relocation requests (`bl`, `adrp`,
//!   `add :lo12:`, `ldr :lo12:`, `abs64`), out-of-line `brk #imm16` trap stubs, and the exec
//!   `LayoutWitnessX` mirror (`#[quote_of(pcb::layout::isa::LayoutWitness)]`) fed to
//!   `door::certify_bytes::<A64Isa>`.

use crate::a64::dialect::{A64CondX, A64PhysD, A64PhysOpX, A64SelOpX, REG_SP, REG_X0};
use crate::a64::frame::FrameLayout;
use crate::a64::probes::{PROBE_WORD_STR_SP_U32, emit_probe_prologue_words, plan_probe_prologue};
use crate::a64::trap::{PendingTrapSite, TrapSiteEntryX, TrapTable, emit_trap_stubs};
use crate::mir::dialect::MirOpX;
use derive::copy::derive;
use derive::quote::quote_of;
use door::api::Quote;
use ir::dialect::{Bin, CmpRel, FunId, Radix, Sg, Tree, Val, W, tree_entries_sorted};
use ir::fun::{Callee, FunArena, Inst, Opnd, Term};
use ir::pass::PassRow;
use ir::prog::MachIfaces;
use lang::bool::bool;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::drop::Drop;
use lang::int::{i32, i64, u8, u16, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::trap::TrapKind;
use pcb::corelang::ext::Exts;
use pcb::corelang::trace::Oracle;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::default::Default;
use std::hash::Hash;

// ---- Encoding Errors, Relocations & `LayoutWitnessX` ------------------------------------------------

/// Errors returned by the untrusted A64 encoder (every range violation fails explicitly rather
/// than silently masking bits).
#[derive(Copy, Clone, Eq, Ord, Hash)]
pub enum EmitErr {
    /// Register index outside `0..=31`.
    InvalidRegister(u32),
    /// Immediate operand out of architectural encoding range.
    ImmOutOfRange(i32),
    /// Relative branch or call offset outside `imm19` / `imm26` range or not 4-byte aligned.
    BranchOutOfRange(i32),
    /// Memory byte offset is not aligned to access width or exceeds scaled `imm12` range.
    UnalignedOffset(u32),
    /// Encountered a physical operation without an A64 encoding rule.
    UnsupportedOp,
    /// Target basic block ID was not assigned a code offset.
    UnresolvedBlock(u32),
    /// Trap stub table emission failed.
    TrapTableFailed,
}

/// Relocation kinds emitted by the A64 encoder and checked at link time by `pcb::layout::link::link_check`.
#[derive(Copy, Clone, Eq, Ord, Hash)]
pub enum A64RelocKind {
    /// 26-bit PC-relative direct call (`bl sym`).
    Bl26,
    /// 26-bit PC-relative tail jump (`b sym`).
    B26,
    /// 21-bit PC-relative page address (`adrp xd, sym`).
    AdrpPage21,
    /// Low 12-bit page offset in `add xd, xn, :lo12:sym`.
    AddLo12,
    /// Low 12-bit scaled page offset in `ldr xt, [xn, :lo12:sym]`.
    LdrLo12,
    /// Full 64-bit absolute pointer entry in data/rodata.
    Abs64,
}

/// Symbolic relocation attached to an emitted instruction word before linking.
#[derive(Copy, Clone, Eq, Ord, Hash)]
pub struct RelocRequest {
    /// Byte offset inside the function's code buffer (`% 4 == 0`).
    pub pc_off: u32,
    /// Relocation kind verified by `link_check`.
    pub kind: A64RelocKind,
    /// Target callee (internal `FunId` or imported `ExternId`).
    pub target: Callee,
    /// Signed addend in bytes.
    pub addend: i32,
}

/// Executable mirror of `pcb::layout::isa::LayoutWitness`.
///
/// Field layout matches `pcb::layout::isa::LayoutWitness` 1-to-1 so `#[derive(Quote)]` emits
/// `Radix` and balanced `Tree` literals for `door::certify_bytes::<A64Isa>`.
#[derive(Clone, Eq, Default, Quote)]
#[quote_of(pcb::layout::isa::LayoutWitness)]
pub struct LayoutWitnessX {
    /// Function identifier verified by this layout witness.
    pub fid: FunId,
    /// Executable (`RX`) segment index in `Image.segments` (`0` in per-function object slice).
    pub seg_idx: u32,
    /// Starting byte offset of the function's code slice within `seg_idx`.
    pub code_off: u32,
    /// Byte length of the function's code slice (`% 4 == 0`).
    pub code_len: u32,
    /// Dense map from block ID to byte offset relative to `code_off`.
    pub blk_offsets: Radix<u32>,
    /// Sorted map from relative trap-stub `brk` byte offset to `TrapSiteEntryX`.
    pub trap_sites: Tree<u32, TrapSiteEntryX>,
}

impl Drop for LayoutWitnessX {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let LayoutWitnessX {
            fid: _,
            seg_idx: _,
            code_off: _,
            code_len: _,
            blk_offsets,
            trap_sites,
        } = self;
        let _ = (blk_offsets, trap_sites);
    }
}

/// Emitted relocatable A64 machine code for one physical function, paired with its relocations,
/// layout witness, trap table, and certified frame layout.
#[derive(Clone, Eq)]
pub struct EmittedFun {
    /// Compiled function identifier.
    pub fid: FunId,
    /// Little-endian 32-bit A64 instruction bytes (`code.len() % 4 == 0`).
    pub code: Vec<u8>,
    /// Symbolic relocations targeting callees and constants.
    pub relocs: Vec<RelocRequest>,
    /// Decode-and-compare layout witness.
    pub witness: LayoutWitnessX,
    /// Function-local PC-to-`(fun, site)` trap table.
    pub trap_table: TrapTable,
    /// Certified stack frame layout for `FrameTable`.
    pub frame: FrameLayout,
}

impl Drop for EmittedFun {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let EmittedFun {
            fid: _,
            code,
            relocs,
            witness,
            trap_table,
            frame,
        } = self;
        let _ = (code, relocs, witness, trap_table, frame);
    }
}

// ---- Exact Range-Checked 32-Bit A64 Word Encoders (`MirA64.lean`, `tcb/spec/isa/a64/decode.tl`) --

/// Encodes A64 `nop` (`0xd503_201f`).
pub open(pub) fn encode_nop() -> (w: u32)
    ensures w == 0xd503_201fu32
{
    0xd503_201fu32
}

/// Encodes A64 `ret` (`ret x30`, `0xd65f_03c0`).
pub open(pub) fn encode_ret() -> (w: u32)
    ensures w == 0xd65f_03c0u32
{
    0xd65f_03c0u32
}

/// Encodes A64 `svc #imm16` (`0xd400_0001 | (imm16 << 5)`).
pub open(pub) fn encode_svc(imm16: u16) -> (w: u32)
    ensures (w & 0xffe0_001fu32) == 0xd400_0001u32
        && ((w >> 5u32) & 0xffffu32) == (imm16 as u32)
{
    0xd400_0001u32 | ((imm16 as u32) << 5u32)
}

/// Encodes A64 `brk #imm16` (`0xd420_0000 | (imm16 << 5)`).
pub open(pub) fn encode_brk(imm16: u16) -> (w: u32)
    ensures (w & 0xffe0_001fu32) == 0xd420_0000u32
        && ((w >> 5u32) & 0xffffu32) == (imm16 as u32)
{
    0xd420_0000u32 | ((imm16 as u32) << 5u32)
}

/// Encodes A64 `mrs x_rt, cntvct_el0` (`0xd53b_e040 | rt`).
pub open(pub) fn encode_mrs_cntvct(rt: u32) -> (r: Result<u32, EmitErr>)
    ensures match r {
        Result::Ok(w) => rt < 32u32 && (w & 0xffff_ffe0u32) == 0xd53b_e040u32,
        Result::Err(_) => rt >= 32u32,
    }
{
    if rt >= 32u32 {
        Result::Err(EmitErr::InvalidRegister(rt))
    } else {
        Result::Ok(0xd53b_e040u32 | rt)
    }
}

/// Encodes A64 unconditional PC-relative branch `b rel_words` (range-checked signed 26-bit).
pub open(pub) fn encode_b(rel_words: i32) -> (r: Result<u32, EmitErr>)
    ensures match r {
        Result::Ok(w) => (w & 0xfc00_0000u32) == 0x1400_0000u32,
        Result::Err(_) => true,
    }
{
    if rel_words < -33_554_432i32 || rel_words > 33_554_431i32 {
        Result::Err(EmitErr::BranchOutOfRange(rel_words))
    } else {
        Result::Ok(0x1400_0000u32 | (rel_words.cast_unsigned() & 0x03ff_ffffu32))
    }
}

/// Encodes A64 direct PC-relative call `bl rel_words` (range-checked signed 26-bit).
pub open(pub) fn encode_bl(rel_words: i32) -> (r: Result<u32, EmitErr>)
    ensures match r {
        Result::Ok(w) => (w & 0xfc00_0000u32) == 0x9400_0000u32,
        Result::Err(_) => true,
    }
{
    if rel_words < -33_554_432i32 || rel_words > 33_554_431i32 {
        Result::Err(EmitErr::BranchOutOfRange(rel_words))
    } else {
        Result::Ok(0x9400_0000u32 | (rel_words.cast_unsigned() & 0x03ff_ffffu32))
    }
}

/// Encodes A64 indirect register call `blr x_rn` (`0xd63f_0000 | (rn << 5)`).
pub open(pub) fn encode_blr(rn: u32) -> (r: Result<u32, EmitErr>)
    ensures match r {
        Result::Ok(w) => rn < 32u32 && (w & 0xffff_fc1fu32) == 0xd63f_0000u32,
        Result::Err(_) => rn >= 32u32,
    }
{
    if rn >= 32u32 {
        Result::Err(EmitErr::InvalidRegister(rn))
    } else {
        Result::Ok(0xd63f_0000u32 | (rn << 5u32))
    }
}

/// Encodes A64 conditional PC-relative branch `b.cond rel_words` (range-checked signed 19-bit).
pub open(pub) fn encode_b_cond(cond: A64CondX, rel_words: i32) -> (r: Result<u32, EmitErr>)
    ensures match r {
        Result::Ok(w) => (w & 0xff00_0010u32) == 0x5400_0000u32 && (w & 0xfu32) == cond.code(),
        Result::Err(_) => true,
    }
{
    if rel_words < -262_144i32 || rel_words > 262_143i32 {
        Result::Err(EmitErr::BranchOutOfRange(rel_words))
    } else {
        Result::Ok(0x5400_0000u32 | ((rel_words.cast_unsigned() & 0x0007_ffffu32) << 5u32) | cond.code())
    }
}

/// Encodes A64 `adrp xd, #0` (`0x9000_0000 | rd`, patched via `A64RelocKind::AdrpPage21`).
pub open(pub) fn encode_adrp(rd: u32) -> (r: Result<u32, EmitErr>)
    ensures match r {
        Result::Ok(w) => rd < 32u32 && (w & 0xffff_ffe0u32) == 0x9000_0000u32,
        Result::Err(_) => rd >= 32u32,
    }
{
    if rd >= 32u32 {
        Result::Err(EmitErr::InvalidRegister(rd))
    } else {
        Result::Ok(0x9000_0000u32 | rd)
    }
}

/// Encodes A64 `add`/`adds`/`sub`/`subs rd, rn, #imm12[, lsl #12]` (range-checked `imm12 < 4096`).
pub open(pub) fn encode_add_sub_imm(
    w: W,
    is_sub: bool,
    set_flags: bool,
    rd: u32,
    rn: u32,
    imm12: u32,
    sh12: bool,
) -> (r: Result<u32, EmitErr>)
    ensures match r {
        Result::Ok(word) => rd < 32u32
            && rn < 32u32
            && imm12 < 4096u32
            && (word & 0x1f80_0000u32) == 0x1100_0000u32,
        Result::Err(_) => true,
    }
{
    if rd >= 32u32 {
        return Result::Err(EmitErr::InvalidRegister(rd));
    }
    if rn >= 32u32 {
        return Result::Err(EmitErr::InvalidRegister(rn));
    }
    if imm12 >= 4096u32 {
        return Result::Err(EmitErr::ImmOutOfRange(imm12.cast_signed()));
    }
    let sf: u32 = match w {
        W::W64 => 1u32 << 31u32,
        W::W32 => 0u32,
        _ => return Result::Err(EmitErr::UnsupportedOp),
    };
    let op_bit: u32 = if is_sub { 1u32 << 30u32 } else { 0u32 };
    let s_bit: u32 = if set_flags { 1u32 << 29u32 } else { 0u32 };
    let sh_bit: u32 = if sh12 { 1u32 << 22u32 } else { 0u32 };
    Result::Ok(sf | op_bit | s_bit | 0x1100_0000u32 | sh_bit | (imm12 << 10u32) | (rn << 5u32) | rd)
}

/// Encodes A64 unsigned-offset load or store `ldr`/`str rt, [rn, #byte_off]` (range- and
/// alignment-checked against width `w`).
pub open(pub) fn encode_ldst_uoff(
    w: W,
    is_load: bool,
    rt: u32,
    rn: u32,
    byte_off: u32,
) -> (r: Result<u32, EmitErr>)
    ensures match r {
        Result::Ok(word) => rt < 32u32 && rn < 32u32 && (word & 0x3f00_0000u32) == 0x3900_0000u32,
        Result::Err(_) => true,
    }
{
    if rt >= 32u32 {
        return Result::Err(EmitErr::InvalidRegister(rt));
    }
    if rn >= 32u32 {
        return Result::Err(EmitErr::InvalidRegister(rn));
    }
    let (sz_bits, stride): (u32, u32) = match w {
        W::W8 => (0u32, 1u32),
        W::W16 => (1u32 << 30u32, 2u32),
        W::W32 => (2u32 << 30u32, 4u32),
        W::W64 => (3u32 << 30u32, 8u32),
    };
    if (byte_off % stride) != 0u32 {
        return Result::Err(EmitErr::UnalignedOffset(byte_off));
    }
    let imm12 = byte_off / stride;
    if imm12 >= 4096u32 {
        return Result::Err(EmitErr::ImmOutOfRange(byte_off.cast_signed()));
    }
    let opc: u32 = if is_load { 1u32 << 22u32 } else { 0u32 };
    Result::Ok(sz_bits | 0x3900_0000u32 | opc | (imm12 << 10u32) | (rn << 5u32) | rt)
}

/// Encodes A64 `movz rd, #imm16, lsl #(hw * 16)` (range-checked `hw < 4` for 64-bit, `hw < 2` for 32-bit).
pub open(pub) fn encode_movz(w: W, rd: u32, imm16: u16, hw: u32) -> (r: Result<u32, EmitErr>)
    ensures match r {
        Result::Ok(word) => rd < 32u32 && (word & 0x1f80_0000u32) == 0x1280_0000u32,
        Result::Err(_) => true,
    }
{
    if rd >= 32u32 {
        return Result::Err(EmitErr::InvalidRegister(rd));
    }
    let (sf, max_hw): (u32, u32) = match w {
        W::W64 => (1u32 << 31u32, 4u32),
        W::W32 => (0u32, 2u32),
        _ => return Result::Err(EmitErr::UnsupportedOp),
    };
    if hw >= max_hw {
        return Result::Err(EmitErr::ImmOutOfRange(hw.cast_signed()));
    }
    Result::Ok(sf | 0x5280_0000u32 | (hw << 21u32) | ((imm16 as u32) << 5u32) | rd)
}

/// Encodes A64 register-register ALU instruction (`add`/`sub`/`and`/`orr`/`eor`) or flag-setting
/// `adds`/`subs`/`ands` (`set_flags == true`), plus unflagged `mul`/`udiv`/`sdiv`/`lslv`/`lsrv`/`asrv`
/// matching `tcb/spec/isa/a64/decode.tl` bit-for-bit.
pub fn encode_alu_reg_signed(
    w: W,
    op: Bin,
    is_signed: bool,
    set_flags: bool,
    rd: u32,
    rn: u32,
    rm: u32,
) -> (r: Result<u32, EmitErr>)
    ensures match r {
        Result::Ok(_) => rd < 32u32 && rn < 32u32 && rm < 32u32,
        Result::Err(_) => true,
    }
{
    if rd >= 32u32 {
        return Result::Err(EmitErr::InvalidRegister(rd));
    }
    if rn >= 32u32 {
        return Result::Err(EmitErr::InvalidRegister(rn));
    }
    if rm >= 32u32 {
        return Result::Err(EmitErr::InvalidRegister(rm));
    }
    let sf: u32 = match w {
        W::W64 => 1u32 << 31u32,
        W::W32 => 0u32,
        _ => return Result::Err(EmitErr::UnsupportedOp),
    };
    let s_bit: u32 = if set_flags { 1u32 << 29u32 } else { 0u32 };
    match op {
        Bin::Add => Result::Ok(sf | s_bit | 0x0b00_0000u32 | (rm << 16u32) | (rn << 5u32) | rd),
        Bin::Sub => {
            Result::Ok(sf | (1u32 << 30u32) | s_bit | 0x0b00_0000u32 | (rm << 16u32) | (rn << 5u32) | rd)
        }
        Bin::And => {
            let opc: u32 = if set_flags { 3u32 << 29u32 } else { 0u32 };
            Result::Ok(sf | opc | 0x0a00_0000u32 | (rm << 16u32) | (rn << 5u32) | rd)
        }
        Bin::Or => {
            if set_flags {
                Result::Err(EmitErr::UnsupportedOp)
            } else {
                Result::Ok(sf | (1u32 << 29u32) | 0x0a00_0000u32 | (rm << 16u32) | (rn << 5u32) | rd)
            }
        }
        Bin::Xor => {
            if set_flags {
                Result::Err(EmitErr::UnsupportedOp)
            } else {
                Result::Ok(sf | (2u32 << 29u32) | 0x0a00_0000u32 | (rm << 16u32) | (rn << 5u32) | rd)
            }
        }
        Bin::Mul => {
            if set_flags {
                Result::Err(EmitErr::UnsupportedOp)
            } else {
                encode_madd_msub(w, false, rd, rn, rm, 31u32)
            }
        }
        Bin::Div => {
            if set_flags {
                Result::Err(EmitErr::UnsupportedOp)
            } else if is_signed {
                // `sdiv rd, rn, rm` (`bits(30,21) == 0x0d6`, `opc == 3`)
                Result::Ok(sf | 0x1ac0_0c00u32 | (rm << 16u32) | (rn << 5u32) | rd)
            } else {
                // `udiv rd, rn, rm` (`bits(30,21) == 0x0d6`, `opc == 2`)
                Result::Ok(sf | 0x1ac0_0800u32 | (rm << 16u32) | (rn << 5u32) | rd)
            }
        }
        Bin::Shl => {
            if set_flags {
                Result::Err(EmitErr::UnsupportedOp)
            } else {
                // `lslv rd, rn, rm` (`bits(30,21) == 0x0d6`, `opc == 8`)
                Result::Ok(sf | 0x1ac0_2000u32 | (rm << 16u32) | (rn << 5u32) | rd)
            }
        }
        Bin::Shr => {
            if set_flags {
                Result::Err(EmitErr::UnsupportedOp)
            } else if is_signed {
                // `asrv rd, rn, rm` (`bits(30,21) == 0x0d6`, `opc == 10`)
                Result::Ok(sf | 0x1ac0_2800u32 | (rm << 16u32) | (rn << 5u32) | rd)
            } else {
                // `lsrv rd, rn, rm` (`bits(30,21) == 0x0d6`, `opc == 9`)
                Result::Ok(sf | 0x1ac0_2400u32 | (rm << 16u32) | (rn << 5u32) | rd)
            }
        }
        Bin::Rem => Result::Err(EmitErr::UnsupportedOp),
    }
}

/// Encodes A64 register-register ALU instruction (unsigned `udiv`/`lsrv` default; see
/// `encode_alu_reg_signed` for signed `sdiv`/`asrv`).
pub fn encode_alu_reg(
    w: W,
    op: Bin,
    set_flags: bool,
    rd: u32,
    rn: u32,
    rm: u32,
) -> (r: Result<u32, EmitErr>)
    ensures match r {
        Result::Ok(_) => rd < 32u32 && rn < 32u32 && rm < 32u32,
        Result::Err(_) => true,
    }
{
    encode_alu_reg_signed(w, op, false, set_flags, rd, rn, rm)
}

/// Encodes A64 widening/high-half multiply (`smull`/`umull`/`smulh`/`umulh`, `ra == 31`)
/// matching `tcb/spec/isa/a64/decode.tl:91-93`.
pub fn encode_mul_wide(
    signed: bool,
    high: bool,
    rd: u32,
    rn: u32,
    rm: u32,
) -> (r: Result<u32, EmitErr>)
    ensures match r {
        Result::Ok(_) => rd < 32u32 && rn < 32u32 && rm < 32u32,
        Result::Err(_) => true,
    }
{
    if rd >= 32u32 {
        return Result::Err(EmitErr::InvalidRegister(rd));
    }
    if rn >= 32u32 {
        return Result::Err(EmitErr::InvalidRegister(rn));
    }
    if rm >= 32u32 {
        return Result::Err(EmitErr::InvalidRegister(rm));
    }
    let op31: u32 = match (signed, high) {
        (true, false) => 1u32,
        (true, true) => 2u32,
        (false, false) => 5u32,
        (false, true) => 6u32,
    };
    Result::Ok(0x9b00_7c00u32 | (op31 << 21u32) | (rm << 16u32) | (rn << 5u32) | rd)
}

/// Encodes A64 `madd` / `msub rd, rn, rm, ra` (`bits(30,24) == 0x1b`, `op31 == 0`).
pub fn encode_madd_msub(w: W, is_sub: bool, rd: u32, rn: u32, rm: u32, ra: u32) -> (r: Result<u32, EmitErr>)
    ensures match r {
        Result::Ok(_) => rd < 32u32 && rn < 32u32 && rm < 32u32 && ra < 32u32,
        Result::Err(_) => true,
    }
{
    if rd >= 32u32 {
        return Result::Err(EmitErr::InvalidRegister(rd));
    }
    if rn >= 32u32 {
        return Result::Err(EmitErr::InvalidRegister(rn));
    }
    if rm >= 32u32 {
        return Result::Err(EmitErr::InvalidRegister(rm));
    }
    if ra >= 32u32 {
        return Result::Err(EmitErr::InvalidRegister(ra));
    }
    let sf: u32 = match w {
        W::W64 => 1u32 << 31u32,
        W::W32 => 0u32,
        _ => return Result::Err(EmitErr::UnsupportedOp),
    };
    let o0: u32 = if is_sub { 1u32 << 15u32 } else { 0u32 };
    Result::Ok(sf | 0x1b00_0000u32 | (rm << 16u32) | o0 | (ra << 10u32) | (rn << 5u32) | rd)
}

/// Encodes A64 single-source bit instruction (`clz` or `rbit`, `bits(30,21) == 0x2d6`).
pub fn encode_bit_data1(w: W, is_clz: bool, rd: u32, rn: u32) -> (r: Result<u32, EmitErr>)
    ensures match r {
        Result::Ok(_) => rd < 32u32 && rn < 32u32,
        Result::Err(_) => true,
    }
{
    if rd >= 32u32 {
        return Result::Err(EmitErr::InvalidRegister(rd));
    }
    if rn >= 32u32 {
        return Result::Err(EmitErr::InvalidRegister(rn));
    }
    let sf: u32 = match w {
        W::W64 => 1u32 << 31u32,
        W::W32 => 0u32,
        _ => return Result::Err(EmitErr::UnsupportedOp),
    };
    let opc: u32 = if is_clz { 4u32 << 10u32 } else { 0u32 };
    Result::Ok(sf | 0x5ac0_0000u32 | opc | (rn << 5u32) | rd)
}

/// Encodes A64 `crc32{b,h,w,x}` (`castagnoli == false`) or `crc32c{b,h,w,x}` (`castagnoli == true`)
/// matching `tcb/spec/isa/a64/decode.tl` (`bits(30,21) == 0x0d6`, `opc in 16..=23`).
pub fn encode_crc32(w: W, castagnoli: bool, rd: u32, rn: u32, rm: u32) -> (r: Result<u32, EmitErr>)
    ensures match r {
        Result::Ok(_) => rd < 32u32 && rn < 32u32 && rm < 32u32,
        Result::Err(_) => true,
    }
{
    if rd >= 32u32 {
        return Result::Err(EmitErr::InvalidRegister(rd));
    }
    if rn >= 32u32 {
        return Result::Err(EmitErr::InvalidRegister(rn));
    }
    if rm >= 32u32 {
        return Result::Err(EmitErr::InvalidRegister(rm));
    }
    let (sf, sz_opc): (u32, u32) = match w {
        W::W8 => (0u32, 0u32),
        W::W16 => (0u32, 1u32),
        W::W32 => (0u32, 2u32),
        W::W64 => (1u32 << 31u32, 3u32),
    };
    let base_opc: u32 = if castagnoli { 20u32 } else { 16u32 };
    let opc = base_opc + sz_opc;
    Result::Ok(sf | 0x1ac0_0000u32 | (rm << 16u32) | (opc << 10u32) | (rn << 5u32) | rd)
}

/// Encodes A64 inverted-operand logical register ops (`bic`/`orn`/`eon`, `inv_rm == 1`).
fn encode_logic_inv_reg(w: W, opc: u32, rd: u32, rn: u32, rm: u32) -> Result<u32, EmitErr> {
    if rd >= 32u32 {
        return Result::Err(EmitErr::InvalidRegister(rd));
    }
    if rn >= 32u32 {
        return Result::Err(EmitErr::InvalidRegister(rn));
    }
    if rm >= 32u32 {
        return Result::Err(EmitErr::InvalidRegister(rm));
    }
    let sf: u32 = match w {
        W::W64 => 1u32 << 31u32,
        W::W32 => 0u32,
        _ => return Result::Err(EmitErr::UnsupportedOp),
    };
    Result::Ok(sf | (opc << 29u32) | 0x0a20_0000u32 | (rm << 16u32) | (rn << 5u32) | rd)
}

/// Encodes A64 `csel` (`is_inc = false`) / `csinc` (`is_inc = true`) matching `decode.tl:94`.
pub fn encode_cond_sel(w: W, is_inc: bool, cond: A64CondX, rd: u32, rn: u32, rm: u32) -> Result<u32, EmitErr> {
    if rd >= 32u32 {
        return Result::Err(EmitErr::InvalidRegister(rd));
    }
    if rn >= 32u32 {
        return Result::Err(EmitErr::InvalidRegister(rn));
    }
    if rm >= 32u32 {
        return Result::Err(EmitErr::InvalidRegister(rm));
    }
    let sf: u32 = match w {
        W::W64 => 1u32 << 31u32,
        W::W32 => 0u32,
        _ => return Result::Err(EmitErr::UnsupportedOp),
    };
    let o2: u32 = if is_inc { 1u32 << 10u32 } else { 0u32 };
    Result::Ok(
        sf | 0x1a80_0000u32 | (rm << 16u32) | (cond.code() << 12u32) | o2 | (rn << 5u32) | rd,
    )
}

/// Encodes A64 shifted-register `add`/`adds`/`sub`/`subs rd, rn, rm, <shift> #imm6`
/// (`shift`: `0 = lsl`, `1 = lsr`, `2 = asr`; matches `MirA64.lean::a64DecodeWord`).
pub fn encode_alu_reg_shifted(
    w: W,
    is_sub: bool,
    set_flags: bool,
    rd: u32,
    rn: u32,
    rm: u32,
    shift: u32,
    imm6: u32,
) -> Result<u32, EmitErr> {
    if rd >= 32u32 { return Result::Err(EmitErr::InvalidRegister(rd)); }
    if rn >= 32u32 { return Result::Err(EmitErr::InvalidRegister(rn)); }
    if rm >= 32u32 { return Result::Err(EmitErr::InvalidRegister(rm)); }
    if shift >= 3u32 || imm6 >= 64u32 {
        return Result::Err(EmitErr::ImmOutOfRange(imm6.cast_signed()));
    }
    let sf: u32 = match w {
        W::W64 => 1u32 << 31u32,
        W::W32 => 0u32,
        _ => return Result::Err(EmitErr::UnsupportedOp),
    };
    let op_bit: u32 = if is_sub { 1u32 << 30u32 } else { 0u32 };
    let s_bit: u32 = if set_flags { 1u32 << 29u32 } else { 0u32 };
    Result::Ok(
        sf | op_bit | s_bit | 0x0b00_0000u32
            | (shift << 22u32) | (rm << 16u32) | (imm6 << 10u32) | (rn << 5u32) | rd,
    )
}

/// Encodes A64 compare-and-branch `cbz` (`is_nz = false`) / `cbnz` (`is_nz = true`)
/// matching `MirA64.lean::a64DecodeWord` (range-checked signed 19-bit word offset).
pub fn encode_cbz_cbnz(w: W, is_nz: bool, rt: u32, rel_words: i32) -> Result<u32, EmitErr> {
    if rt >= 32u32 { return Result::Err(EmitErr::InvalidRegister(rt)); }
    if rel_words < -262_144i32 || rel_words > 262_143i32 {
        return Result::Err(EmitErr::BranchOutOfRange(rel_words));
    }
    let sf: u32 = match w {
        W::W64 => 1u32 << 31u32,
        W::W32 => 0u32,
        _ => return Result::Err(EmitErr::UnsupportedOp),
    };
    let nz: u32 = if is_nz { 1u32 << 24u32 } else { 0u32 };
    Result::Ok(sf | 0x3400_0000u32 | nz | ((rel_words.cast_unsigned() & 0x0007_ffffu32) << 5u32) | rt)
}

/// Encodes A64 register-offset load/store `ldr`/`str rt, [rn, rm{, lsl #scale}]`
/// matching `MirA64.lean::a64DecodeWord` (`option = 0b011` LSL).
pub fn encode_ldst_reg(
    w: W,
    is_load: bool,
    rt: u32,
    rn: u32,
    rm: u32,
    scaled: bool,
) -> Result<u32, EmitErr> {
    if rt >= 32u32 { return Result::Err(EmitErr::InvalidRegister(rt)); }
    if rn >= 32u32 { return Result::Err(EmitErr::InvalidRegister(rn)); }
    if rm >= 32u32 { return Result::Err(EmitErr::InvalidRegister(rm)); }
    let sz: u32 = match w {
        W::W8 => 0u32,
        W::W16 => 1u32 << 30u32,
        W::W32 => 2u32 << 30u32,
        W::W64 => 3u32 << 30u32,
    };
    let opc: u32 = if is_load { 1u32 << 22u32 } else { 0u32 };
    let s_bit: u32 = if scaled { 1u32 << 12u32 } else { 0u32 };
    Result::Ok(sz | 0x3820_6800u32 | opc | (rm << 16u32) | s_bit | (rn << 5u32) | rt)
}

/// Encodes A64 register move `mov rd, rm` (`orr rd, xzr, rm`).
pub fn encode_mov_reg(w: W, rd: u32, rm: u32) -> Result<u32, EmitErr> {
    encode_alu_reg(w, Bin::Or, false, rd, 31u32, rm)
}

/// Encodes A64 `movk rd, #imm16, lsl #(hw * 16)`.
pub fn encode_movk(w: W, rd: u32, imm16: u16, hw: u32) -> Result<u32, EmitErr> {
    if rd >= 32u32 { return Result::Err(EmitErr::InvalidRegister(rd)); }
    let (sf, max_hw): (u32, u32) = match w {
        W::W64 => (1u32 << 31u32, 4u32),
        W::W32 => (0u32, 2u32),
        _ => return Result::Err(EmitErr::UnsupportedOp),
    };
    if hw >= max_hw { return Result::Err(EmitErr::ImmOutOfRange(hw.cast_signed())); }
    Result::Ok(sf | 0x7280_0000u32 | (hw << 21u32) | ((imm16 as u32) << 5u32) | rd)
}

/// Encodes A64 `movn rd, #imm16, lsl #(hw * 16)`.
pub fn encode_movn(w: W, rd: u32, imm16: u16, hw: u32) -> Result<u32, EmitErr> {
    if rd >= 32u32 { return Result::Err(EmitErr::InvalidRegister(rd)); }
    let (sf, max_hw): (u32, u32) = match w {
        W::W64 => (1u32 << 31u32, 4u32),
        W::W32 => (0u32, 2u32),
        _ => return Result::Err(EmitErr::UnsupportedOp),
    };
    if hw >= max_hw { return Result::Err(EmitErr::ImmOutOfRange(hw.cast_signed())); }
    Result::Ok(sf | 0x1280_0000u32 | (hw << 21u32) | ((imm16 as u32) << 5u32) | rd)
}

/// Encodes A64 64-bit `stp`/`ldp rt1, rt2, [rn, #imm7*8]` (`mode`: `0` = signed-offset, `1` = post-index, `2` = pre-index).
pub fn encode_stp_ldp(
    is_load: bool,
    mode: u32,
    rt1: u32,
    rt2: u32,
    rn: u32,
    imm7_words: i32,
) -> Result<u32, EmitErr> {
    if rt1 >= 32u32 { return Result::Err(EmitErr::InvalidRegister(rt1)); }
    if rt2 >= 32u32 { return Result::Err(EmitErr::InvalidRegister(rt2)); }
    if rn >= 32u32 { return Result::Err(EmitErr::InvalidRegister(rn)); }
    if imm7_words < -64i32 || imm7_words > 63i32 {
        return Result::Err(EmitErr::ImmOutOfRange(imm7_words));
    }
    let base: u32 = match mode {
        1u32 => 0xa880_0000u32,
        2u32 => 0xa980_0000u32,
        _ => 0xa900_0000u32,
    };
    let l_bit: u32 = if is_load { 1u32 << 22u32 } else { 0u32 };
    let imm7: u32 = imm7_words.cast_unsigned() & 0x7fu32;
    Result::Ok(base | l_bit | (imm7 << 15u32) | (rt2 << 10u32) | (rn << 5u32) | rt1)
}

/// Encodes A64 unscaled signed-offset load/store `ldur`/`stur rt, [rn, #simm9]`.
pub fn encode_ldur_stur(w: W, is_load: bool, rt: u32, rn: u32, simm9: i32) -> Result<u32, EmitErr> {
    if rt >= 32u32 { return Result::Err(EmitErr::InvalidRegister(rt)); }
    if rn >= 32u32 { return Result::Err(EmitErr::InvalidRegister(rn)); }
    if simm9 < -256i32 || simm9 > 255i32 {
        return Result::Err(EmitErr::ImmOutOfRange(simm9));
    }
    let sz: u32 = match w {
        W::W8 => 0u32,
        W::W16 => 1u32 << 30u32,
        W::W32 => 2u32 << 30u32,
        W::W64 => 3u32 << 30u32,
    };
    let opc: u32 = if is_load { 1u32 << 22u32 } else { 0u32 };
    let imm9: u32 = simm9.cast_unsigned() & 0x1ffu32;
    Result::Ok(sz | 0x3800_0000u32 | opc | (imm9 << 12u32) | (rn << 5u32) | rt)
}

/// Encodes A64 `ubfm` (`is_signed = false`) or `sbfm` (`is_signed = true`) for immediate shifts & sign/zero extension.
pub fn encode_bitfield(w: W, is_signed: bool, rd: u32, rn: u32, immr: u32, imms: u32) -> Result<u32, EmitErr> {
    if rd >= 32u32 { return Result::Err(EmitErr::InvalidRegister(rd)); }
    if rn >= 32u32 { return Result::Err(EmitErr::InvalidRegister(rn)); }
    let (sf, n_bit): (u32, u32) = match w {
        W::W64 => (1u32 << 31u32, 1u32 << 22u32),
        W::W32 => (0u32, 0u32),
        _ => return Result::Err(EmitErr::UnsupportedOp),
    };
    let opc: u32 = if is_signed { 0u32 } else { 2u32 << 29u32 };
    Result::Ok(sf | opc | 0x1300_0000u32 | n_bit | ((immr & 0x3fu32) << 16u32) | ((imms & 0x3fu32) << 10u32) | (rn << 5u32) | rd)
}

/// Encodes A64 logical right shift by immediate `lsr rd, rn, #sh` (`ubfm`).
pub fn encode_lsr_imm(w: W, rd: u32, rn: u32, sh: u32) -> Result<u32, EmitErr> {
    let imms = match w { W::W64 => 63u32, _ => 31u32 };
    encode_bitfield(w, false, rd, rn, sh, imms)
}

/// Encodes A64 logical left shift by immediate `lsl rd, rn, #sh` (`ubfm`).
pub fn encode_lsl_imm(w: W, rd: u32, rn: u32, sh: u32) -> Result<u32, EmitErr> {
    let bits = match w { W::W64 => 64u32, _ => 32u32 };
    let immr = (bits - (sh % bits)) % bits;
    let imms = (bits - 1u32) - (sh % bits);
    encode_bitfield(w, false, rd, rn, immr, imms)
}

/// Encodes A64 sign-extend (`sxtb`/`sxth`/`sxtw`) or zero-extend (`uxtb`/`uxth`) from `src_w` into 64-bit `rd`.
pub fn encode_extend(src_w: W, is_signed: bool, rd: u32, rn: u32) -> Result<u32, EmitErr> {
    let imms: u32 = match src_w {
        W::W8 => 7u32,
        W::W16 => 15u32,
        W::W32 => 31u32,
        W::W64 => return encode_mov_reg(W::W64, rd, rn),
    };
    if is_signed {
        encode_bitfield(W::W64, true, rd, rn, 0u32, imms)
    } else if src_w == W::W32 {
        // 32-bit `mov wd, wn` zero-extends into 64-bit `xd`.
        encode_mov_reg(W::W32, rd, rn)
    } else {
        encode_bitfield(W::W32, false, rd, rn, 0u32, imms)
    }
}

/// Normalizes sub-word logical widths `W8`/`W16` up to `W32` for A64 ALU/load encodings.
fn normalize_a64_w(w: W) -> W {
    match w {
        W::W64 => W::W64,
        _ => W::W32,
    }
}

/// Maps an `Opnd<A64PhysD>` to a physical GPR index in `0..=28` (fixing `Res(k)` offset by `param_cnt`).
fn opnd_to_gpr_with_base<Wo: Oracle, X: Exts>(
    opnd: &Opnd<A64PhysD<Wo, X>>,
    param_cnt: u32,
    fallback: u32,
) -> u32 {
    match opnd {
        Opnd::Param(k) => *k % 29u32,
        Opnd::Res(k) => param_cnt.wrapping_add(*k) % 29u32,
        Opnd::Lit(_) => fallback,
    }
}

/// Emits a 64-bit immediate load `movz` (+ `movk`s) into `rd`.
pub fn emit_mov_imm64(words: &mut Vec<u32>, rd: u32, val: u64) -> Result<(), EmitErr> with Alloc {
    let w0 = encode_movz(W::W64, rd, u16::truncate(val), 0u32)?;
    words.push(w0);
    for hw in 1u32..4u32 {
        let chunk = u16::truncate(val >> (hw * 16u32));
        if chunk != 0u16 {
            words.push(encode_movk(W::W64, rd, chunk, hw)?);
        }
    }
    Result::Ok(())
}

/// Materializes an operand into a physical register (emitting `movz`/`movk` into `scratch` if `Lit`).
fn materialize_opnd_with_base<Wo: Oracle, X: Exts>(
    words: &mut Vec<u32>,
    opnd: &Opnd<A64PhysD<Wo, X>>,
    param_cnt: u32,
    scratch: u32,
) -> Result<u32, EmitErr> with Alloc {
    match opnd {
        Opnd::Param(k) => Result::Ok(*k % 29u32),
        Opnd::Res(k) => Result::Ok(param_cnt.wrapping_add(*k) % 29u32),
        Opnd::Lit(v) => {
            let imm: u64 = match v {
                Val::Unit => 0u64,
                Val::Bool(b) => if *b { 1u64 } else { 0u64 },
                Val::Word(_, n) => *n,
                Val::Ptr(p) => *p,
                _ => 0u64,
            };
            emit_mov_imm64(words, scratch, imm)?;
            Result::Ok(scratch)
        }
    }
}

/// Emits the epilogue restoring callee-saved registers and `sp` prior to `ret` or tail call.
fn emit_epilogue(words: &mut Vec<u32>, frame: &FrameLayout) -> Result<(), EmitErr> with Alloc {
    if frame.is_frameless_leaf || frame.frame_bytes == 0u32 {
        return Result::Ok(());
    }
    let saves = frame.callee_save.save_slots.as_slice();
    for si in 0usize..saves.len() {
        let (reg, off) = saves[si];
        let w = encode_ldst_uoff(W::W64, true, reg, REG_SP, off)?;
        words.push(w);
    }
    let mut rem = frame.frame_bytes;
    while rem >= 4096u32
        decreases rem
    {
        let pages = rem / 4096u32;
        let step_pages = if pages > 4095u32 { 4095u32 } else { pages };
        let w = encode_add_sub_imm(W::W64, false, false, REG_SP, REG_SP, step_pages, true)?;
        words.push(w);
        rem -= step_pages * 4096u32;
    }
    if rem > 0u32 {
        let w = encode_add_sub_imm(W::W64, false, false, REG_SP, REG_SP, rem, false)?;
        words.push(w);
    }
    Result::Ok(())
}

/// Maps `CmpRel` + signedness `Sg` to its architectural `A64CondX` branch condition.
fn cmp_rel_to_cond(rel: CmpRel, sg: Sg) -> A64CondX {
    match (rel, sg) {
        (CmpRel::Eq, _) => A64CondX::Eq,
        (CmpRel::Ne, _) => A64CondX::Ne,
        (CmpRel::Lt, Sg::U) => A64CondX::Cc,
        (CmpRel::Le, Sg::U) => A64CondX::Ls,
        (CmpRel::Lt, Sg::S) => A64CondX::Lt,
        (CmpRel::Le, Sg::S) => A64CondX::Le,
    }
}

/// Appends one 32-bit A64 word in little-endian byte order to `buf`.
pub fn append_word_le(buf: &mut Vec<u8>, word: u32) with Alloc
    ensures buf.len() == old(buf).len() + 4usize
{
    buf.push(u8::truncate(word));
    buf.push(u8::truncate(word >> 8u32));
    buf.push(u8::truncate(word >> 16u32));
    buf.push(u8::truncate(word >> 24u32));
}

// ---- `A64Emitter`: Function Machine-Code Emission ---------------------------------------------------

/// Untrusted AArch64 machine-code emitter producing relocatable bytes and `LayoutWitnessX` for
/// `layout_check::<A64Isa>` verification.
pub struct A64Emitter {
    /// Whether to emit 4 KB probe prologues whenever `frame.needs_probe` holds.
    pub emit_probes: bool,
}

impl Default for A64Emitter {
    open(pub) fn default() -> (e: A64Emitter)
        ensures e.emit_probes
    {
        A64Emitter { emit_probes: true }
    }
}

impl A64Emitter {
    /// Emits A64 machine code, relocations, out-of-line `brk #imm16` trap stubs, and the
    /// `LayoutWitnessX` for physical function `fp`.
    pub fn emit_function<Wo: Oracle, X: Exts>(
        &self,
        fid: FunId,
        fp: &FunArena<A64PhysD<Wo, X>>,
        frame: FrameLayout,
        ifaces: &MachIfaces,
    ) -> (r: Result<EmittedFun, EmitErr>) with PassRow
        requires tree_entries_sorted(fp.blocks.view())
        ensures match r {
            Result::Ok(em) => em.fid == fid
                && (em.code.len() % 4usize) == 0usize
                && (em.witness.code_len as usize) == em.code.len(),
            Result::Err(_) => true,
        }
    {
        let _ = ifaces;
        let mut words: Vec<u32> = Vec::new();
        let mut relocs: Vec<RelocRequest> = Vec::new();
        // Block branch patch entries: (word_idx, target_blk_id, Option<A64CondX>)
        let mut blk_patches: Vec<(usize, u32, Option<A64CondX>)> = Vec::new();
        // Trap stub branch patch entries: (word_idx, pending_trap_idx, Option<A64CondX>)
        let mut trap_patches: Vec<(usize, usize, Option<A64CondX>)> = Vec::new();
        let mut pending_traps: Vec<PendingTrapSite> = Vec::new();
        // Start synthetic TrapIf site IDs strictly above any explicit `Term::Trap(tc)` site ID
        // in `fp` so `emit_trap_stubs` never collides on duplicate `brk #imm16` immediates.
        let mut next_trap_site: u32 = 0u32;
        let pre_blks = fp.blocks.as_slice();
        for bi in 0usize..pre_blks.len() {
            if let Term::Trap(tc) = &pre_blks[bi].1.term {
                if tc.site >= next_trap_site {
                    next_trap_site = tc.site.wrapping_add(1u32);
                }
            }
        }

        // 1. Emit function prologue (stack allocation, optional 4 KiB probes, callee-save stores).
        if !frame.is_frameless_leaf && frame.frame_bytes > 0u32 {
            if self.emit_probes && frame.needs_probe {
                let plan = plan_probe_prologue(frame.frame_bytes);
                let probe_words = emit_probe_prologue_words(plan);
                for pi in 0usize..probe_words.len() {
                    words.push(probe_words[pi]);
                }
            } else if frame.frame_bytes < 4096u32 {
                let w = encode_add_sub_imm(
                    W::W64,
                    true,
                    false,
                    REG_SP,
                    REG_SP,
                    frame.frame_bytes,
                    false,
                )?;
                words.push(w);
            } else if frame.frame_bytes == 4096u32 {
                let w = encode_add_sub_imm(W::W64, true, false, REG_SP, REG_SP, 1u32, true)?;
                words.push(w);
            } else {
                return Result::Err(EmitErr::ImmOutOfRange(frame.frame_bytes.cast_signed()));
            }
            let saves = frame.callee_save.save_slots.as_slice();
            for si in 0usize..saves.len() {
                let (reg, off) = saves[si];
                let w = encode_ldst_uoff(W::W64, false, reg, REG_SP, off)?;
                words.push(w);
            }
        }

        // 2. Emit every basic block in sorted block-ID order, recording block byte offsets.
        let blks = fp.blocks.as_slice();
        let mut blk_offset_map: Vec<(u32, u32)> = Vec::with_capacity(blks.len());
        let mut blk_offsets: Radix<u32> = Radix::new();

        for bi in 0usize..blks.len() {
            let blk_id = blks[bi].0;
            let blk = &blks[bi].1;
            let blk_byte_off = u32::truncate(words.len()) * 4u32;
            blk_offset_map.push((blk_id, blk_byte_off));
            while blk_offsets.len() < (blk_id as usize)
                invariant blk_offsets.len() <= (blk_id as usize)
                decreases (blk_id as usize) - blk_offsets.len()
            {
                let _ = blk_offsets.push(0u32);
            }
            if blk_offsets.len() == (blk_id as usize) {
                let _ = blk_offsets.push(blk_byte_off);
            } else {
                let _ = blk_offsets.set(blk_id as usize, blk_byte_off);
            }

            let param_cnt: u32 = u32::truncate(blk.params.len());
            let mut next_res_slot: u32 = param_cnt;
            for ai in 0usize..blk.body.len() {
                let inst = &blk.body[ai].0;
                let res_count = u32::truncate(blk.body[ai].1.len());
                let rd = next_res_slot % 29u32;

                match inst {
                    Inst::Op(phys_op, args) => match *phys_op {
                        A64PhysOpX::ProbeTouch(_) => {
                            words.push(PROBE_WORD_STR_SP_U32);
                        }
                        A64PhysOpX::LdrPhys(w, base_reg, byte_off) => {
                            if byte_off < 0i64 || byte_off > (u32::MAX as i64) {
                                return Result::Err(EmitErr::ImmOutOfRange(i32::truncate(byte_off)));
                            }
                            let word = encode_ldst_uoff(
                                normalize_a64_w(w),
                                true,
                                rd,
                                base_reg,
                                u32::narrow(byte_off),
                            )?;
                            words.push(word);
                        }
                        A64PhysOpX::StrPhys(w, base_reg, byte_off) => {
                            if byte_off < 0i64 || byte_off > (u32::MAX as i64) {
                                return Result::Err(EmitErr::ImmOutOfRange(i32::truncate(byte_off)));
                            }
                            let rt = if !args.is_empty() {
                                materialize_opnd_with_base(&mut words, &args[0usize], param_cnt, 16u32)?
                            } else {
                                REG_X0
                            };
                            let word = encode_ldst_uoff(
                                normalize_a64_w(w),
                                false,
                                rt,
                                base_reg,
                                u32::narrow(byte_off),
                            )?;
                            words.push(word);
                        }
                        A64PhysOpX::TrapIf(kind, abort_opt) => {
                            let abort_u16 = match abort_opt {
                                Option::Some(c) => Option::Some(u16::truncate(c)),
                                Option::None => kind.abort_code(),
                            };
                            let site_id = next_trap_site;
                            next_trap_site = next_trap_site.wrapping_add(1u32);
                            let pend_idx = pending_traps.len();
                            pending_traps.push(PendingTrapSite {
                                fun: fid,
                                site: site_id,
                                kind,
                                abort_x0: abort_u16,
                            });
                            if !args.is_empty() {
                                let cond_r = materialize_opnd_with_base(&mut words, &args[0usize], param_cnt, 16u32)?;
                                let cmp_w =
                                    encode_add_sub_imm(W::W64, true, true, 31u32, cond_r, 0u32, false)?;
                                words.push(cmp_w);
                            }
                            let br_idx = words.len();
                            words.push(encode_b_cond(A64CondX::Ne, 0i32)?);
                            trap_patches.push((br_idx, pend_idx, Option::Some(A64CondX::Ne)));
                        }
                        A64PhysOpX::Sel(sel_op) => match sel_op {
                            A64SelOpX::AddsTrap(sg, w) => {
                                let rn = if !args.is_empty() {
                                    materialize_opnd_with_base(&mut words, &args[0usize], param_cnt, 16u32)?
                                } else {
                                    0u32
                                };
                                let rm = if args.len() >= 2usize {
                                    materialize_opnd_with_base(&mut words, &args[1usize], param_cnt, 17u32)?
                                } else {
                                    1u32
                                };
                                let add_w =
                                    encode_alu_reg(normalize_a64_w(w), Bin::Add, true, rd, rn, rm)?;
                                words.push(add_w);
                                let trap_cond = match sg {
                                    Sg::U => A64CondX::Cs,
                                    Sg::S => A64CondX::Vs,
                                };
                                let site_id = next_trap_site;
                                next_trap_site = next_trap_site.wrapping_add(1u32);
                                let pend_idx = pending_traps.len();
                                pending_traps.push(PendingTrapSite {
                                    fun: fid,
                                    site: site_id,
                                    kind: TrapKind::Overflow,
                                    abort_x0: Option::None,
                                });
                                let br_idx = words.len();
                                words.push(encode_b_cond(trap_cond, 0i32)?);
                                trap_patches.push((br_idx, pend_idx, Option::Some(trap_cond)));
                            }
                            A64SelOpX::SubsTrap(sg, w) => {
                                let rn = if !args.is_empty() {
                                    materialize_opnd_with_base(&mut words, &args[0usize], param_cnt, 16u32)?
                                } else {
                                    0u32
                                };
                                let rm = if args.len() >= 2usize {
                                    materialize_opnd_with_base(&mut words, &args[1usize], param_cnt, 17u32)?
                                } else {
                                    1u32
                                };
                                let sub_w =
                                    encode_alu_reg(normalize_a64_w(w), Bin::Sub, true, rd, rn, rm)?;
                                words.push(sub_w);
                                let trap_cond = match sg {
                                    Sg::U => A64CondX::Cc,
                                    Sg::S => A64CondX::Vs,
                                };
                                let site_id = next_trap_site;
                                next_trap_site = next_trap_site.wrapping_add(1u32);
                                let pend_idx = pending_traps.len();
                                pending_traps.push(PendingTrapSite {
                                    fun: fid,
                                    site: site_id,
                                    kind: TrapKind::Overflow,
                                    abort_x0: Option::None,
                                });
                                let br_idx = words.len();
                                words.push(encode_b_cond(trap_cond, 0i32)?);
                                trap_patches.push((br_idx, pend_idx, Option::Some(trap_cond)));
                            }
                            A64SelOpX::Madd(w) | A64SelOpX::Msub(w) => {
                                let rn = if !args.is_empty() {
                                    materialize_opnd_with_base(&mut words, &args[0usize], param_cnt, 16u32)?
                                } else {
                                    0u32
                                };
                                let rm = if args.len() >= 2usize {
                                    materialize_opnd_with_base(&mut words, &args[1usize], param_cnt, 17u32)?
                                } else {
                                    1u32
                                };
                                let ra = if args.len() >= 3usize {
                                    materialize_opnd_with_base(&mut words, &args[2usize], param_cnt, 15u32)?
                                } else {
                                    31u32
                                };
                                let is_sub = match sel_op {
                                    A64SelOpX::Msub(_) => true,
                                    _ => false,
                                };
                                let mw = encode_madd_msub(normalize_a64_w(w), is_sub, rd, rn, rm, ra)?;
                                words.push(mw);
                            }
                            A64SelOpX::Bic(w) | A64SelOpX::Orn(w) | A64SelOpX::Eon(w) => {
                                let rn = if !args.is_empty() {
                                    materialize_opnd_with_base(&mut words, &args[0usize], param_cnt, 16u32)?
                                } else {
                                    0u32
                                };
                                let rm = if args.len() >= 2usize {
                                    materialize_opnd_with_base(&mut words, &args[1usize], param_cnt, 17u32)?
                                } else {
                                    1u32
                                };
                                let opc: u32 = match sel_op {
                                    A64SelOpX::Bic(_) => 0u32,
                                    A64SelOpX::Orn(_) => 1u32,
                                    _ => 2u32,
                                };
                                let lw = encode_logic_inv_reg(normalize_a64_w(w), opc, rd, rn, rm)?;
                                words.push(lw);
                            }
                            A64SelOpX::Clz(w) => {
                                let rn = if !args.is_empty() {
                                    materialize_opnd_with_base(&mut words, &args[0usize], param_cnt, 16u32)?
                                } else {
                                    0u32
                                };
                                words.push(encode_bit_data1(normalize_a64_w(w), true, rd, rn)?);
                            }
                            A64SelOpX::Rbit(w) => {
                                let rn = if !args.is_empty() {
                                    materialize_opnd_with_base(&mut words, &args[0usize], param_cnt, 16u32)?
                                } else {
                                    0u32
                                };
                                words.push(encode_bit_data1(normalize_a64_w(w), false, rd, rn)?);
                            }
                            A64SelOpX::Crc32(w) | A64SelOpX::Crc32c(w) => {
                                let rn = if !args.is_empty() {
                                    materialize_opnd_with_base(&mut words, &args[0usize], param_cnt, 16u32)?
                                } else {
                                    0u32
                                };
                                let rm = if args.len() >= 2usize {
                                    materialize_opnd_with_base(&mut words, &args[1usize], param_cnt, 17u32)?
                                } else {
                                    1u32
                                };
                                let castagnoli = match sel_op {
                                    A64SelOpX::Crc32c(_) => true,
                                    _ => false,
                                };
                                words.push(encode_crc32(w, castagnoli, rd, rn, rm)?);
                            }
                            A64SelOpX::AddrOff | A64SelOpX::AddrScale => {
                                let rn = if !args.is_empty() {
                                    materialize_opnd_with_base(&mut words, &args[0usize], param_cnt, 16u32)?
                                } else {
                                    0u32
                                };
                                let rm = if args.len() >= 2usize {
                                    materialize_opnd_with_base(&mut words, &args[1usize], param_cnt, 17u32)?
                                } else {
                                    1u32
                                };
                                words.push(encode_alu_reg(W::W64, Bin::Add, false, rd, rn, rm)?);
                            }
                            A64SelOpX::Mir(mir_op) => match mir_op {
                                MirOpX::Wrap(bin, w, pk) => {
                                    let rn = if !args.is_empty() {
                                        materialize_opnd_with_base(&mut words, &args[0usize], param_cnt, 16u32)?
                                    } else {
                                        0u32
                                    };
                                    let rm = if args.len() >= 2usize {
                                        materialize_opnd_with_base(&mut words, &args[1usize], param_cnt, 17u32)?
                                    } else {
                                        1u32
                                    };
                                    let nw = normalize_a64_w(w);
                                    let is_signed = pk.is_signed();
                                    if bin == Bin::Rem {
                                        // `sdiv`/`udiv x15, rn, rm; msub rd, x15, rm, rn`
                                        words.push(encode_alu_reg_signed(nw, Bin::Div, is_signed, false, 15u32, rn, rm)?);
                                        words.push(encode_madd_msub(nw, true, rd, 15u32, rm, rn)?);
                                    } else {
                                        words.push(encode_alu_reg_signed(nw, bin, is_signed, false, rd, rn, rm)?);
                                    }
                                }
                                MirOpX::Chk(bin, sg, w) => {
                                    let rn = if !args.is_empty() {
                                        materialize_opnd_with_base(&mut words, &args[0usize], param_cnt, 16u32)?
                                    } else {
                                        0u32
                                    };
                                    let rm = if args.len() >= 2usize {
                                        materialize_opnd_with_base(&mut words, &args[1usize], param_cnt, 17u32)?
                                    } else {
                                        1u32
                                    };
                                    let nw = normalize_a64_w(w);
                                    let is_signed = match sg {
                                        Sg::S => true,
                                        Sg::U => false,
                                    };
                                    if bin == Bin::Div || bin == Bin::Rem {
                                        // 1. Check divisor == 0 -> TrapKind::DivZero.
                                        words.push(encode_add_sub_imm(nw, true, true, 31u32, rm, 0u32, false)?);
                                        let dz_site = next_trap_site;
                                        next_trap_site = next_trap_site.wrapping_add(1u32);
                                        let dz_pend = pending_traps.len();
                                        pending_traps.push(PendingTrapSite {
                                            fun: fid,
                                            site: dz_site,
                                            kind: TrapKind::DivZero,
                                            abort_x0: Option::None,
                                        });
                                        let dz_br = words.len();
                                        words.push(encode_b_cond(A64CondX::Eq, 0i32)?);
                                        trap_patches.push((dz_br, dz_pend, Option::Some(A64CondX::Eq)));
                                        // 2. For signed div/rem, check MIN / -1 -> TrapKind::Overflow.
                                        if is_signed {
                                            let min_bits: u64 = match nw {
                                                W::W64 => 0x8000_0000_0000_0000u64,
                                                _ => 0x0000_0000_8000_0000u64,
                                            };
                                            words.push(encode_add_sub_imm(nw, false, false, 14u32, rm, 1u32, false)?);
                                            emit_mov_imm64(&mut words, 15u32, min_bits)?;
                                            words.push(encode_alu_reg(nw, Bin::Xor, false, 15u32, rn, 15u32)?);
                                            words.push(encode_alu_reg(nw, Bin::Or, false, 14u32, 14u32, 15u32)?);
                                            words.push(encode_add_sub_imm(nw, true, true, 31u32, 14u32, 0u32, false)?);
                                            let ov_site = next_trap_site;
                                            next_trap_site = next_trap_site.wrapping_add(1u32);
                                            let ov_pend = pending_traps.len();
                                            pending_traps.push(PendingTrapSite {
                                                fun: fid,
                                                site: ov_site,
                                                kind: TrapKind::Overflow,
                                                abort_x0: Option::None,
                                            });
                                            let ov_br = words.len();
                                            words.push(encode_b_cond(A64CondX::Eq, 0i32)?);
                                            trap_patches.push((ov_br, ov_pend, Option::Some(A64CondX::Eq)));
                                        }
                                        if bin == Bin::Div {
                                            words.push(encode_alu_reg_signed(nw, Bin::Div, is_signed, false, rd, rn, rm)?);
                                        } else {
                                            words.push(encode_alu_reg_signed(nw, Bin::Div, is_signed, false, 15u32, rn, rm)?);
                                            words.push(encode_madd_msub(nw, true, rd, 15u32, rm, rn)?);
                                        }
                                    } else if bin == Bin::Add || bin == Bin::Sub {
                                        words.push(encode_alu_reg(nw, bin, true, rd, rn, rm)?);
                                        let trap_cond = match (bin, sg) {
                                            (Bin::Add, Sg::U) => A64CondX::Cs,
                                            (Bin::Sub, Sg::U) => A64CondX::Cc,
                                            _ => A64CondX::Vs,
                                        };
                                        let site_id = next_trap_site;
                                        next_trap_site = next_trap_site.wrapping_add(1u32);
                                        let pend_idx = pending_traps.len();
                                        pending_traps.push(PendingTrapSite {
                                            fun: fid,
                                            site: site_id,
                                            kind: TrapKind::Overflow,
                                            abort_x0: Option::None,
                                        });
                                        let br_idx = words.len();
                                        words.push(encode_b_cond(trap_cond, 0i32)?);
                                        trap_patches.push((br_idx, pend_idx, Option::Some(trap_cond)));
                                    } else if bin == Bin::Mul {
                                        if nw == W::W64 {
                                            words.push(encode_mul_wide(is_signed, true, 15u32, rn, rm)?);
                                            words.push(encode_madd_msub(W::W64, false, rd, rn, rm, 31u32)?);
                                            if is_signed {
                                                words.push(encode_movz(W::W64, 14u32, 63u16, 0u32)?);
                                                words.push(encode_alu_reg_signed(W::W64, Bin::Shr, true, false, 14u32, rd, 14u32)?);
                                                words.push(encode_alu_reg(W::W64, Bin::Sub, true, 31u32, 15u32, 14u32)?);
                                            } else {
                                                words.push(encode_add_sub_imm(W::W64, true, true, 31u32, 15u32, 0u32, false)?);
                                            }
                                        } else {
                                            words.push(encode_mul_wide(is_signed, false, 15u32, rn, rm)?);
                                            words.push(encode_madd_msub(W::W32, false, rd, rn, rm, 31u32)?);
                                            words.push(encode_movz(W::W64, 14u32, 32u16, 0u32)?);
                                            if is_signed {
                                                words.push(encode_alu_reg(W::W64, Bin::Shl, false, 13u32, 15u32, 14u32)?);
                                                words.push(encode_alu_reg_signed(W::W64, Bin::Shr, true, false, 13u32, 13u32, 14u32)?);
                                                words.push(encode_alu_reg(W::W64, Bin::Sub, true, 31u32, 15u32, 13u32)?);
                                            } else {
                                                words.push(encode_alu_reg(W::W64, Bin::Shr, false, 15u32, 15u32, 14u32)?);
                                                words.push(encode_add_sub_imm(W::W64, true, true, 31u32, 15u32, 0u32, false)?);
                                            }
                                        }
                                        let site_id = next_trap_site;
                                        next_trap_site = next_trap_site.wrapping_add(1u32);
                                        let pend_idx = pending_traps.len();
                                        pending_traps.push(PendingTrapSite {
                                            fun: fid,
                                            site: site_id,
                                            kind: TrapKind::Overflow,
                                            abort_x0: Option::None,
                                        });
                                        let br_idx = words.len();
                                        words.push(encode_b_cond(A64CondX::Ne, 0i32)?);
                                        trap_patches.push((br_idx, pend_idx, Option::Some(A64CondX::Ne)));
                                    } else if bin == Bin::Shl || bin == Bin::Shr {
                                        let width_bits = w.bits();
                                        words.push(encode_add_sub_imm(W::W32, true, true, 31u32, rm, width_bits, false)?);
                                        let site_id = next_trap_site;
                                        next_trap_site = next_trap_site.wrapping_add(1u32);
                                        let pend_idx = pending_traps.len();
                                        pending_traps.push(PendingTrapSite {
                                            fun: fid,
                                            site: site_id,
                                            kind: TrapKind::Overflow,
                                            abort_x0: Option::None,
                                        });
                                        let br_idx = words.len();
                                        words.push(encode_b_cond(A64CondX::Cs, 0i32)?);
                                        trap_patches.push((br_idx, pend_idx, Option::Some(A64CondX::Cs)));
                                        words.push(encode_alu_reg_signed(nw, bin, is_signed, false, rd, rn, rm)?);
                                    } else {
                                        return Result::Err(EmitErr::UnsupportedOp);
                                    }
                                }
                                MirOpX::Cmp(rel, sg, w) => {
                                    let rn = if !args.is_empty() {
                                        materialize_opnd_with_base(&mut words, &args[0usize], param_cnt, 16u32)?
                                    } else {
                                        0u32
                                    };
                                    let rm = if args.len() >= 2usize {
                                        materialize_opnd_with_base(&mut words, &args[1usize], param_cnt, 17u32)?
                                    } else {
                                        1u32
                                    };
                                    let nw = normalize_a64_w(w);
                                    words.push(encode_alu_reg(nw, Bin::Sub, true, 31u32, rn, rm)?);
                                    let inv = cmp_rel_to_cond(rel, sg).invert();
                                    words.push(encode_cond_sel(W::W64, true, inv, rd, 31u32, 31u32)?);
                                }
                                MirOpX::Not(w) => {
                                    let rn = if !args.is_empty() {
                                        materialize_opnd_with_base(&mut words, &args[0usize], param_cnt, 16u32)?
                                    } else {
                                        0u32
                                    };
                                    words.push(encode_logic_inv_reg(normalize_a64_w(w), 1u32, rd, 31u32, rn)?);
                                }
                                MirOpX::BNot => {
                                    let rn = if !args.is_empty() {
                                        materialize_opnd_with_base(&mut words, &args[0usize], param_cnt, 16u32)?
                                    } else {
                                        0u32
                                    };
                                    words.push(encode_add_sub_imm(W::W64, true, true, 31u32, rn, 0u32, false)?);
                                    words.push(encode_cond_sel(W::W64, true, A64CondX::Ne, rd, 31u32, 31u32)?);
                                }
                                MirOpX::Select => {
                                    let c = if !args.is_empty() {
                                        materialize_opnd_with_base(&mut words, &args[0usize], param_cnt, 15u32)?
                                    } else {
                                        0u32
                                    };
                                    let t_r = if args.len() >= 2usize {
                                        materialize_opnd_with_base(&mut words, &args[1usize], param_cnt, 16u32)?
                                    } else {
                                        1u32
                                    };
                                    let f_r = if args.len() >= 3usize {
                                        materialize_opnd_with_base(&mut words, &args[2usize], param_cnt, 17u32)?
                                    } else {
                                        2u32
                                    };
                                    words.push(encode_add_sub_imm(W::W64, true, true, 31u32, c, 0u32, false)?);
                                    words.push(encode_cond_sel(W::W64, false, A64CondX::Ne, rd, t_r, f_r)?);
                                }
                                MirOpX::Load(_) => {
                                    let rn = if !args.is_empty() {
                                        materialize_opnd_with_base(&mut words, &args[0usize], param_cnt, 16u32)?
                                    } else {
                                        0u32
                                    };
                                    words.push(encode_ldst_uoff(W::W64, true, rd, rn, 0u32)?);
                                }
                                MirOpX::Store(_) => {
                                    let rn = if !args.is_empty() {
                                        materialize_opnd_with_base(&mut words, &args[0usize], param_cnt, 16u32)?
                                    } else {
                                        0u32
                                    };
                                    let rt = if args.len() >= 2usize {
                                        materialize_opnd_with_base(&mut words, &args[1usize], param_cnt, 17u32)?
                                    } else {
                                        1u32
                                    };
                                    words.push(encode_ldst_uoff(W::W64, false, rt, rn, 0u32)?);
                                }
                                MirOpX::PtrAdd(_) => {
                                    let rn = if !args.is_empty() {
                                        materialize_opnd_with_base(&mut words, &args[0usize], param_cnt, 16u32)?
                                    } else {
                                        0u32
                                    };
                                    let rm = if args.len() >= 2usize {
                                        materialize_opnd_with_base(&mut words, &args[1usize], param_cnt, 17u32)?
                                    } else {
                                        1u32
                                    };
                                    words.push(encode_alu_reg(W::W64, Bin::Add, false, rd, rn, rm)?);
                                }
                                MirOpX::FnRef(target_fid) => {
                                    let adrp_off = u32::truncate(words.len()) * 4u32;
                                    // `adrp rd, sym` (`0x9000_0000 | rd`) + `add rd, rd, :lo12:sym`
                                    words.push(0x9000_0000u32 | rd);
                                    relocs.push(RelocRequest {
                                        pc_off: adrp_off,
                                        kind: A64RelocKind::AdrpPage21,
                                        target: Callee::Direct(target_fid),
                                        addend: 0i32,
                                    });
                                    let add_off = u32::truncate(words.len()) * 4u32;
                                    words.push(encode_add_sub_imm(W::W64, false, false, rd, rd, 0u32, false)?);
                                    relocs.push(RelocRequest {
                                        pc_off: add_off,
                                        kind: A64RelocKind::AddLo12,
                                        target: Callee::Direct(target_fid),
                                        addend: 0i32,
                                    });
                                }
                                MirOpX::IndexU => {
                                    let rn = if !args.is_empty() {
                                        materialize_opnd_with_base(&mut words, &args[0usize], param_cnt, 16u32)?
                                    } else {
                                        0u32
                                    };
                                    let rm = if args.len() >= 2usize {
                                        materialize_opnd_with_base(&mut words, &args[1usize], param_cnt, 17u32)?
                                    } else {
                                        1u32
                                    };
                                    words.push(encode_ldst_reg(W::W64, true, rd, rn, rm, true)?);
                                }
                                MirOpX::UpdateU => {
                                    let rn = if !args.is_empty() {
                                        materialize_opnd_with_base(&mut words, &args[0usize], param_cnt, 15u32)?
                                    } else {
                                        0u32
                                    };
                                    let rm = if args.len() >= 2usize {
                                        materialize_opnd_with_base(&mut words, &args[1usize], param_cnt, 16u32)?
                                    } else {
                                        1u32
                                    };
                                    let rt = if args.len() >= 3usize {
                                        materialize_opnd_with_base(&mut words, &args[2usize], param_cnt, 17u32)?
                                    } else {
                                        2u32
                                    };
                                    words.push(encode_ldst_reg(W::W64, false, rt, rn, rm, true)?);
                                }
                                MirOpX::Ext(k) => {
                                    if k.raw() == 2u64 {
                                        let rn = if !args.is_empty() {
                                            materialize_opnd_with_base(&mut words, &args[0usize], param_cnt, 16u32)?
                                        } else {
                                            0u32
                                        };
                                        let rm = if args.len() >= 2usize {
                                            materialize_opnd_with_base(&mut words, &args[1usize], param_cnt, 17u32)?
                                        } else {
                                            1u32
                                        };
                                        words.push(encode_alu_reg_shifted(W::W64, false, false, rd, rn, rm, 1u32, 1u32)?);
                                    } else {
                                        let rn = if !args.is_empty() {
                                            opnd_to_gpr_with_base(&args[0usize], param_cnt, rd)
                                        } else {
                                            rd
                                        };
                                        words.push(encode_alu_reg(W::W64, Bin::Or, false, rd, 31u32, rn)?);
                                    }
                                }
                                MirOpX::TokOp(_) => {
                                    // Linear ghost token operations erase to zero machine instructions.
                                }
                                _ => {
                                    let rn = if !args.is_empty() {
                                        opnd_to_gpr_with_base(&args[0usize], param_cnt, rd)
                                    } else {
                                        rd
                                    };
                                    words.push(encode_alu_reg(W::W64, Bin::Or, false, rd, 31u32, rn)?);
                                }
                            },
                        },
                    },
                    Inst::Call(callee, _) => match *callee {
                        Callee::Direct(_) => {
                            let call_off = u32::truncate(words.len()) * 4u32;
                            words.push(encode_bl(0i32)?);
                            relocs.push(RelocRequest {
                                pc_off: call_off,
                                kind: A64RelocKind::Bl26,
                                target: *callee,
                                addend: 0i32,
                            });
                        }
                        Callee::Extern(_) => {
                            let call_off = u32::truncate(words.len()) * 4u32;
                            words.push(encode_bl(0i32)?);
                            relocs.push(RelocRequest {
                                pc_off: call_off,
                                kind: A64RelocKind::Bl26,
                                target: *callee,
                                addend: 0i32,
                            });
                        }
                    },
                    Inst::CallInd(tgt, _) => {
                        let rn = materialize_opnd_with_base(&mut words, tgt, param_cnt, 16u32)?;
                        words.push(encode_blr(rn)?);
                    }
                }
                next_res_slot = next_res_slot.wrapping_add(res_count);
            }

            // Emit block terminator.
            match &blk.term {
                Term::Jump(edge) => {
                    let br_idx = words.len();
                    words.push(encode_b(0i32)?);
                    blk_patches.push((br_idx, edge.to, Option::None));
                }
                Term::Branch(cond, t_edge, f_edge) => {
                    let c_reg = materialize_opnd_with_base(&mut words, cond, param_cnt, 16u32)?;
                    words.push(encode_add_sub_imm(W::W64, true, true, 31u32, c_reg, 0u32, false)?);
                    let t_idx = words.len();
                    words.push(encode_b_cond(A64CondX::Ne, 0i32)?);
                    blk_patches.push((t_idx, t_edge.to, Option::Some(A64CondX::Ne)));
                    let f_idx = words.len();
                    words.push(encode_b(0i32)?);
                    blk_patches.push((f_idx, f_edge.to, Option::None));
                }
                Term::Switch(scrut, cases, def_edge) => {
                    let s_reg = materialize_opnd_with_base(&mut words, scrut, param_cnt, 16u32)?;
                    let cs = cases.as_slice();
                    for ci in 0usize..cs.len() {
                        let key_val = cs[ci].0;
                        emit_mov_imm64(&mut words, 17u32, key_val)?;
                        words.push(encode_alu_reg(W::W64, Bin::Sub, true, 31u32, s_reg, 17u32)?);
                        let c_idx = words.len();
                        words.push(encode_b_cond(A64CondX::Eq, 0i32)?);
                        blk_patches.push((c_idx, cs[ci].1.to, Option::Some(A64CondX::Eq)));
                    }
                    let d_idx = words.len();
                    words.push(encode_b(0i32)?);
                    blk_patches.push((d_idx, def_edge.to, Option::None));
                }
                Term::TailCall(callee, _) => {
                    emit_epilogue(&mut words, &frame)?;
                    let tc_off = u32::truncate(words.len()) * 4u32;
                    words.push(encode_b(0i32)?);
                    relocs.push(RelocRequest {
                        pc_off: tc_off,
                        kind: A64RelocKind::B26,
                        target: *callee,
                        addend: 0i32,
                    });
                }
                Term::Return(vals) => {
                    for vi in 0usize..vals.len() {
                        if vi < 2usize {
                            let dst = u32::truncate(vi);
                            let src = materialize_opnd_with_base(&mut words, &vals[vi], param_cnt, dst)?;
                            if src != dst {
                                words.push(encode_alu_reg(W::W64, Bin::Or, false, dst, 31u32, src)?);
                            }
                        }
                    }
                    emit_epilogue(&mut words, &frame)?;
                    words.push(encode_ret());
                }
                Term::Trap(tc) => {
                    let pend_idx = pending_traps.len();
                    pending_traps.push(PendingTrapSite {
                        fun: tc.fun,
                        site: tc.site,
                        kind: tc.kind,
                        abort_x0: tc.kind.abort_code(),
                    });
                    let br_idx = words.len();
                    words.push(encode_b(0i32)?);
                    trap_patches.push((br_idx, pend_idx, Option::None));
                }
            }
        }

        // 3. Emit out-of-line `brk #imm16` trap stubs after all hot blocks.
        let stubs_base_off = u32::truncate(words.len()) * 4u32;
        let mut trap_table = TrapTable::new();
        let stubs = match emit_trap_stubs(stubs_base_off, pending_traps.as_slice(), &mut trap_table)
        {
            Result::Ok(s) => s,
            Result::Err(_) => return Result::Err(EmitErr::TrapTableFailed),
        };
        for si in 0usize..stubs.len() {
            let sw = stubs[si].words.as_slice();
            for wi in 0usize..sw.len() {
                words.push(sw[wi]);
            }
        }

        // 4. Patch all intra-function block branches and trap-stub branches.
        for pi in 0usize..blk_patches.len() {
            let (word_idx, target_blk, cond_opt) = blk_patches[pi];
            let mut tgt_off_opt: Option<u32> = Option::None;
            for bi in 0usize..blk_offset_map.len() {
                if blk_offset_map[bi].0 == target_blk {
                    tgt_off_opt = Option::Some(blk_offset_map[bi].1);
                    break;
                }
            }
            let tgt_off = match tgt_off_opt {
                Option::Some(off) => off,
                Option::None => return Result::Err(EmitErr::UnresolvedBlock(target_blk)),
            };
            let src_off = u32::truncate(word_idx) * 4u32;
            let rel_bytes = (tgt_off as i64) - (src_off as i64);
            let rel_words_i64 = rel_bytes / 4i64;
            if (rel_bytes & 3i64) != 0i64
                || rel_words_i64 < (i32::MIN as i64)
                || rel_words_i64 > (i32::MAX as i64)
            {
                return Result::Err(EmitErr::BranchOutOfRange(i32::truncate(rel_words_i64)));
            }
            let rel_words = i32::narrow(rel_words_i64);
            let patched = match cond_opt {
                Option::Some(cond) => encode_b_cond(cond, rel_words)?,
                Option::None => encode_b(rel_words)?,
            };
            words.update(word_idx, |w| *w = patched);
        }

        for pi in 0usize..trap_patches.len() {
            let (word_idx, stub_idx, cond_opt) = trap_patches[pi];
            let tgt_off = stubs[stub_idx].stub_entry_off;
            let src_off = u32::truncate(word_idx) * 4u32;
            let rel_bytes = (tgt_off as i64) - (src_off as i64);
            let rel_words_i64 = rel_bytes / 4i64;
            if (rel_bytes & 3i64) != 0i64
                || rel_words_i64 < (i32::MIN as i64)
                || rel_words_i64 > (i32::MAX as i64)
            {
                return Result::Err(EmitErr::BranchOutOfRange(i32::truncate(rel_words_i64)));
            }
            let rel_words = i32::narrow(rel_words_i64);
            let patched = match cond_opt {
                Option::Some(cond) => encode_b_cond(cond, rel_words)?,
                Option::None => encode_b(rel_words)?,
            };
            words.update(word_idx, |w| *w = patched);
        }

        // 5. Serialize all 32-bit A64 words to little-endian machine bytes.
        let mut code: Vec<u8> = Vec::with_capacity(words.len() * 4usize);
        for wi in 0usize..words.len()
            invariant code.len() == wi * 4usize
        {
            append_word_le(&mut code, words[wi]);
        }

        let witness = LayoutWitnessX {
            fid,
            seg_idx: 0u32,
            code_off: 0u32,
            code_len: u32::truncate(code.len()),
            blk_offsets,
            trap_sites: trap_table.sites.clone(),
        };

        Result::Ok(EmittedFun {
            fid,
            code,
            relocs,
            witness,
            trap_table,
            frame,
        })
    }
}
