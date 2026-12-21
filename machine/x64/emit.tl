//! Untrusted variable-length x86-64 machine-code encoder verified by `layout_check`
//! decode-and-compare (`machine/x64/emit.tl`).
//!
//! Implements:
//! - Range-checked variable-length x86-64 instruction byte encoders (REX, ModR/M, SIB, disp8/disp32,
//!   imm8/imm32/imm64, `cqo`/`cdq`, `div`/`idiv`, `rcx` shifts, `lea`, `lzcnt`/`tzcnt`/`popcnt`,
//!   `bswap`, SSE4.2 `crc32`, `jo`/`jb`/`jcc`, `call`, `ret`, `syscall`, `ud2`); every emitted byte
//!   sequence obeys the architectural `<= 15`-byte instruction limit and is re-decoded and verified
//!   by `pcb::layout::layout::layout_check::<X64Isa>`;
//! - Emits relocatable per-function code bytes, symbolic relocation requests (`CallRel32`,
//!   `JmpRel32`, `RipRel32`, `Abs64`, `GotPcRel32`), out-of-line `ud2` trap stubs, and the exec
//!   `LayoutWitnessX` mirror (`#[quote_of(pcb::layout::isa::LayoutWitness)]`) fed to
//!   `door::certify_bytes::<X64Isa>`.

use crate::mir::dialect::MirOpX;
use crate::x64::dialect::{
    REG_R8, REG_R9, REG_R10, REG_R11, REG_R12, REG_R13, REG_R14, REG_R15, REG_RAX, REG_RBP,
    REG_RBX, REG_RCX, REG_RDI, REG_RDX, REG_RSI, REG_RSP, X64CondX, X64PhysD, X64PhysOpX,
    X64SelOpX,
};
use crate::x64::frame::FrameLayout;
use crate::x64::probes::{PROBE_BYTES_OR_RSP, emit_probe_prologue_bytes, plan_probe_prologue};
use crate::x64::trap::{PendingTrapSite, TrapSiteEntryX, TrapTable, emit_trap_stubs};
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
use lang::int::{i8, i32, i64, u8, u16, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::trap::TrapKind;
use pcb::corelang::ext::Exts;
use pcb::corelang::trace::Oracle;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::default::Default;
use std::hash::Hash;

// ---- Encoding Errors, Relocations & `LayoutWitnessX` ------------------------------------------------

/// Errors returned by the untrusted variable-length x86-64 encoder (every range violation fails
/// explicitly rather than silently truncating registers or displacements).
#[derive(Copy, Clone, Eq, Ord, Hash)]
pub enum EmitErr {
    /// Register index outside `0..=15`.
    InvalidRegister(u32),
    /// Immediate operand out of architectural encoding range.
    ImmOutOfRange(i32),
    /// Relative branch or call offset outside `rel8` / `rel32` range.
    BranchOutOfRange(i32),
    /// SIB scale exponent outside `0..=3` (valid scales are `1`, `2`, `4`, `8`).
    InvalidScale(u8),
    /// Encoded instruction exceeded x86-64's 15-byte architectural maximum length.
    InsnTooLong(u32),
    /// Encountered a physical operation without an x86-64 encoding rule.
    UnsupportedOp,
    /// Target basic block ID was not assigned a code offset.
    UnresolvedBlock(u32),
    /// Trap stub table emission failed.
    TrapTableFailed,
}

/// Relocation kinds emitted by the x86-64 encoder and checked at link time by `pcb::layout::link::link_check`.
#[derive(Copy, Clone, Eq, Ord, Hash)]
pub enum X64RelocKind {
    /// 32-bit PC-relative direct call (`e8 rel32`, `R_X86_64_PLT32` / `PC32`).
    CallRel32,
    /// 32-bit PC-relative tail jump (`e9 rel32`).
    JmpRel32,
    /// 32-bit RIP-relative data/rodata displacement (`[rip + disp32]`).
    RipRel32,
    /// Full 64-bit absolute pointer entry in data/rodata (`R_X86_64_64`).
    Abs64,
    /// 32-bit PC-relative GOT slot displacement (`R_X86_64_GOTPCREL`).
    GotPcRel32,
}

/// Symbolic relocation attached to an emitted variable-length x86-64 instruction before linking.
#[derive(Copy, Clone, Eq, Ord, Hash)]
pub struct RelocRequest {
    /// Byte offset of the 4-byte or 8-byte relocation field inside the function's code buffer.
    pub pc_off: u32,
    /// Relocation kind verified by `link_check`.
    pub kind: X64RelocKind,
    /// Target callee (internal `FunId` or imported `ExternId`).
    pub target: Callee,
    /// Signed addend in bytes (typically `-4` for PC-relative `rel32` fields).
    pub addend: i32,
}

/// Executable mirror of `pcb::layout::isa::LayoutWitness`.
///
/// Field layout matches `pcb::layout::isa::LayoutWitness` 1-to-1 so `#[derive(Quote)]` emits
/// `Radix` and balanced `Tree` literals for `door::certify_bytes::<X64Isa>`.
#[derive(Clone, Eq, Default, Quote)]
#[quote_of(pcb::layout::isa::LayoutWitness)]
pub struct LayoutWitnessX {
    /// Function identifier verified by this layout witness.
    pub fid: FunId,
    /// Executable (`RX`) segment index in `Image.segments` (`0` in per-function object slice).
    pub seg_idx: u32,
    /// Starting byte offset of the function's code slice within `seg_idx`.
    pub code_off: u32,
    /// Variable byte length of the function's x86-64 code slice.
    pub code_len: u32,
    /// Dense map from block ID to byte offset relative to `code_off`.
    pub blk_offsets: Radix<u32>,
    /// Sorted map from relative trap-stub `ud2` byte offset to `TrapSiteEntryX`.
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

/// Emitted relocatable x86-64 machine code for one physical function, paired with its relocations,
/// layout witness, `ud2` trap table, and certified SysV frame layout.
#[derive(Clone, Eq)]
pub struct EmittedFun {
    /// Compiled function identifier.
    pub fid: FunId,
    /// Variable-length x86-64 instruction byte stream.
    pub code: Vec<u8>,
    /// Symbolic relocations targeting callees and constants.
    pub relocs: Vec<RelocRequest>,
    /// Decode-and-compare layout witness.
    pub witness: LayoutWitnessX,
    /// Function-local PC-to-`(fun, site)` `ud2` trap table.
    pub trap_table: TrapTable,
    /// Certified SysV stack frame layout for `FrameTable`.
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

// ---- Exact REX / ModR/M / SIB & Little-Endian Byte Helpers ------------------------------------------

/// Encodes an x86-64 `REX` prefix byte (`0x40 | (w << 3) | (r << 2) | (x << 1) | b`).
pub open(pub) fn encode_rex(w: bool, r: bool, x: bool, b: bool) -> (rex: u8)
    ensures 0x40u8 <= rex && rex <= 0x4fu8
{
    0x40u8
        | (if w { 8u8 } else { 0u8 })
        | (if r { 4u8 } else { 0u8 })
        | (if x { 2u8 } else { 0u8 })
        | (if b { 1u8 } else { 0u8 })
}

/// Encodes an x86-64 `ModR/M` byte `((md & 3) << 6) | ((reg & 7) << 3) | (rm & 7)`.
pub open(pub) fn encode_modrm(md: u8, reg: u32, rm: u32) -> (mrm: u8)
    ensures ((mrm >> 6u32) & 3u8) == (md & 3u8)
{
    ((md & 3u8) << 6u32)
        | ((u8::truncate(reg) & 7u8) << 3u32)
        | (u8::truncate(rm) & 7u8)
}

/// Encodes an x86-64 `SIB` byte `((scale & 3) << 6) | ((idx & 7) << 3) | (base & 7)`.
pub open(pub) fn encode_sib(scale: u8, idx: u32, base: u32) -> (sib: u8)
    ensures ((sib >> 6u32) & 3u8) == (scale & 3u8)
{
    ((scale & 3u8) << 6u32)
        | ((u8::truncate(idx) & 7u8) << 3u32)
        | (u8::truncate(base) & 7u8)
}

/// Appends one 32-bit word in little-endian byte order to `buf`.
pub fn append_u32_le(buf: &mut Vec<u8>, word: u32) with Alloc
    ensures buf.len() == old(buf).len() + 4usize
{
    buf.push(u8::truncate(word));
    buf.push(u8::truncate(word >> 8u32));
    buf.push(u8::truncate(word >> 16u32));
    buf.push(u8::truncate(word >> 24u32));
}

/// Appends one 64-bit word in little-endian byte order to `buf`.
pub fn append_u64_le(buf: &mut Vec<u8>, word: u64) with Alloc
    ensures buf.len() == old(buf).len() + 8usize
{
    append_u32_le(buf, u32::truncate(word));
    append_u32_le(buf, u32::truncate(word >> 32u32));
}

// ---- Exact Variable-Length x86-64 Instruction Encoders (`tcb/spec/isa/x64/decode.tl`) ---------------

/// Emits 1-byte `nop` (`0x90`).
pub fn emit_nop(buf: &mut Vec<u8>) with Alloc
    ensures buf.len() == old(buf).len() + 1usize
{
    buf.push(0x90u8);
}

/// Emits 1-byte `ret` (`0xc3`).
pub fn emit_ret(buf: &mut Vec<u8>) with Alloc
    ensures buf.len() == old(buf).len() + 1usize
{
    buf.push(0xc3u8);
}

/// Emits 1-byte `leave` (`0xc9`).
pub fn emit_leave(buf: &mut Vec<u8>) with Alloc
    ensures buf.len() == old(buf).len() + 1usize
{
    buf.push(0xc9u8);
}

/// Emits 2-byte `syscall` (`0x0f 0x05`).
pub fn emit_syscall(buf: &mut Vec<u8>) with Alloc
    ensures buf.len() == old(buf).len() + 2usize
{
    buf.push(0x0fu8);
    buf.push(0x05u8);
}

/// Emits 2-byte `ud2` (`0x0f 0x0b`).
pub fn emit_ud2(buf: &mut Vec<u8>) with Alloc
    ensures buf.len() == old(buf).len() + 2usize
{
    buf.push(0x0fu8);
    buf.push(0x0bu8);
}

/// Emits 2-byte `rdtsc` (`0x0f 0x31`).
pub fn emit_rdtsc(buf: &mut Vec<u8>) with Alloc
    ensures buf.len() == old(buf).len() + 2usize
{
    buf.push(0x0fu8);
    buf.push(0x31u8);
}

/// Emits `cqo` (`48 99`, 64-bit sign-extend `rax -> rdx:rax`) or `cdq` (`99`, 32-bit `eax -> edx:eax`).
pub fn emit_cqo_cdq(buf: &mut Vec<u8>, w: W) -> (r: Result<(), EmitErr>) with Alloc
    ensures match r {
        Result::Ok(()) => buf.len() >= old(buf).len() + 1usize && buf.len() <= old(buf).len() + 2usize,
        Result::Err(_) => buf.len() == old(buf).len(),
    }
{
    match w {
        W::W64 => {
            buf.push(0x48u8);
            buf.push(0x99u8);
            Result::Ok(())
        }
        W::W32 => {
            buf.push(0x99u8);
            Result::Ok(())
        }
        _ => Result::Err(EmitErr::UnsupportedOp),
    }
}

/// Emits `push reg64` (`[41] (50 + reg&7)`).
pub fn emit_push_reg(buf: &mut Vec<u8>, reg: u32) -> (r: Result<(), EmitErr>) with Alloc
    ensures match r {
        Result::Ok(()) => reg < 16u32 && buf.len() >= old(buf).len() + 1usize,
        Result::Err(_) => reg >= 16u32 && buf.len() == old(buf).len(),
    }
{
    if reg >= 16u32 {
        return Result::Err(EmitErr::InvalidRegister(reg));
    }
    if reg >= 8u32 {
        buf.push(encode_rex(false, false, false, true));
    }
    buf.push(0x50u8 | (u8::truncate(reg) & 7u8));
    Result::Ok(())
}

/// Emits `pop reg64` (`[41] (58 + reg&7)`).
pub fn emit_pop_reg(buf: &mut Vec<u8>, reg: u32) -> (r: Result<(), EmitErr>) with Alloc
    ensures match r {
        Result::Ok(()) => reg < 16u32 && buf.len() >= old(buf).len() + 1usize,
        Result::Err(_) => reg >= 16u32 && buf.len() == old(buf).len(),
    }
{
    if reg >= 16u32 {
        return Result::Err(EmitErr::InvalidRegister(reg));
    }
    if reg >= 8u32 {
        buf.push(encode_rex(false, false, false, true));
    }
    buf.push(0x58u8 | (u8::truncate(reg) & 7u8));
    Result::Ok(())
}

/// Emits 5-byte near unconditional jump `jmp rel32` (`e9 <rel32_le>`).
pub fn emit_jmp_rel32(buf: &mut Vec<u8>, rel32: i32) with Alloc
    ensures buf.len() == old(buf).len() + 5usize
{
    buf.push(0xe9u8);
    append_u32_le(buf, rel32.cast_unsigned());
}

/// Emits 5-byte near direct call `call rel32` (`e8 <rel32_le>`).
pub fn emit_call_rel32(buf: &mut Vec<u8>, rel32: i32) with Alloc
    ensures buf.len() == old(buf).len() + 5usize
{
    buf.push(0xe8u8);
    append_u32_le(buf, rel32.cast_unsigned());
}

/// Emits indirect register call `call r64` (`[41] ff /2`).
pub fn emit_call_ind_reg(buf: &mut Vec<u8>, target_reg: u32) -> (r: Result<(), EmitErr>) with Alloc
    ensures match r {
        Result::Ok(()) => target_reg < 16u32 && buf.len() >= old(buf).len() + 2usize,
        Result::Err(_) => target_reg >= 16u32 && buf.len() == old(buf).len(),
    }
{
    if target_reg >= 16u32 {
        return Result::Err(EmitErr::InvalidRegister(target_reg));
    }
    if target_reg >= 8u32 {
        buf.push(encode_rex(false, false, false, true));
    }
    buf.push(0xffu8);
    buf.push(encode_modrm(3u8, 2u32, target_reg));
    Result::Ok(())
}

/// Emits 2-byte short conditional branch `jcc rel8` (`(70 + cc) <rel8>`).
pub fn emit_jcc_rel8(buf: &mut Vec<u8>, cond: X64CondX, rel8: i8) with Alloc
    ensures buf.len() == old(buf).len() + 2usize
{
    buf.push(0x70u8 | u8::truncate(cond.code()));
    buf.push(rel8.cast_unsigned());
}

/// Emits 6-byte near conditional branch `jcc rel32` (`0f (80 + cc) <rel32_le>`), used for `jo`/`jb`
/// out-of-line `ud2` trap jumps and inter-block branches.
pub fn emit_jcc_rel32(buf: &mut Vec<u8>, cond: X64CondX, rel32: i32) with Alloc
    ensures buf.len() == old(buf).len() + 6usize
{
    buf.push(0x0fu8);
    buf.push(0x80u8 | u8::truncate(cond.code()));
    append_u32_le(buf, rel32.cast_unsigned());
}

/// Emits register-to-register `mov dst, src` at width `W::W32` or `W::W64`.
pub fn emit_mov_reg_reg(buf: &mut Vec<u8>, w: W, dst: u32, src: u32) -> (r: Result<(), EmitErr>)
    with Alloc
    ensures match r {
        Result::Ok(()) => dst < 16u32 && src < 16u32 && buf.len() >= old(buf).len() + 2usize,
        Result::Err(_) => buf.len() == old(buf).len(),
    }
{
    if dst >= 16u32 {
        return Result::Err(EmitErr::InvalidRegister(dst));
    }
    if src >= 16u32 {
        return Result::Err(EmitErr::InvalidRegister(src));
    }
    let is_64 = match w {
        W::W64 => true,
        W::W32 => false,
        _ => return Result::Err(EmitErr::UnsupportedOp),
    };
    if is_64 || src >= 8u32 || dst >= 8u32 {
        buf.push(encode_rex(is_64, src >= 8u32, false, dst >= 8u32));
    }
    buf.push(0x89u8);
    buf.push(encode_modrm(3u8, src, dst));
    Result::Ok(())
}

/// Emits 10-byte 64-bit immediate move `movabs dst, imm64` (`[48|49] (b8 + dst&7) <imm64_le>`).
pub fn emit_mov_reg_imm64(buf: &mut Vec<u8>, dst: u32, imm64: u64) -> (r: Result<(), EmitErr>)
    with Alloc
    ensures match r {
        Result::Ok(()) => dst < 16u32 && buf.len() == old(buf).len() + 10usize,
        Result::Err(_) => dst >= 16u32 && buf.len() == old(buf).len(),
    }
{
    if dst >= 16u32 {
        return Result::Err(EmitErr::InvalidRegister(dst));
    }
    buf.push(encode_rex(true, false, false, dst >= 8u32));
    buf.push(0xb8u8 | (u8::truncate(dst) & 7u8));
    append_u64_le(buf, imm64);
    Result::Ok(())
}

/// Emits two-address register-register ALU instruction `dst = dst op src` (`add`, `sub`, `and`,
/// `or`, `xor`) at width `W::W32` or `W::W64`.
pub fn emit_alu_reg_reg(
    buf: &mut Vec<u8>,
    w: W,
    op: Bin,
    dst: u32,
    src: u32,
) -> (r: Result<(), EmitErr>) with Alloc
    ensures match r {
        Result::Ok(()) => dst < 16u32 && src < 16u32,
        Result::Err(_) => true,
    }
{
    if dst >= 16u32 {
        return Result::Err(EmitErr::InvalidRegister(dst));
    }
    if src >= 16u32 {
        return Result::Err(EmitErr::InvalidRegister(src));
    }
    let is_64 = match w {
        W::W64 => true,
        W::W32 => false,
        _ => return Result::Err(EmitErr::UnsupportedOp),
    };
    let opcode: u8 = match op {
        Bin::Add => 0x01u8,
        Bin::Or => 0x09u8,
        Bin::And => 0x21u8,
        Bin::Sub => 0x29u8,
        Bin::Xor => 0x31u8,
        _ => return Result::Err(EmitErr::UnsupportedOp),
    };
    if is_64 || src >= 8u32 || dst >= 8u32 {
        buf.push(encode_rex(is_64, src >= 8u32, false, dst >= 8u32));
    }
    buf.push(opcode);
    buf.push(encode_modrm(3u8, src, dst));
    Result::Ok(())
}

/// Emits two-address `imul dst, src` (`[rex] 0f af /r`) at width `W::W32` or `W::W64`.
pub fn emit_imul2_reg(buf: &mut Vec<u8>, w: W, dst: u32, src: u32) -> (r: Result<(), EmitErr>)
    with Alloc
    ensures match r {
        Result::Ok(()) => dst < 16u32 && src < 16u32,
        Result::Err(_) => true,
    }
{
    if dst >= 16u32 {
        return Result::Err(EmitErr::InvalidRegister(dst));
    }
    if src >= 16u32 {
        return Result::Err(EmitErr::InvalidRegister(src));
    }
    let is_64 = match w {
        W::W64 => true,
        W::W32 => false,
        _ => return Result::Err(EmitErr::UnsupportedOp),
    };
    if is_64 || dst >= 8u32 || src >= 8u32 {
        buf.push(encode_rex(is_64, dst >= 8u32, false, src >= 8u32));
    }
    buf.push(0x0fu8);
    buf.push(0xafu8);
    buf.push(encode_modrm(3u8, dst, src));
    Result::Ok(())
}

/// Emits single-operand `div divisor` (`f7 /6`) or `idiv divisor` (`f7 /7`) operating on `rdx:rax`.
pub fn emit_div1_reg(buf: &mut Vec<u8>, w: W, sg: Sg, divisor: u32) -> (r: Result<(), EmitErr>)
    with Alloc
    ensures match r {
        Result::Ok(()) => divisor < 16u32,
        Result::Err(_) => true,
    }
{
    if divisor >= 16u32 {
        return Result::Err(EmitErr::InvalidRegister(divisor));
    }
    let is_64 = match w {
        W::W64 => true,
        W::W32 => false,
        _ => return Result::Err(EmitErr::UnsupportedOp),
    };
    let ext: u32 = match sg {
        Sg::U => 6u32,
        Sg::S => 7u32,
    };
    if is_64 || divisor >= 8u32 {
        buf.push(encode_rex(is_64, false, false, divisor >= 8u32));
    }
    buf.push(0xf7u8);
    buf.push(encode_modrm(3u8, ext, divisor));
    Result::Ok(())
}

/// Emits variable-count shift by `cl` (`d3 /4` `shl`, `d3 /5` `shr`, `d3 /7` `sar`).
pub fn emit_shift_cl(
    buf: &mut Vec<u8>,
    w: W,
    op: Bin,
    sg: Sg,
    dst: u32,
) -> (r: Result<(), EmitErr>) with Alloc
    ensures match r {
        Result::Ok(()) => dst < 16u32,
        Result::Err(_) => true,
    }
{
    if dst >= 16u32 {
        return Result::Err(EmitErr::InvalidRegister(dst));
    }
    let is_64 = match w {
        W::W64 => true,
        W::W32 => false,
        _ => return Result::Err(EmitErr::UnsupportedOp),
    };
    let ext: u32 = match (op, sg) {
        (Bin::Shl, _) => 4u32,
        (Bin::Shr, Sg::U) => 5u32,
        (Bin::Shr, Sg::S) => 7u32,
        _ => return Result::Err(EmitErr::UnsupportedOp),
    };
    if is_64 || dst >= 8u32 {
        buf.push(encode_rex(is_64, false, false, dst >= 8u32));
    }
    buf.push(0xd3u8);
    buf.push(encode_modrm(3u8, ext, dst));
    Result::Ok(())
}

/// Emits memory load `mov dst, [base + disp32]` or store `mov [base + disp32], src`.
pub fn emit_mov_mem_disp(
    buf: &mut Vec<u8>,
    w: W,
    is_load: bool,
    reg: u32,
    base: u32,
    disp: i32,
) -> (r: Result<(), EmitErr>) with Alloc
    ensures match r {
        Result::Ok(()) => reg < 16u32 && base < 16u32,
        Result::Err(_) => true,
    }
{
    if reg >= 16u32 {
        return Result::Err(EmitErr::InvalidRegister(reg));
    }
    if base >= 16u32 {
        return Result::Err(EmitErr::InvalidRegister(base));
    }
    let opcode: u8 = match w {
        W::W8 => {
            if reg >= 4u32 || base >= 8u32 {
                buf.push(encode_rex(false, reg >= 8u32, false, base >= 8u32));
            }
            if is_load { 0x8au8 } else { 0x88u8 }
        }
        W::W16 => {
            buf.push(0x66u8);
            if reg >= 8u32 || base >= 8u32 {
                buf.push(encode_rex(false, reg >= 8u32, false, base >= 8u32));
            }
            if is_load { 0x8bu8 } else { 0x89u8 }
        }
        W::W32 => {
            if reg >= 8u32 || base >= 8u32 {
                buf.push(encode_rex(false, reg >= 8u32, false, base >= 8u32));
            }
            if is_load { 0x8bu8 } else { 0x89u8 }
        }
        W::W64 => {
            buf.push(encode_rex(true, reg >= 8u32, false, base >= 8u32));
            if is_load { 0x8bu8 } else { 0x89u8 }
        }
    };
    buf.push(opcode);
    let base_lo = base & 7u32;
    if disp == 0i32 && base_lo != 5u32 {
        if base_lo == 4u32 {
            buf.push(encode_modrm(0u8, reg, 4u32));
            buf.push(encode_sib(0u8, 4u32, base));
        } else {
            buf.push(encode_modrm(0u8, reg, base));
        }
    } else if disp >= -128i32 && disp <= 127i32 {
        if base_lo == 4u32 {
            buf.push(encode_modrm(1u8, reg, 4u32));
            buf.push(encode_sib(0u8, 4u32, base));
        } else {
            buf.push(encode_modrm(1u8, reg, base));
        }
        buf.push(u8::truncate(disp.cast_unsigned()));
    } else {
        if base_lo == 4u32 {
            buf.push(encode_modrm(2u8, reg, 4u32));
            buf.push(encode_sib(0u8, 4u32, base));
        } else {
            buf.push(encode_modrm(2u8, reg, base));
        }
        append_u32_le(buf, disp.cast_unsigned());
    }
    Result::Ok(())
}

/// Emits 3-operand `lea dst, [base + idx * (1 << scale) + disp32]` (`scale <= 3`).
pub fn emit_lea_sib(
    buf: &mut Vec<u8>,
    dst: u32,
    base: u32,
    idx: u32,
    scale: u8,
    disp: i32,
) -> (r: Result<(), EmitErr>) with Alloc
    ensures match r {
        Result::Ok(()) => dst < 16u32 && base < 16u32 && idx < 16u32 && scale <= 3u8,
        Result::Err(_) => true,
    }
{
    if dst >= 16u32 {
        return Result::Err(EmitErr::InvalidRegister(dst));
    }
    if base >= 16u32 {
        return Result::Err(EmitErr::InvalidRegister(base));
    }
    if idx >= 16u32 || idx == REG_RSP {
        return Result::Err(EmitErr::InvalidRegister(idx));
    }
    if scale > 3u8 {
        return Result::Err(EmitErr::InvalidScale(scale));
    }
    buf.push(encode_rex(true, dst >= 8u32, idx >= 8u32, base >= 8u32));
    buf.push(0x8du8);
    let base_lo = base & 7u32;
    if disp == 0i32 && base_lo != 5u32 {
        buf.push(encode_modrm(0u8, dst, 4u32));
        buf.push(encode_sib(scale, idx, base));
    } else if disp >= -128i32 && disp <= 127i32 {
        buf.push(encode_modrm(1u8, dst, 4u32));
        buf.push(encode_sib(scale, idx, base));
        buf.push(u8::truncate(disp.cast_unsigned()));
    } else {
        buf.push(encode_modrm(2u8, dst, 4u32));
        buf.push(encode_sib(scale, idx, base));
        append_u32_le(buf, disp.cast_unsigned());
    }
    Result::Ok(())
}

/// Emits `f3 [rex] 0f {bd=lzcnt, bc=tzcnt, b8=popcnt} /r` bit-counting instruction.
pub fn emit_bit_cnt(
    buf: &mut Vec<u8>,
    w: W,
    opcode2: u8,
    dst: u32,
    src: u32,
) -> (r: Result<(), EmitErr>) with Alloc
    ensures match r {
        Result::Ok(()) => dst < 16u32 && src < 16u32,
        Result::Err(_) => true,
    }
{
    if dst >= 16u32 {
        return Result::Err(EmitErr::InvalidRegister(dst));
    }
    if src >= 16u32 {
        return Result::Err(EmitErr::InvalidRegister(src));
    }
    if opcode2 != 0xb8u8 && opcode2 != 0xbcu8 && opcode2 != 0xbdu8 {
        return Result::Err(EmitErr::UnsupportedOp);
    }
    let is_64 = match w {
        W::W64 => true,
        W::W32 => false,
        _ => return Result::Err(EmitErr::UnsupportedOp),
    };
    buf.push(0xf3u8);
    if is_64 || dst >= 8u32 || src >= 8u32 {
        buf.push(encode_rex(is_64, dst >= 8u32, false, src >= 8u32));
    }
    buf.push(0x0fu8);
    buf.push(opcode2);
    buf.push(encode_modrm(3u8, dst, src));
    Result::Ok(())
}

/// Emits `bswap reg` (`[rex] 0f (c8 + reg&7)`) at width `W::W32` or `W::W64`.
pub fn emit_bswap(buf: &mut Vec<u8>, w: W, reg: u32) -> (r: Result<(), EmitErr>) with Alloc
    ensures match r {
        Result::Ok(()) => reg < 16u32,
        Result::Err(_) => true,
    }
{
    if reg >= 16u32 {
        return Result::Err(EmitErr::InvalidRegister(reg));
    }
    let is_64 = match w {
        W::W64 => true,
        W::W32 => false,
        _ => return Result::Err(EmitErr::UnsupportedOp),
    };
    if is_64 || reg >= 8u32 {
        buf.push(encode_rex(is_64, false, false, reg >= 8u32));
    }
    buf.push(0x0fu8);
    buf.push(0xc8u8 | (u8::truncate(reg) & 7u8));
    Result::Ok(())
}

/// Emits SSE4.2 Castagnoli `crc32 dst, src` (`f2 [rex] 0f 38 {f0|f1} /r`).
pub fn emit_crc32c(buf: &mut Vec<u8>, w: W, dst: u32, src: u32) -> (r: Result<(), EmitErr>)
    with Alloc
    ensures match r {
        Result::Ok(()) => dst < 16u32 && src < 16u32,
        Result::Err(_) => true,
    }
{
    if dst >= 16u32 {
        return Result::Err(EmitErr::InvalidRegister(dst));
    }
    if src >= 16u32 {
        return Result::Err(EmitErr::InvalidRegister(src));
    }
    match w {
        W::W8 => {
            buf.push(0xf2u8);
            if dst >= 8u32 || src >= 4u32 {
                buf.push(encode_rex(false, dst >= 8u32, false, src >= 8u32));
            }
            buf.push(0x0fu8);
            buf.push(0x38u8);
            buf.push(0xf0u8);
            buf.push(encode_modrm(3u8, dst, src));
        }
        W::W16 => {
            buf.push(0x66u8);
            buf.push(0xf2u8);
            if dst >= 8u32 || src >= 8u32 {
                buf.push(encode_rex(false, dst >= 8u32, false, src >= 8u32));
            }
            buf.push(0x0fu8);
            buf.push(0x38u8);
            buf.push(0xf1u8);
            buf.push(encode_modrm(3u8, dst, src));
        }
        W::W32 => {
            buf.push(0xf2u8);
            if dst >= 8u32 || src >= 8u32 {
                buf.push(encode_rex(false, dst >= 8u32, false, src >= 8u32));
            }
            buf.push(0x0fu8);
            buf.push(0x38u8);
            buf.push(0xf1u8);
            buf.push(encode_modrm(3u8, dst, src));
        }
        W::W64 => {
            buf.push(0xf2u8);
            buf.push(encode_rex(true, dst >= 8u32, false, src >= 8u32));
            buf.push(0x0fu8);
            buf.push(0x38u8);
            buf.push(0xf1u8);
            buf.push(encode_modrm(3u8, dst, src));
        }
    }
    Result::Ok(())
}

// ---- Private x86-64 Instruction Helpers for `X64Emitter` (`tcb/spec/isa/x64/decode.tl`) -------------

/// Normalizes sub-word logical widths `W8`/`W16` up to `W32` for x86-64 ALU encodings.
fn normalize_x64_w(w: W) -> W {
    match w {
        W::W64 => W::W64,
        _ => W::W32,
    }
}

/// Emits `cmp lhs, rhs` (`[rex] 39 /r`, `reg = rhs, rm = lhs`).
pub fn emit_cmp_reg_reg(buf: &mut Vec<u8>, w: W, lhs: u32, rhs: u32) -> Result<(), EmitErr> with Alloc {
    if lhs >= 16u32 {
        return Result::Err(EmitErr::InvalidRegister(lhs));
    }
    if rhs >= 16u32 {
        return Result::Err(EmitErr::InvalidRegister(rhs));
    }
    let is_64 = match w {
        W::W64 => true,
        W::W32 => false,
        _ => return Result::Err(EmitErr::UnsupportedOp),
    };
    if is_64 || rhs >= 8u32 || lhs >= 8u32 {
        buf.push(encode_rex(is_64, rhs >= 8u32, false, lhs >= 8u32));
    }
    buf.push(0x39u8);
    buf.push(encode_modrm(3u8, rhs, lhs));
    Result::Ok(())
}

/// Emits `test a, b` (`[rex] 85 /r`, `reg = b, rm = a`).
pub fn emit_test_reg_reg(buf: &mut Vec<u8>, w: W, a: u32, b: u32) -> Result<(), EmitErr> with Alloc {
    if a >= 16u32 {
        return Result::Err(EmitErr::InvalidRegister(a));
    }
    if b >= 16u32 {
        return Result::Err(EmitErr::InvalidRegister(b));
    }
    let is_64 = match w {
        W::W64 => true,
        W::W32 => false,
        _ => return Result::Err(EmitErr::UnsupportedOp),
    };
    if is_64 || b >= 8u32 || a >= 8u32 {
        buf.push(encode_rex(is_64, b >= 8u32, false, a >= 8u32));
    }
    buf.push(0x85u8);
    buf.push(encode_modrm(3u8, b, a));
    Result::Ok(())
}

/// Emits immediate ALU op `dst op= imm32` (`[rex] 83 /ext imm8` or `[rex] 81 /ext imm32`).
pub fn emit_alu_reg_imm(
    buf: &mut Vec<u8>,
    w: W,
    alu_ext: u32,
    dst: u32,
    imm32: i32,
) -> Result<(), EmitErr> with Alloc {
    if dst >= 16u32 {
        return Result::Err(EmitErr::InvalidRegister(dst));
    }
    let is_64 = match w {
        W::W64 => true,
        W::W32 => false,
        _ => return Result::Err(EmitErr::UnsupportedOp),
    };
    if is_64 || dst >= 8u32 {
        buf.push(encode_rex(is_64, false, false, dst >= 8u32));
    }
    if imm32 >= -128i32 && imm32 <= 127i32 {
        buf.push(0x83u8);
        buf.push(encode_modrm(3u8, alu_ext, dst));
        buf.push(u8::truncate(imm32.cast_unsigned()));
    } else {
        buf.push(0x81u8);
        buf.push(encode_modrm(3u8, alu_ext, dst));
        append_u32_le(buf, imm32.cast_unsigned());
    }
    Result::Ok(())
}

/// Emits bitwise `not dst` (`[rex] f7 /2`).
fn emit_not_reg(buf: &mut Vec<u8>, w: W, dst: u32) -> Result<(), EmitErr> with Alloc {
    if dst >= 16u32 {
        return Result::Err(EmitErr::InvalidRegister(dst));
    }
    let is_64 = match w {
        W::W64 => true,
        W::W32 => false,
        _ => return Result::Err(EmitErr::UnsupportedOp),
    };
    if is_64 || dst >= 8u32 {
        buf.push(encode_rex(is_64, false, false, dst >= 8u32));
    }
    buf.push(0xf7u8);
    buf.push(encode_modrm(3u8, 2u32, dst));
    Result::Ok(())
}

/// Emits single-operand `mul src` (`f7 /4`) or `imul src` (`f7 /5`) computing `rdx:rax = rax * src`.
pub fn emit_mul1_reg(buf: &mut Vec<u8>, w: W, sg: Sg, src: u32) -> Result<(), EmitErr> with Alloc {
    if src >= 16u32 {
        return Result::Err(EmitErr::InvalidRegister(src));
    }
    let is_64 = match w {
        W::W64 => true,
        W::W32 => false,
        _ => return Result::Err(EmitErr::UnsupportedOp),
    };
    let ext: u32 = match sg {
        Sg::U => 4u32,
        Sg::S => 5u32,
    };
    if is_64 || src >= 8u32 {
        buf.push(encode_rex(is_64, false, false, src >= 8u32));
    }
    buf.push(0xf7u8);
    buf.push(encode_modrm(3u8, ext, src));
    Result::Ok(())
}

/// Emits immediate-count shift `c1 /{4=shl, 5=shr, 7=sar} imm8`.
pub fn emit_shift_imm8(
    buf: &mut Vec<u8>,
    w: W,
    op: Bin,
    sg: Sg,
    dst: u32,
    imm8: u8,
) -> Result<(), EmitErr> with Alloc {
    if dst >= 16u32 {
        return Result::Err(EmitErr::InvalidRegister(dst));
    }
    let is_64 = match w {
        W::W64 => true,
        W::W32 => false,
        _ => return Result::Err(EmitErr::UnsupportedOp),
    };
    let ext: u32 = match (op, sg) {
        (Bin::Shl, _) => 4u32,
        (Bin::Shr, Sg::U) => 5u32,
        (Bin::Shr, Sg::S) => 7u32,
        _ => return Result::Err(EmitErr::UnsupportedOp),
    };
    if is_64 || dst >= 8u32 {
        buf.push(encode_rex(is_64, false, false, dst >= 8u32));
    }
    buf.push(0xc1u8);
    buf.push(encode_modrm(3u8, ext, dst));
    buf.push(imm8);
    Result::Ok(())
}

/// Emits `setcc dst8` (`[rex] 0f (90 + cc) /0`) with REX whenever `dst >= 4` (`ok_reg8`).
pub fn emit_setcc_reg8(buf: &mut Vec<u8>, cond: X64CondX, dst: u32) -> Result<(), EmitErr> with Alloc {
    if dst >= 16u32 {
        return Result::Err(EmitErr::InvalidRegister(dst));
    }
    if dst >= 4u32 {
        buf.push(encode_rex(false, false, false, dst >= 8u32));
    }
    buf.push(0x0fu8);
    buf.push(0x90u8 | u8::truncate(cond.code()));
    buf.push(encode_modrm(3u8, 0u32, dst));
    Result::Ok(())
}

/// Emits `movzx dst32, src8` (`[rex] 0f b6 /r`), zero-extending into 64-bit `dst`.
pub fn emit_movzx_b8(buf: &mut Vec<u8>, dst: u32, src: u32) -> Result<(), EmitErr> with Alloc {
    if dst >= 16u32 {
        return Result::Err(EmitErr::InvalidRegister(dst));
    }
    if src >= 16u32 {
        return Result::Err(EmitErr::InvalidRegister(src));
    }
    if dst >= 8u32 || src >= 4u32 {
        buf.push(encode_rex(false, dst >= 8u32, false, src >= 8u32));
    }
    buf.push(0x0fu8);
    buf.push(0xb6u8);
    buf.push(encode_modrm(3u8, dst, src));
    Result::Ok(())
}

/// Emits `cmovcc dst, src` (`[rex] 0f (40 + cc) /r`).
fn emit_cmovcc_reg(
    buf: &mut Vec<u8>,
    w: W,
    cond: X64CondX,
    dst: u32,
    src: u32,
) -> Result<(), EmitErr> with Alloc {
    if dst >= 16u32 {
        return Result::Err(EmitErr::InvalidRegister(dst));
    }
    if src >= 16u32 {
        return Result::Err(EmitErr::InvalidRegister(src));
    }
    let is_64 = match w {
        W::W64 => true,
        W::W32 => false,
        _ => return Result::Err(EmitErr::UnsupportedOp),
    };
    if is_64 || dst >= 8u32 || src >= 8u32 {
        buf.push(encode_rex(is_64, dst >= 8u32, false, src >= 8u32));
    }
    buf.push(0x0fu8);
    buf.push(0x40u8 | u8::truncate(cond.code()));
    buf.push(encode_modrm(3u8, dst, src));
    Result::Ok(())
}

/// Emits RIP-relative `lea dst, [rip + disp32]` (`[48|4c] 8d modrm(0, dst, 5) <disp32_le>`).
fn emit_lea_rip_rel32(buf: &mut Vec<u8>, dst: u32, disp32: i32) -> Result<(), EmitErr> with Alloc {
    if dst >= 16u32 {
        return Result::Err(EmitErr::InvalidRegister(dst));
    }
    buf.push(encode_rex(true, dst >= 8u32, false, false));
    buf.push(0x8du8);
    buf.push(encode_modrm(0u8, dst, 5u32));
    append_u32_le(buf, disp32.cast_unsigned());
    Result::Ok(())
}

/// Emits `xor dst32, dst32` zeroing the full 64-bit register `dst`.
fn emit_xor_zero_reg(buf: &mut Vec<u8>, dst: u32) -> Result<(), EmitErr> with Alloc {
    emit_alu_reg_reg(buf, W::W32, Bin::Xor, dst, dst)
}

/// Overwrites 4 little-endian bytes starting at `offset` in `buf` with `rel32`.
fn patch_i32_le(buf: &mut Vec<u8>, offset: usize, rel32: i32) {
    let raw = rel32.cast_unsigned();
    buf.update(offset, |b| *b = u8::truncate(raw));
    buf.update(offset + 1usize, |b| *b = u8::truncate(raw >> 8u32));
    buf.update(offset + 2usize, |b| *b = u8::truncate(raw >> 16u32));
    buf.update(offset + 3usize, |b| *b = u8::truncate(raw >> 24u32));
}

/// Maps a virtual slot index to one of the 12 non-reserved GPRs (excluding `rsp`, `rbp`, `r10`, `r11`).
fn slot_to_gpr(slot: u32) -> u32 {
    let table: [u32; 12] = [
        REG_RAX, REG_RCX, REG_RDX, REG_RSI, REG_RDI, REG_R8, REG_R9, REG_RBX, REG_R12, REG_R13,
        REG_R14, REG_R15,
    ];
    table[(slot % 12u32) as usize]
}

/// Maps an `Opnd<X64PhysD>` to a physical GPR index (falling back to `fallback` for literals).
fn opnd_to_gpr<Wo: Oracle, X: Exts>(opnd: &Opnd<X64PhysD<Wo, X>>, fallback: u32) -> u32 {
    match opnd {
        Opnd::Param(k) => slot_to_gpr(*k),
        Opnd::Res(k) => slot_to_gpr(*k),
        Opnd::Lit(_) => fallback,
    }
}

/// Materializes an operand into a physical GPR (emitting `movabs` into `scratch` if `Lit`).
fn materialize_opnd<Wo: Oracle, X: Exts>(
    buf: &mut Vec<u8>,
    opnd: &Opnd<X64PhysD<Wo, X>>,
    scratch: u32,
) -> Result<u32, EmitErr> with Alloc {
    match opnd {
        Opnd::Param(k) => Result::Ok(slot_to_gpr(*k)),
        Opnd::Res(k) => Result::Ok(slot_to_gpr(*k)),
        Opnd::Lit(v) => {
            let imm: u64 = match v {
                Val::Unit => 0u64,
                Val::Bool(b) => if *b { 1u64 } else { 0u64 },
                Val::Word(_, n) => *n,
                Val::Ptr(p) => *p,
                _ => 0u64,
            };
            if imm == 0u64 {
                emit_xor_zero_reg(buf, scratch)?;
            } else {
                emit_mov_reg_imm64(buf, scratch, imm)?;
            }
            Result::Ok(scratch)
        }
    }
}

/// Prepares a two-address operation `rd = lhs op rhs`, returning the safe `rhs` register without
/// clobbering `rhs` when `rd == rhs && rd != lhs`.
fn prepare_two_addr(
    buf: &mut Vec<u8>,
    w: W,
    rd: u32,
    lhs: u32,
    rhs: u32,
    scratch: u32,
) -> Result<u32, EmitErr> with Alloc {
    if rd == lhs {
        Result::Ok(rhs)
    } else if rd == rhs {
        emit_mov_reg_reg(buf, w, scratch, rhs)?;
        emit_mov_reg_reg(buf, w, rd, lhs)?;
        Result::Ok(scratch)
    } else {
        emit_mov_reg_reg(buf, w, rd, lhs)?;
        Result::Ok(rhs)
    }
}

/// Emits register-variable shift `rd = val_r (shl|shr|sar) (cnt_r & mask)` safely for all
/// register aliasing combinations, including `val_r == REG_RCX`, `rd == cnt_r`, and `rd == REG_RCX`.
///
/// Requires `cnt_r != REG_R10` (guaranteed because `materialize_opnd` places `cnt_r` in `REG_R11`
/// and `slot_to_gpr` never allocates `REG_R10`).
fn emit_shift_reg_reg(
    buf: &mut Vec<u8>,
    nw: W,
    bin: Bin,
    sg: Sg,
    rd: u32,
    val_r: u32,
    cnt_r: u32,
) -> Result<(), EmitErr> with Alloc {
    if val_r != REG_R10 {
        emit_mov_reg_reg(buf, W::W64, REG_R10, val_r)?;
    }
    if cnt_r != REG_RCX {
        emit_mov_reg_reg(buf, W::W64, REG_RCX, cnt_r)?;
    }
    if rd == REG_RCX {
        emit_shift_cl(buf, nw, bin, sg, REG_R10)?;
        emit_mov_reg_reg(buf, nw, REG_RCX, REG_R10)?;
    } else {
        emit_mov_reg_reg(buf, nw, rd, REG_R10)?;
        emit_shift_cl(buf, nw, bin, sg, rd)?;
    }
    Result::Ok(())
}

/// Maps `CmpRel` + signedness `Sg` to its architectural `X64CondX` condition code.
fn cmp_rel_to_cond(rel: CmpRel, sg: Sg) -> X64CondX {
    match (rel, sg) {
        (CmpRel::Eq, _) => X64CondX::E,
        (CmpRel::Ne, _) => X64CondX::Ne,
        (CmpRel::Lt, Sg::U) => X64CondX::B,
        (CmpRel::Le, Sg::U) => X64CondX::Be,
        (CmpRel::Lt, Sg::S) => X64CondX::L,
        (CmpRel::Le, Sg::S) => X64CondX::Le,
    }
}

/// Emits the SysV AMD64 epilogue restoring `rsp`, callee-saved registers, and `rbp`.
fn emit_epilogue(buf: &mut Vec<u8>, frame: &FrameLayout) -> Result<(), EmitErr> with Alloc {
    if frame.is_frameless_leaf {
        return Result::Ok(());
    }
    if frame.frame_bytes > 0u32 {
        if frame.frame_bytes > 0x7fff_ffffu32 {
            return Result::Err(EmitErr::ImmOutOfRange(i32::MAX));
        }
        emit_alu_reg_imm(buf, W::W64, 0u32, REG_RSP, frame.frame_bytes.cast_signed())?;
    }
    let pop_regs: [u32; 5] = [REG_R15, REG_R14, REG_R13, REG_R12, REG_RBX];
    for pi in 0usize..5usize {
        let r = pop_regs[pi];
        if frame.callee_save.saved_mask.test(r) {
            emit_pop_reg(buf, r)?;
        }
    }
    if frame.pushes_rbp {
        emit_pop_reg(buf, REG_RBP)?;
    }
    Result::Ok(())
}

/// Emits a guarded `cqo`/`cdq` + `idiv` (signed) or zero-`rdx` + `div` (unsigned) sequence
/// with explicit `DivZero` and signed `MIN / -1` `Overflow` out-of-line trap checks.
fn emit_guarded_div_rem(
    code: &mut Vec<u8>,
    fid: FunId,
    nw: W,
    sg: Sg,
    is_rem: bool,
    rd: u32,
    lhs: u32,
    rhs: u32,
    mirror_abort_rax: bool,
    next_trap_site: &mut u32,
    pending_traps: &mut Vec<PendingTrapSite>,
    trap_patches: &mut Vec<(usize, usize, usize)>,
) -> Result<(), EmitErr> with Alloc {
    // Preserve divisor in `r11` if it lives in `rax` or `rdx`.
    let div_r = if rhs == REG_RAX || rhs == REG_RDX {
        emit_mov_reg_reg(code, W::W64, REG_R11, rhs)?;
        REG_R11
    } else {
        rhs
    };
    // 1. Guard divisor == 0 -> TrapKind::DivZero.
    emit_test_reg_reg(code, nw, div_r, div_r)?;
    let dz_site = *next_trap_site;
    *next_trap_site = dz_site.wrapping_add(1u32);
    let dz_pend = pending_traps.len();
    pending_traps.push(PendingTrapSite {
        fun: fid,
        site: dz_site,
        kind: TrapKind::DivZero,
        abort_code: Option::None,
        mirror_rax: mirror_abort_rax,
    });
    let dz_start = code.len();
    emit_jcc_rel32(code, X64CondX::E, 0i32);
    trap_patches.push((dz_start + 2usize, code.len(), dz_pend));

    // 2. Move dividend into `rax`.
    if lhs != REG_RAX {
        emit_mov_reg_reg(code, nw, REG_RAX, lhs)?;
    }

    // 3. Sign-extend or zero-extend into `rdx`, guarding signed `MIN / -1` -> TrapKind::Overflow.
    match sg {
        Sg::S => {
            emit_alu_reg_imm(code, nw, 7u32, div_r, -1i32)?;
            let skip_start = code.len();
            emit_jcc_rel8(code, X64CondX::Ne, 0i8);
            let skip_after = code.len();
            let min_bits: u64 = match nw {
                W::W64 => 0x8000_0000_0000_0000u64,
                _ => 0x0000_0000_8000_0000u64,
            };
            emit_mov_reg_imm64(code, REG_R10, min_bits)?;
            emit_cmp_reg_reg(code, nw, REG_RAX, REG_R10)?;
            let ov_site = *next_trap_site;
            *next_trap_site = ov_site.wrapping_add(1u32);
            let ov_pend = pending_traps.len();
            pending_traps.push(PendingTrapSite {
                fun: fid,
                site: ov_site,
                kind: TrapKind::Overflow,
                abort_code: Option::None,
                mirror_rax: mirror_abort_rax,
            });
            let ov_start = code.len();
            emit_jcc_rel32(code, X64CondX::E, 0i32);
            trap_patches.push((ov_start + 2usize, code.len(), ov_pend));
            let after_ov = code.len();
            let skip_rel = after_ov - skip_after;
            if skip_rel > 127usize {
                return Result::Err(EmitErr::BranchOutOfRange(i32::MAX));
            }
            code.update(skip_start + 1usize, |b| *b = u8::narrow(skip_rel));
            emit_cqo_cdq(code, nw)?;
        }
        Sg::U => {
            emit_xor_zero_reg(code, REG_RDX)?;
        }
    }

    // 4. Execute hardware `idiv` / `div` and move quotient (`rax`) or remainder (`rdx`) to `rd`.
    emit_div1_reg(code, nw, sg, div_r)?;
    let res_reg = if is_rem { REG_RDX } else { REG_RAX };
    if rd != res_reg {
        emit_mov_reg_reg(code, nw, rd, res_reg)?;
    }
    Result::Ok(())
}

// ---- `X64Emitter`: Function Machine-Code Emission ---------------------------------------------------

/// Untrusted x86-64 machine-code emitter producing variable-length relocatable bytes and
/// `LayoutWitnessX` for `layout_check::<X64Isa>` verification.
pub struct X64Emitter {
    /// Whether to emit `r11`-counted 4 KiB probe prologues whenever `frame.needs_probe` holds.
    pub emit_probes: bool,
    /// Whether `Abort(u16)` trap stubs mirror the abort code into `rax` in addition to `rdi`.
    pub mirror_abort_rax: bool,
}

impl Default for X64Emitter {
    open(pub) fn default() -> (e: X64Emitter)
        ensures e.emit_probes && !e.mirror_abort_rax
    {
        X64Emitter {
            emit_probes: true,
            mirror_abort_rax: false,
        }
    }
}

impl X64Emitter {
    /// Emits variable-length x86-64 machine code, relocations, out-of-line `ud2` trap stubs,
    /// and the `LayoutWitnessX` for physical function `fp`.
    pub fn emit_function<Wo: Oracle, X: Exts>(
        &self,
        fid: FunId,
        fp: &FunArena<X64PhysD<Wo, X>>,
        frame: FrameLayout,
        ifaces: &MachIfaces,
    ) -> (r: Result<EmittedFun, EmitErr>) with PassRow
        requires tree_entries_sorted(fp.blocks.view())
        ensures match r {
            Result::Ok(em) => em.fid == fid
                && (em.witness.code_len as usize) == em.code.len(),
            Result::Err(_) => true,
        }
    {
        let _ = ifaces;
        let mut code: Vec<u8> = Vec::new();
        let mut relocs: Vec<RelocRequest> = Vec::new();
        // Block branch patch entries: (disp32_patch_off, next_insn_off, target_blk_id)
        let mut blk_patches: Vec<(usize, usize, u32)> = Vec::new();
        // Trap stub branch patch entries: (disp32_patch_off, next_insn_off, pending_trap_idx)
        let mut trap_patches: Vec<(usize, usize, usize)> = Vec::new();
        let mut pending_traps: Vec<PendingTrapSite> = Vec::new();

        // Start synthetic TrapIf site IDs strictly above any explicit `Term::Trap(tc)` site ID
        // so `verify_trap_table_distinct_pcs` sees distinct `(fun, site)` entries.
        let mut next_trap_site: u32 = 0u32;
        let pre_blks = fp.blocks.as_slice();
        for bi in 0usize..pre_blks.len() {
            if let Term::Trap(tc) = &pre_blks[bi].1.term {
                if tc.site >= next_trap_site {
                    next_trap_site = tc.site.wrapping_add(1u32);
                }
            }
        }

        // 1. Emit SysV AMD64 prologue (frame pointer, callee-save pushes, stack allocation/probes).
        if !frame.is_frameless_leaf {
            if frame.pushes_rbp {
                emit_push_reg(&mut code, REG_RBP)?;
                emit_mov_reg_reg(&mut code, W::W64, REG_RBP, REG_RSP)?;
            }
            let push_regs: [u32; 5] = [REG_RBX, REG_R12, REG_R13, REG_R14, REG_R15];
            for pi in 0usize..5usize {
                let r = push_regs[pi];
                if frame.callee_save.saved_mask.test(r) {
                    emit_push_reg(&mut code, r)?;
                }
            }
            if frame.frame_bytes > 0u32 {
                if self.emit_probes && frame.needs_probe {
                    let plan = plan_probe_prologue(frame.frame_bytes);
                    let probe_bytes = emit_probe_prologue_bytes(plan);
                    for pi in 0usize..probe_bytes.len() {
                        code.push(probe_bytes[pi]);
                    }
                } else {
                    if frame.frame_bytes > 0x7fff_ffffu32 {
                        return Result::Err(EmitErr::ImmOutOfRange(i32::MAX));
                    }
                    emit_alu_reg_imm(
                        &mut code,
                        W::W64,
                        5u32,
                        REG_RSP,
                        frame.frame_bytes.cast_signed(),
                    )?;
                }
            }
        }

        // 2. Emit every basic block in sorted block-ID order, recording exact variable-length byte offsets.
        let blks = fp.blocks.as_slice();
        let mut blk_offset_map: Vec<(u32, u32)> = Vec::with_capacity(blks.len());
        let mut blk_offsets: Radix<u32> = Radix::new();

        for bi in 0usize..blks.len() {
            let blk_id = blks[bi].0;
            let blk = &blks[bi].1;
            if code.len() > (u32::MAX as usize) {
                return Result::Err(EmitErr::InsnTooLong(u32::MAX));
            }
            let blk_byte_off = u32::narrow(code.len());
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

            let mut next_res_slot: u32 = u32::truncate(blk.params.len());
            for ai in 0usize..blk.body.len() {
                let inst = &blk.body[ai].0;
                let res_count = u32::truncate(blk.body[ai].1.len());
                let rd = slot_to_gpr(next_res_slot);

                match inst {
                    Inst::Op(phys_op, args) => match *phys_op {
                        X64PhysOpX::ProbeTouch(_) => {
                            for pi in 0usize..5usize {
                                code.push(PROBE_BYTES_OR_RSP[pi]);
                            }
                        }
                        X64PhysOpX::MovLoadPhys(w, base_reg, byte_off) => {
                            if byte_off < (i32::MIN as i64) || byte_off > (i32::MAX as i64) {
                                return Result::Err(EmitErr::ImmOutOfRange(i32::truncate(byte_off)));
                            }
                            emit_mov_mem_disp(
                                &mut code,
                                w,
                                true,
                                rd,
                                base_reg,
                                i32::narrow(byte_off),
                            )?;
                        }
                        X64PhysOpX::MovStorePhys(w, base_reg, byte_off) => {
                            if byte_off < (i32::MIN as i64) || byte_off > (i32::MAX as i64) {
                                return Result::Err(EmitErr::ImmOutOfRange(i32::truncate(byte_off)));
                            }
                            let src = if !args.is_empty() {
                                materialize_opnd(&mut code, &args[0usize], REG_R10)?
                            } else {
                                REG_RAX
                            };
                            emit_mov_mem_disp(
                                &mut code,
                                w,
                                false,
                                src,
                                base_reg,
                                i32::narrow(byte_off),
                            )?;
                        }
                        X64PhysOpX::TrapIf(kind, abort_opt) => {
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
                                abort_code: abort_u16,
                                mirror_rax: self.mirror_abort_rax,
                            });
                            if !args.is_empty() {
                                let cond_r = materialize_opnd(&mut code, &args[0usize], REG_R10)?;
                                emit_test_reg_reg(&mut code, W::W64, cond_r, cond_r)?;
                            }
                            let br_start = code.len();
                            emit_jcc_rel32(&mut code, X64CondX::Ne, 0i32);
                            trap_patches.push((br_start + 2usize, code.len(), pend_idx));
                        }
                        X64PhysOpX::Sel(sel_op) => match sel_op {
                            X64SelOpX::TwoAddrAlu(bin, w) => {
                                let nw = normalize_x64_w(w);
                                let lhs = if !args.is_empty() {
                                    materialize_opnd(&mut code, &args[0usize], REG_R10)?
                                } else {
                                    REG_RAX
                                };
                                let rhs = if args.len() >= 2usize {
                                    materialize_opnd(&mut code, &args[1usize], REG_R11)?
                                } else {
                                    REG_RCX
                                };
                                let safe_rhs =
                                    prepare_two_addr(&mut code, nw, rd, lhs, rhs, REG_R11)?;
                                if bin == Bin::Mul {
                                    emit_imul2_reg(&mut code, nw, rd, safe_rhs)?;
                                } else {
                                    emit_alu_reg_reg(&mut code, nw, bin, rd, safe_rhs)?;
                                }
                            }
                            X64SelOpX::AddTrap(sg, w) => {
                                let nw = normalize_x64_w(w);
                                let lhs = if !args.is_empty() {
                                    materialize_opnd(&mut code, &args[0usize], REG_R10)?
                                } else {
                                    REG_RAX
                                };
                                let rhs = if args.len() >= 2usize {
                                    materialize_opnd(&mut code, &args[1usize], REG_R11)?
                                } else {
                                    REG_RCX
                                };
                                let safe_rhs =
                                    prepare_two_addr(&mut code, nw, rd, lhs, rhs, REG_R11)?;
                                emit_alu_reg_reg(&mut code, nw, Bin::Add, rd, safe_rhs)?;
                                let cond = match sg {
                                    Sg::U => X64CondX::B,
                                    Sg::S => X64CondX::O,
                                };
                                let site_id = next_trap_site;
                                next_trap_site = next_trap_site.wrapping_add(1u32);
                                let pend_idx = pending_traps.len();
                                pending_traps.push(PendingTrapSite {
                                    fun: fid,
                                    site: site_id,
                                    kind: TrapKind::Overflow,
                                    abort_code: Option::None,
                                    mirror_rax: self.mirror_abort_rax,
                                });
                                let br_start = code.len();
                                emit_jcc_rel32(&mut code, cond, 0i32);
                                trap_patches.push((br_start + 2usize, code.len(), pend_idx));
                            }
                            X64SelOpX::SubTrap(sg, w) => {
                                let nw = normalize_x64_w(w);
                                let lhs = if !args.is_empty() {
                                    materialize_opnd(&mut code, &args[0usize], REG_R10)?
                                } else {
                                    REG_RAX
                                };
                                let rhs = if args.len() >= 2usize {
                                    materialize_opnd(&mut code, &args[1usize], REG_R11)?
                                } else {
                                    REG_RCX
                                };
                                let safe_rhs =
                                    prepare_two_addr(&mut code, nw, rd, lhs, rhs, REG_R11)?;
                                emit_alu_reg_reg(&mut code, nw, Bin::Sub, rd, safe_rhs)?;
                                let cond = match sg {
                                    Sg::U => X64CondX::B,
                                    Sg::S => X64CondX::O,
                                };
                                let site_id = next_trap_site;
                                next_trap_site = next_trap_site.wrapping_add(1u32);
                                let pend_idx = pending_traps.len();
                                pending_traps.push(PendingTrapSite {
                                    fun: fid,
                                    site: site_id,
                                    kind: TrapKind::Overflow,
                                    abort_code: Option::None,
                                    mirror_rax: self.mirror_abort_rax,
                                });
                                let br_start = code.len();
                                emit_jcc_rel32(&mut code, cond, 0i32);
                                trap_patches.push((br_start + 2usize, code.len(), pend_idx));
                            }
                            X64SelOpX::ImulTrap(sg, w) => {
                                let nw = normalize_x64_w(w);
                                let lhs = if !args.is_empty() {
                                    materialize_opnd(&mut code, &args[0usize], REG_R10)?
                                } else {
                                    REG_RAX
                                };
                                let rhs = if args.len() >= 2usize {
                                    materialize_opnd(&mut code, &args[1usize], REG_R11)?
                                } else {
                                    REG_RCX
                                };
                                match sg {
                                    Sg::S => {
                                        let safe_rhs = prepare_two_addr(
                                            &mut code, nw, rd, lhs, rhs, REG_R11,
                                        )?;
                                        emit_imul2_reg(&mut code, nw, rd, safe_rhs)?;
                                    }
                                    Sg::U => {
                                        let safe_rhs = prepare_two_addr(
                                            &mut code, nw, REG_RAX, lhs, rhs, REG_R11,
                                        )?;
                                        emit_mul1_reg(&mut code, nw, Sg::U, safe_rhs)?;
                                        if rd != REG_RAX {
                                            emit_mov_reg_reg(&mut code, nw, rd, REG_RAX)?;
                                        }
                                    }
                                }
                                let site_id = next_trap_site;
                                next_trap_site = next_trap_site.wrapping_add(1u32);
                                let pend_idx = pending_traps.len();
                                pending_traps.push(PendingTrapSite {
                                    fun: fid,
                                    site: site_id,
                                    kind: TrapKind::Overflow,
                                    abort_code: Option::None,
                                    mirror_rax: self.mirror_abort_rax,
                                });
                                let br_start = code.len();
                                emit_jcc_rel32(&mut code, X64CondX::O, 0i32);
                                trap_patches.push((br_start + 2usize, code.len(), pend_idx));
                            }
                            X64SelOpX::CqoIdiv(sg, w, is_rem) => {
                                let nw = normalize_x64_w(w);
                                let lhs = if !args.is_empty() {
                                    materialize_opnd(&mut code, &args[0usize], REG_R10)?
                                } else {
                                    REG_RAX
                                };
                                let rhs = if args.len() >= 2usize {
                                    materialize_opnd(&mut code, &args[1usize], REG_R11)?
                                } else {
                                    REG_RCX
                                };
                                emit_guarded_div_rem(
                                    &mut code,
                                    fid,
                                    nw,
                                    sg,
                                    is_rem,
                                    rd,
                                    lhs,
                                    rhs,
                                    self.mirror_abort_rax,
                                    &mut next_trap_site,
                                    &mut pending_traps,
                                    &mut trap_patches,
                                )?;
                            }
                            X64SelOpX::ShiftCl(bin, sg, w) => {
                                let nw = normalize_x64_w(w);
                                let val_r = if !args.is_empty() {
                                    materialize_opnd(&mut code, &args[0usize], REG_R10)?
                                } else {
                                    REG_RAX
                                };
                                let cnt_r = if args.len() >= 2usize {
                                    materialize_opnd(&mut code, &args[1usize], REG_R11)?
                                } else {
                                    REG_RCX
                                };
                                emit_shift_reg_reg(&mut code, nw, bin, sg, rd, val_r, cnt_r)?;
                            }
                            X64SelOpX::LeaAddr => {
                                let base_r = if !args.is_empty() {
                                    materialize_opnd(&mut code, &args[0usize], REG_R10)?
                                } else {
                                    REG_RAX
                                };
                                let idx_r = if args.len() >= 2usize {
                                    materialize_opnd(&mut code, &args[1usize], REG_R11)?
                                } else {
                                    REG_RCX
                                };
                                let scale: u8 = if args.len() >= 3usize {
                                    match &args[2usize] {
                                        Opnd::Lit(Val::Word(_, s)) => {
                                            if *s > 3u64 {
                                                return Result::Err(EmitErr::InvalidScale(
                                                    u8::truncate(*s),
                                                ));
                                            }
                                            u8::narrow(*s)
                                        }
                                        _ => 0u8,
                                    }
                                } else {
                                    0u8
                                };
                                let disp_i32: i32 = if args.len() >= 4usize {
                                    match &args[3usize] {
                                        Opnd::Lit(Val::Word(_, d)) => {
                                            let ds = d.cast_signed();
                                            if ds < (i32::MIN as i64) || ds > (i32::MAX as i64) {
                                                return Result::Err(EmitErr::ImmOutOfRange(
                                                    i32::truncate(ds),
                                                ));
                                            }
                                            i32::narrow(ds)
                                        }
                                        _ => 0i32,
                                    }
                                } else {
                                    0i32
                                };
                                emit_lea_sib(&mut code, rd, base_r, idx_r, scale, disp_i32)?;
                            }
                            X64SelOpX::Lzcnt(w) => {
                                let src = if !args.is_empty() {
                                    materialize_opnd(&mut code, &args[0usize], REG_R10)?
                                } else {
                                    REG_RAX
                                };
                                emit_bit_cnt(&mut code, normalize_x64_w(w), 0xbdu8, rd, src)?;
                            }
                            X64SelOpX::Tzcnt(w) => {
                                let src = if !args.is_empty() {
                                    materialize_opnd(&mut code, &args[0usize], REG_R10)?
                                } else {
                                    REG_RAX
                                };
                                emit_bit_cnt(&mut code, normalize_x64_w(w), 0xbcu8, rd, src)?;
                            }
                            X64SelOpX::Popcnt(w) => {
                                let src = if !args.is_empty() {
                                    materialize_opnd(&mut code, &args[0usize], REG_R10)?
                                } else {
                                    REG_RAX
                                };
                                emit_bit_cnt(&mut code, normalize_x64_w(w), 0xb8u8, rd, src)?;
                            }
                            X64SelOpX::Bswap(w) => {
                                let nw = normalize_x64_w(w);
                                let src = if !args.is_empty() {
                                    materialize_opnd(&mut code, &args[0usize], REG_R10)?
                                } else {
                                    REG_RAX
                                };
                                if rd != src {
                                    emit_mov_reg_reg(&mut code, nw, rd, src)?;
                                }
                                emit_bswap(&mut code, nw, rd)?;
                            }
                            X64SelOpX::Crc32c(w) => {
                                let crc_r = if !args.is_empty() {
                                    materialize_opnd(&mut code, &args[0usize], REG_R10)?
                                } else {
                                    REG_RAX
                                };
                                let data_r = if args.len() >= 2usize {
                                    materialize_opnd(&mut code, &args[1usize], REG_R11)?
                                } else {
                                    REG_RCX
                                };
                                let safe_data =
                                    prepare_two_addr(&mut code, W::W64, rd, crc_r, data_r, REG_R11)?;
                                emit_crc32c(&mut code, w, rd, safe_data)?;
                            }
                            X64SelOpX::Mir(mir_op) => match mir_op {
                                MirOpX::Wrap(bin, w, pk) => {
                                    let nw = normalize_x64_w(w);
                                    let sg = if pk.is_signed() { Sg::S } else { Sg::U };
                                    if (bin == Bin::Shl || bin == Bin::Shr) && args.len() >= 2usize
                                    {
                                        let lhs =
                                            materialize_opnd(&mut code, &args[0usize], REG_R10)?;
                                        match &args[1usize] {
                                            Opnd::Lit(Val::Word(_, k)) => {
                                                if rd != lhs {
                                                    emit_mov_reg_reg(&mut code, nw, rd, lhs)?;
                                                }
                                                emit_shift_imm8(
                                                    &mut code,
                                                    nw,
                                                    bin,
                                                    sg,
                                                    rd,
                                                    u8::truncate(*k & 63u64),
                                                )?;
                                            }
                                            _ => {
                                                let cnt_r = materialize_opnd(
                                                    &mut code,
                                                    &args[1usize],
                                                    REG_R11,
                                                )?;
                                                emit_shift_reg_reg(
                                                    &mut code, nw, bin, sg, rd, lhs, cnt_r,
                                                )?;
                                            }
                                        }
                                    } else if bin == Bin::Div || bin == Bin::Rem {
                                        let lhs = if !args.is_empty() {
                                            materialize_opnd(&mut code, &args[0usize], REG_R10)?
                                        } else {
                                            REG_RAX
                                        };
                                        let rhs = if args.len() >= 2usize {
                                            materialize_opnd(&mut code, &args[1usize], REG_R11)?
                                        } else {
                                            REG_RCX
                                        };
                                        emit_guarded_div_rem(
                                            &mut code,
                                            fid,
                                            nw,
                                            sg,
                                            bin == Bin::Rem,
                                            rd,
                                            lhs,
                                            rhs,
                                            self.mirror_abort_rax,
                                            &mut next_trap_site,
                                            &mut pending_traps,
                                            &mut trap_patches,
                                        )?;
                                    } else {
                                        let lhs = if !args.is_empty() {
                                            materialize_opnd(&mut code, &args[0usize], REG_R10)?
                                        } else {
                                            REG_RAX
                                        };
                                        let rhs = if args.len() >= 2usize {
                                            materialize_opnd(&mut code, &args[1usize], REG_R11)?
                                        } else {
                                            REG_RCX
                                        };
                                        let safe_rhs = prepare_two_addr(
                                            &mut code, nw, rd, lhs, rhs, REG_R11,
                                        )?;
                                        if bin == Bin::Mul {
                                            emit_imul2_reg(&mut code, nw, rd, safe_rhs)?;
                                        } else {
                                            emit_alu_reg_reg(&mut code, nw, bin, rd, safe_rhs)?;
                                        }
                                    }
                                }
                                MirOpX::Chk(bin, sg, w) => {
                                    let nw = normalize_x64_w(w);
                                    let lhs = if !args.is_empty() {
                                        materialize_opnd(&mut code, &args[0usize], REG_R10)?
                                    } else {
                                        REG_RAX
                                    };
                                    let rhs = if args.len() >= 2usize {
                                        materialize_opnd(&mut code, &args[1usize], REG_R11)?
                                    } else {
                                        REG_RCX
                                    };
                                    if bin == Bin::Div || bin == Bin::Rem {
                                        emit_guarded_div_rem(
                                            &mut code,
                                            fid,
                                            nw,
                                            sg,
                                            bin == Bin::Rem,
                                            rd,
                                            lhs,
                                            rhs,
                                            self.mirror_abort_rax,
                                            &mut next_trap_site,
                                            &mut pending_traps,
                                            &mut trap_patches,
                                        )?;
                                    } else if bin == Bin::Add || bin == Bin::Sub {
                                        let safe_rhs = prepare_two_addr(
                                            &mut code, nw, rd, lhs, rhs, REG_R11,
                                        )?;
                                        emit_alu_reg_reg(&mut code, nw, bin, rd, safe_rhs)?;
                                        let cond = match sg {
                                            Sg::U => X64CondX::B,
                                            Sg::S => X64CondX::O,
                                        };
                                        let site_id = next_trap_site;
                                        next_trap_site = next_trap_site.wrapping_add(1u32);
                                        let pend_idx = pending_traps.len();
                                        pending_traps.push(PendingTrapSite {
                                            fun: fid,
                                            site: site_id,
                                            kind: TrapKind::Overflow,
                                            abort_code: Option::None,
                                            mirror_rax: self.mirror_abort_rax,
                                        });
                                        let br_start = code.len();
                                        emit_jcc_rel32(&mut code, cond, 0i32);
                                        trap_patches.push((br_start + 2usize, code.len(), pend_idx));
                                    } else if bin == Bin::Mul {
                                        match sg {
                                            Sg::S => {
                                                let safe_rhs = prepare_two_addr(
                                                    &mut code, nw, rd, lhs, rhs, REG_R11,
                                                )?;
                                                emit_imul2_reg(&mut code, nw, rd, safe_rhs)?;
                                            }
                                            Sg::U => {
                                                let safe_rhs = prepare_two_addr(
                                                    &mut code, nw, REG_RAX, lhs, rhs, REG_R11,
                                                )?;
                                                emit_mul1_reg(&mut code, nw, Sg::U, safe_rhs)?;
                                                if rd != REG_RAX {
                                                    emit_mov_reg_reg(&mut code, nw, rd, REG_RAX)?;
                                                }
                                            }
                                        }
                                        let site_id = next_trap_site;
                                        next_trap_site = next_trap_site.wrapping_add(1u32);
                                        let pend_idx = pending_traps.len();
                                        pending_traps.push(PendingTrapSite {
                                            fun: fid,
                                            site: site_id,
                                            kind: TrapKind::Overflow,
                                            abort_code: Option::None,
                                            mirror_rax: self.mirror_abort_rax,
                                        });
                                        let br_start = code.len();
                                        emit_jcc_rel32(&mut code, X64CondX::O, 0i32);
                                        trap_patches.push((br_start + 2usize, code.len(), pend_idx));
                                    } else if bin == Bin::Shl || bin == Bin::Shr {
                                        let width_bits = i32::narrow(w.bits() as i64);
                                        emit_alu_reg_imm(&mut code, W::W64, 7u32, rhs, width_bits)?;
                                        let site_id = next_trap_site;
                                        next_trap_site = next_trap_site.wrapping_add(1u32);
                                        let pend_idx = pending_traps.len();
                                        pending_traps.push(PendingTrapSite {
                                            fun: fid,
                                            site: site_id,
                                            kind: TrapKind::Overflow,
                                            abort_code: Option::None,
                                            mirror_rax: self.mirror_abort_rax,
                                        });
                                        let br_start = code.len();
                                        emit_jcc_rel32(&mut code, X64CondX::Ae, 0i32);
                                        trap_patches.push((br_start + 2usize, code.len(), pend_idx));
                                        emit_shift_reg_reg(&mut code, nw, bin, sg, rd, lhs, rhs)?;
                                    } else {
                                        return Result::Err(EmitErr::UnsupportedOp);
                                    }
                                }
                                MirOpX::Cmp(rel, sg, w) => {
                                    let lhs = if !args.is_empty() {
                                        materialize_opnd(&mut code, &args[0usize], REG_R10)?
                                    } else {
                                        REG_RAX
                                    };
                                    let rhs = if args.len() >= 2usize {
                                        materialize_opnd(&mut code, &args[1usize], REG_R11)?
                                    } else {
                                        REG_RCX
                                    };
                                    emit_cmp_reg_reg(&mut code, normalize_x64_w(w), lhs, rhs)?;
                                    emit_setcc_reg8(&mut code, cmp_rel_to_cond(rel, sg), rd)?;
                                    emit_movzx_b8(&mut code, rd, rd)?;
                                }
                                MirOpX::Not(w) => {
                                    let nw = normalize_x64_w(w);
                                    let src = if !args.is_empty() {
                                        materialize_opnd(&mut code, &args[0usize], REG_R10)?
                                    } else {
                                        REG_RAX
                                    };
                                    if rd != src {
                                        emit_mov_reg_reg(&mut code, nw, rd, src)?;
                                    }
                                    emit_not_reg(&mut code, nw, rd)?;
                                }
                                MirOpX::BNot => {
                                    let src = if !args.is_empty() {
                                        materialize_opnd(&mut code, &args[0usize], REG_R10)?
                                    } else {
                                        REG_RAX
                                    };
                                    emit_test_reg_reg(&mut code, W::W64, src, src)?;
                                    emit_setcc_reg8(&mut code, X64CondX::E, rd)?;
                                    emit_movzx_b8(&mut code, rd, rd)?;
                                }
                                MirOpX::Select => {
                                    let raw_c = if !args.is_empty() {
                                        materialize_opnd(&mut code, &args[0usize], REG_R10)?
                                    } else {
                                        REG_RAX
                                    };
                                    let c = if raw_c == rd {
                                        emit_mov_reg_reg(&mut code, W::W64, REG_R10, raw_c)?;
                                        REG_R10
                                    } else {
                                        raw_c
                                    };
                                    let raw_t = if args.len() >= 2usize {
                                        materialize_opnd(&mut code, &args[1usize], REG_R11)?
                                    } else {
                                        REG_RCX
                                    };
                                    let safe_t = if raw_t == rd {
                                        emit_mov_reg_reg(&mut code, W::W64, REG_R11, raw_t)?;
                                        REG_R11
                                    } else {
                                        raw_t
                                    };
                                    let f_r = if args.len() >= 3usize {
                                        materialize_opnd(&mut code, &args[2usize], rd)?
                                    } else {
                                        REG_RDX
                                    };
                                    if rd != f_r {
                                        emit_mov_reg_reg(&mut code, W::W64, rd, f_r)?;
                                    }
                                    emit_test_reg_reg(&mut code, W::W64, c, c)?;
                                    emit_cmovcc_reg(&mut code, W::W64, X64CondX::Ne, rd, safe_t)?;
                                }
                                MirOpX::Load(_) => {
                                    let base = if !args.is_empty() {
                                        materialize_opnd(&mut code, &args[0usize], REG_R10)?
                                    } else {
                                        REG_RAX
                                    };
                                    emit_mov_mem_disp(&mut code, W::W64, true, rd, base, 0i32)?;
                                }
                                MirOpX::Store(_) => {
                                    let base = if !args.is_empty() {
                                        materialize_opnd(&mut code, &args[0usize], REG_R10)?
                                    } else {
                                        REG_RAX
                                    };
                                    let val = if args.len() >= 2usize {
                                        materialize_opnd(&mut code, &args[1usize], REG_R11)?
                                    } else {
                                        REG_RCX
                                    };
                                    emit_mov_mem_disp(&mut code, W::W64, false, val, base, 0i32)?;
                                }
                                MirOpX::PtrAdd(_) => {
                                    let lhs = if !args.is_empty() {
                                        materialize_opnd(&mut code, &args[0usize], REG_R10)?
                                    } else {
                                        REG_RAX
                                    };
                                    let rhs = if args.len() >= 2usize {
                                        materialize_opnd(&mut code, &args[1usize], REG_R11)?
                                    } else {
                                        REG_RCX
                                    };
                                    let safe_rhs =
                                        prepare_two_addr(&mut code, W::W64, rd, lhs, rhs, REG_R11)?;
                                    emit_alu_reg_reg(&mut code, W::W64, Bin::Add, rd, safe_rhs)?;
                                }
                                MirOpX::FnRef(target_fid) => {
                                    let lea_start = code.len();
                                    emit_lea_rip_rel32(&mut code, rd, 0i32)?;
                                    if lea_start + 3usize > (u32::MAX as usize) {
                                        return Result::Err(EmitErr::InsnTooLong(u32::MAX));
                                    }
                                    relocs.push(RelocRequest {
                                        pc_off: u32::narrow(lea_start + 3usize),
                                        kind: X64RelocKind::RipRel32,
                                        target: Callee::Direct(target_fid),
                                        addend: -4i32,
                                    });
                                }
                                MirOpX::TokOp(_) => {
                                    // Linear ghost token operations erase to zero machine bytes.
                                }
                                _ => {
                                    let src = if !args.is_empty() {
                                        opnd_to_gpr(&args[0usize], rd)
                                    } else {
                                        rd
                                    };
                                    if rd != src {
                                        emit_mov_reg_reg(&mut code, W::W64, rd, src)?;
                                    } else {
                                        emit_nop(&mut code);
                                    }
                                }
                            },
                        },
                    },
                    Inst::Call(callee, _) => {
                        let call_start = code.len();
                        emit_call_rel32(&mut code, 0i32);
                        if call_start + 1usize > (u32::MAX as usize) {
                            return Result::Err(EmitErr::InsnTooLong(u32::MAX));
                        }
                        relocs.push(RelocRequest {
                            pc_off: u32::narrow(call_start + 1usize),
                            kind: X64RelocKind::CallRel32,
                            target: *callee,
                            addend: -4i32,
                        });
                    }
                    Inst::CallInd(tgt, _) => {
                        let tgt_r = materialize_opnd(&mut code, tgt, REG_R10)?;
                        emit_call_ind_reg(&mut code, tgt_r)?;
                    }
                }
                next_res_slot = next_res_slot.wrapping_add(res_count);
            }

            // Emit block terminator.
            match &blk.term {
                Term::Jump(edge) => {
                    let jmp_start = code.len();
                    emit_jmp_rel32(&mut code, 0i32);
                    blk_patches.push((jmp_start + 1usize, code.len(), edge.to));
                }
                Term::Branch(cond, t_edge, f_edge) => {
                    let c_reg = materialize_opnd(&mut code, cond, REG_R10)?;
                    emit_test_reg_reg(&mut code, W::W64, c_reg, c_reg)?;
                    let t_start = code.len();
                    emit_jcc_rel32(&mut code, X64CondX::Ne, 0i32);
                    blk_patches.push((t_start + 2usize, code.len(), t_edge.to));
                    let f_start = code.len();
                    emit_jmp_rel32(&mut code, 0i32);
                    blk_patches.push((f_start + 1usize, code.len(), f_edge.to));
                }
                Term::Switch(scrut, cases, def_edge) => {
                    let s_reg = materialize_opnd(&mut code, scrut, REG_R10)?;
                    let cs = cases.as_slice();
                    for ci in 0usize..cs.len() {
                        emit_mov_reg_imm64(&mut code, REG_R11, cs[ci].0)?;
                        emit_cmp_reg_reg(&mut code, W::W64, s_reg, REG_R11)?;
                        let c_start = code.len();
                        emit_jcc_rel32(&mut code, X64CondX::E, 0i32);
                        blk_patches.push((c_start + 2usize, code.len(), cs[ci].1.to));
                    }
                    let d_start = code.len();
                    emit_jmp_rel32(&mut code, 0i32);
                    blk_patches.push((d_start + 1usize, code.len(), def_edge.to));
                }
                Term::TailCall(callee, _) => {
                    emit_epilogue(&mut code, &frame)?;
                    let jmp_start = code.len();
                    emit_jmp_rel32(&mut code, 0i32);
                    if jmp_start + 1usize > (u32::MAX as usize) {
                        return Result::Err(EmitErr::InsnTooLong(u32::MAX));
                    }
                    relocs.push(RelocRequest {
                        pc_off: u32::narrow(jmp_start + 1usize),
                        kind: X64RelocKind::JmpRel32,
                        target: *callee,
                        addend: -4i32,
                    });
                }
                Term::Return(vals) => {
                    if vals.len() >= 2usize {
                        let r0 = materialize_opnd(&mut code, &vals[0usize], REG_R10)?;
                        let r1 = materialize_opnd(&mut code, &vals[1usize], REG_R11)?;
                        let safe_r1 = if r1 == REG_RAX {
                            emit_mov_reg_reg(&mut code, W::W64, REG_R11, r1)?;
                            REG_R11
                        } else {
                            r1
                        };
                        if r0 != REG_RAX {
                            emit_mov_reg_reg(&mut code, W::W64, REG_RAX, r0)?;
                        }
                        if safe_r1 != REG_RDX {
                            emit_mov_reg_reg(&mut code, W::W64, REG_RDX, safe_r1)?;
                        }
                    } else if vals.len() == 1usize {
                        let r0 = materialize_opnd(&mut code, &vals[0usize], REG_RAX)?;
                        if r0 != REG_RAX {
                            emit_mov_reg_reg(&mut code, W::W64, REG_RAX, r0)?;
                        }
                    }
                    emit_epilogue(&mut code, &frame)?;
                    emit_ret(&mut code);
                }
                Term::Trap(tc) => {
                    let pend_idx = pending_traps.len();
                    pending_traps.push(PendingTrapSite {
                        fun: tc.fun,
                        site: tc.site,
                        kind: tc.kind,
                        abort_code: tc.kind.abort_code(),
                        mirror_rax: self.mirror_abort_rax,
                    });
                    let jmp_start = code.len();
                    emit_jmp_rel32(&mut code, 0i32);
                    trap_patches.push((jmp_start + 1usize, code.len(), pend_idx));
                }
            }
        }

        // 3. Emit out-of-line `ud2` trap stubs after all hot blocks.
        if code.len() > (u32::MAX as usize) {
            return Result::Err(EmitErr::InsnTooLong(u32::MAX));
        }
        let stubs_base_off = u32::narrow(code.len());
        let mut trap_table = TrapTable::new();
        let stubs = match emit_trap_stubs(stubs_base_off, pending_traps.as_slice(), &mut trap_table)
        {
            Result::Ok(s) => s,
            Result::Err(_) => return Result::Err(EmitErr::TrapTableFailed),
        };
        for si in 0usize..stubs.len() {
            let sb = stubs[si].bytes.as_slice();
            for wi in 0usize..sb.len() {
                code.push(sb[wi]);
            }
        }

        if code.len() > (u32::MAX as usize) {
            return Result::Err(EmitErr::InsnTooLong(u32::MAX));
        }

        // 4. Patch all intra-function block branches and trap-stub branches (`rel32 = tgt - next_ip`).
        for pi in 0usize..blk_patches.len() {
            let (patch_off, next_ip, target_blk) = blk_patches[pi];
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
            if next_ip > (u32::MAX as usize) {
                return Result::Err(EmitErr::BranchOutOfRange(i32::MAX));
            }
            let next_ip_u32 = u32::narrow(next_ip);
            let rel_i64 = (tgt_off as i64) - (next_ip_u32 as i64);
            if rel_i64 < (i32::MIN as i64) || rel_i64 > (i32::MAX as i64) {
                return Result::Err(EmitErr::BranchOutOfRange(i32::truncate(rel_i64)));
            }
            patch_i32_le(&mut code, patch_off, i32::narrow(rel_i64));
        }

        for pi in 0usize..trap_patches.len() {
            let (patch_off, next_ip, stub_idx) = trap_patches[pi];
            let tgt_off = stubs[stub_idx].stub_entry_off;
            if next_ip > (u32::MAX as usize) {
                return Result::Err(EmitErr::BranchOutOfRange(i32::MAX));
            }
            let next_ip_u32 = u32::narrow(next_ip);
            let rel_i64 = (tgt_off as i64) - (next_ip_u32 as i64);
            if rel_i64 < (i32::MIN as i64) || rel_i64 > (i32::MAX as i64) {
                return Result::Err(EmitErr::BranchOutOfRange(i32::truncate(rel_i64)));
            }
            patch_i32_le(&mut code, patch_off, i32::narrow(rel_i64));
        }

        let code_len = u32::narrow(code.len());

        let witness = LayoutWitnessX {
            fid,
            seg_idx: 0u32,
            code_off: 0u32,
            code_len,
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
