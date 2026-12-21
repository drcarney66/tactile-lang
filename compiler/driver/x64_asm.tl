//! Per-function x86_64 instruction stream for the native back end (`compiler/driver/x64_asm.tl`).
//!
//! Thin wrapper over the `machine/x64/emit.tl` encoders. Registers in use are all caller-saved
//! (`rax rcx rdx rsi rdi r8-r11`) plus `rbp`/`rsp`; no value stays in a register across MIR
//! instructions, and only parameter words cross a block edge in registers.

use crate::x64_layout::X64_MAX_SUB_FRAME;
use derive::copy::derive;
use ir::dialect::{Bin, FunId, Sg, W};
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::int::{i32, u8, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::trap::TrapKind;
use machine::x64::dialect::{
    REG_RAX, REG_RBP, REG_RCX, REG_RDI, REG_RDX, REG_RSI, REG_RSP, X64CondX,
};
use machine::x64::emit::{
    EmitErr, append_u32_le, encode_modrm, encode_rex, encode_sib, emit_alu_reg_imm, emit_call_rel32,
    emit_alu_reg_reg, emit_cmp_reg_reg, emit_cqo_cdq, emit_div1_reg, emit_imul2_reg, emit_jcc_rel32,
    emit_jmp_rel32, emit_mul1_reg, emit_pop_reg, emit_push_reg, emit_ret, emit_shift_cl,
    emit_mov_mem_disp, emit_mov_reg_imm64, emit_mov_reg_reg, emit_movzx_b8, emit_setcc_reg8,
    emit_shift_imm8, emit_test_reg_reg,
};
use machine::x64::probes::{PROBE_BYTES_OR_RSP, emit_probe_prologue_bytes, plan_probe_prologue};
use machine::x64::trap::PendingTrapSite;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::clone::Clone;

/// Largest supported stack frame.
pub const X64_MAX_FRAME_BYTES: u64 = 4194304u64;

/// Memory operand `[base + disp]`.
#[derive(Copy, Clone, Eq)]
pub struct Mem {
    pub base: u32,
    pub disp: i32,
}

impl Mem {
    pub fn at(self, off: u64) -> Mem with trap {
        Mem { base: self.base, disp: self.disp + i32::truncate(off) }
    }
}

/// Read-only data for literal arrays; `ptr_fix` are `(position, target offset)` absolute pointers.
pub struct Rodata {
    pub bytes: Vec<u8>,
    pub ptr_fix: Vec<(usize, u64)>,
}

impl Drop for Rodata {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let Rodata { bytes, ptr_fix } = self;
        let _ = (bytes, ptr_fix);
    }
}

pub struct Gen {
    pub code: Vec<u8>,
    /// `(rel32 position, dense block index)`.
    pub jmp_fix: Vec<(usize, usize)>,
    /// `(rel32 position, function index)`.
    pub call_fix: Vec<(usize, usize)>,
    /// `(imm64 position, rodata offset)`.
    pub ro_fix: Vec<(usize, u64)>,
    /// `(rel32 position, trap index)`.
    pub trap_fix: Vec<(usize, usize)>,
    pub traps: Vec<PendingTrapSite>,
    /// The Core0 site of each entry of `traps`, if the trapping instruction has one.
    pub trap_core: Vec<Option<u32>>,
    /// The Core0 site of the instruction or terminator being compiled.
    pub cur_site: Option<u32>,
    pub frame_used: u64,
    pub out_words: u64,
    /// The area edges stage their moves in, and its size: one for the whole function.
    pub stage_mem: Mem,
    pub stage_words: u64,
    pub fid: FunId,
    pub bad_encoding: bool,
    pub frame_overflow: bool,
    /// Some block edge needed more than loads and immediates to form its arguments.
    pub edge_converts: bool,
}

impl Drop for Gen {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let Gen {
            code,
            jmp_fix,
            call_fix,
            ro_fix,
            trap_fix,
            traps,
            trap_core,
            cur_site: _,
            frame_used: _,
            out_words: _,
            stage_mem: _,
            stage_words: _,
            fid: _,
            bad_encoding: _,
            frame_overflow: _,
            edge_converts: _,
        } = self;
        let _ = (code, jmp_fix, call_fix, ro_fix, trap_fix, traps, trap_core);
    }
}

pub fn x64_patch_u8(buf: &mut Vec<u8>, pos: usize, byte: u8) with trap {
    buf.update(pos, |x| *x = byte);
}

/// Patches the `rel32` ending at `pos + 4` to reach `target` (both offsets into `buf`).
pub fn x64_patch_rel32(buf: &mut Vec<u8>, pos: usize, target: usize) with trap {
    let rel = u32::truncate(target).wrapping_sub(u32::truncate(pos).wrapping_add(4u32));
    x64_patch_u8(buf, pos, u8::truncate(rel));
    x64_patch_u8(buf, pos + 1usize, u8::truncate(rel >> 8u32));
    x64_patch_u8(buf, pos + 2usize, u8::truncate(rel >> 16u32));
    x64_patch_u8(buf, pos + 3usize, u8::truncate(rel >> 24u32));
}

impl Gen {
    pub fn new(fid: FunId) -> Gen {
        Gen {
            code: Vec::new(),
            jmp_fix: Vec::new(),
            call_fix: Vec::new(),
            ro_fix: Vec::new(),
            trap_fix: Vec::new(),
            traps: Vec::new(),
            trap_core: Vec::new(),
            cur_site: Option::None,
            frame_used: 0u64,
            out_words: 0u64,
            stage_mem: Mem { base: REG_RBP, disp: 0i32 - 8i32 },
            stage_words: 0u64,
            fid,
            bad_encoding: false,
            frame_overflow: false,
            edge_converts: false,
        }
    }

    fn enc(&mut self, r: Result<(), EmitErr>) {
        if let Result::Err(_) = r {
            self.bad_encoding = true;
        }
    }

    /// Reserves `words` 8-byte words below `rbp`.
    pub fn alloc(&mut self, words: u64) -> Mem with trap {
        if words > X64_MAX_FRAME_BYTES / 8u64
            || self.frame_used + words * 8u64 > X64_MAX_FRAME_BYTES
        {
            self.frame_overflow = true;
            return Mem { base: REG_RBP, disp: 0i32 - 8i32 };
        }
        self.frame_used += words * 8u64;
        Mem { base: REG_RBP, disp: 0i32 - i32::truncate(self.frame_used) }
    }

    /// At least `words` words that hold nothing between two edges.
    pub fn stage(&mut self, words: u64) -> Mem with trap {
        if words > self.stage_words {
            self.stage_mem = self.alloc(words);
            self.stage_words = words;
        }
        self.stage_mem
    }

    pub fn byte(&mut self, b: u8) with Alloc {
        self.code.push(b);
    }

    pub fn mov_imm(&mut self, reg: u32, v: u64) with Alloc {
        let r = emit_mov_reg_imm64(&mut self.code, reg, v);
        self.enc(r);
    }

    /// `reg = rodata base + off`, resolved at link time.
    pub fn mov_ro(&mut self, reg: u32, off: u64) with Alloc {
        self.mov_imm(reg, 0u64);
        let pos = self.code.len() - 8usize;
        self.ro_fix.push((pos, off));
    }

    pub fn mov(&mut self, dst: u32, src: u32) with Alloc {
        let r = emit_mov_reg_reg(&mut self.code, W::W64, dst, src);
        self.enc(r);
    }

    pub fn load(&mut self, reg: u32, m: Mem) with Alloc {
        let r = emit_mov_mem_disp(&mut self.code, W::W64, true, reg, m.base, m.disp);
        self.enc(r);
    }

    pub fn store(&mut self, m: Mem, reg: u32) with Alloc {
        let r = emit_mov_mem_disp(&mut self.code, W::W64, false, reg, m.base, m.disp);
        self.enc(r);
    }

    /// Stores the low `w` bits of `reg`.
    pub fn store_w(&mut self, w: W, m: Mem, reg: u32) with Alloc {
        let r = emit_mov_mem_disp(&mut self.code, w, false, reg, m.base, m.disp);
        self.enc(r);
    }

    /// Zero-extending load of width `w`.
    pub fn load_zx(&mut self, w: W, reg: u32, m: Mem) with Alloc + trap {
        let opcode2: u8 = match w {
            W::W64 => {
                self.load(reg, m);
                return;
            }
            W::W32 => {
                let r = emit_mov_mem_disp(&mut self.code, W::W32, true, reg, m.base, m.disp);
                self.enc(r);
                return;
            }
            W::W8 => 0xb6u8,
            W::W16 => 0xb7u8,
        };
        // `movzx r32, r/m8|16` with a 32-bit displacement.
        if reg >= 8u32 || m.base >= 8u32 {
            self.byte(encode_rex(false, reg >= 8u32, false, m.base >= 8u32));
        }
        self.byte(0x0fu8);
        self.byte(opcode2);
        if (m.base & 7u32) == 4u32 {
            self.byte(encode_modrm(2u8, reg, 4u32));
            self.byte(encode_sib(0u8, 4u32, m.base));
        } else {
            self.byte(encode_modrm(2u8, reg, m.base));
        }
        append_u32_le(&mut self.code, m.disp.cast_unsigned());
    }

    /// `reg = base + disp`.
    pub fn lea(&mut self, reg: u32, m: Mem) with Alloc {
        self.mov(reg, m.base);
        if m.disp != 0i32 {
            self.alu_imm(0u32, reg, m.disp);
        }
    }

    /// Two-operand 64-bit `add`/`sub`/`and`/`or`/`xor`/`mul` (`dst = dst op src`).
    pub fn alu(&mut self, op: Bin, dst: u32, src: u32) with Alloc {
        let r = if op == Bin::Mul {
            emit_imul2_reg(&mut self.code, W::W64, dst, src)
        } else {
            emit_alu_reg_reg(&mut self.code, W::W64, op, dst, src)
        };
        self.enc(r);
    }

    /// `83/81 /ext`: 0 add, 1 or, 4 and, 5 sub, 6 xor, 7 cmp.
    pub fn alu_imm(&mut self, ext: u32, dst: u32, imm: i32) with Alloc {
        let r = emit_alu_reg_imm(&mut self.code, W::W64, ext, dst, imm);
        self.enc(r);
    }

    pub fn cmp(&mut self, a: u32, b: u32) with Alloc {
        let r = emit_cmp_reg_reg(&mut self.code, W::W64, a, b);
        self.enc(r);
    }

    pub fn test(&mut self, a: u32) with Alloc {
        let r = emit_test_reg_reg(&mut self.code, W::W64, a, a);
        self.enc(r);
    }

    fn shift_imm(&mut self, op: Bin, sg: Sg, reg: u32, k: u8) with Alloc {
        let r = emit_shift_imm8(&mut self.code, W::W64, op, sg, reg, k);
        self.enc(r);
    }

    /// Zero-extends the low `w` bits of `reg`.
    pub fn zx(&mut self, w: W, reg: u32) with Alloc {
        if w != W::W64 {
            let k = u8::truncate(64u32 - w.bits());
            self.shift_imm(Bin::Shl, Sg::U, reg, k);
            self.shift_imm(Bin::Shr, Sg::U, reg, k);
        }
    }

    /// Sign-extends the low `w` bits of `reg`.
    pub fn sx(&mut self, w: W, reg: u32) with Alloc {
        if w != W::W64 {
            let k = u8::truncate(64u32 - w.bits());
            self.shift_imm(Bin::Shl, Sg::U, reg, k);
            self.shift_imm(Bin::Shr, Sg::S, reg, k);
        }
    }

    /// `setcc` into the zero-extended 0/1 value of `reg` (`reg < 4`).
    pub fn set_bool(&mut self, cond: X64CondX, reg: u32) with Alloc {
        let r = emit_setcc_reg8(&mut self.code, cond, reg);
        self.enc(r);
        let r2 = emit_movzx_b8(&mut self.code, reg, reg);
        self.enc(r2);
    }

    /// Emits a forward or backward `jcc rel32` and returns the `rel32` position.
    pub fn jcc(&mut self, cond: X64CondX) -> usize with Alloc {
        emit_jcc_rel32(&mut self.code, cond, 0i32);
        self.code.len() - 4usize
    }

    pub fn jmp(&mut self) -> usize with Alloc {
        emit_jmp_rel32(&mut self.code, 0i32);
        self.code.len() - 4usize
    }

    /// Resolves the branch at `pos` to the current position.
    pub fn bind(&mut self, pos: usize) with trap {
        let here = self.code.len();
        x64_patch_rel32(&mut self.code, pos, here);
    }

    fn new_trap(&mut self, kind: TrapKind) -> usize with Alloc {
        let idx = self.traps.len();
        let site = u32::truncate(idx);
        self.traps.push(PendingTrapSite {
            fun: self.fid,
            site,
            kind,
            abort_code: Option::None,
            mirror_rax: false,
        });
        self.trap_core.push(self.cur_site);
        idx
    }

    pub fn trap_if(&mut self, cond: X64CondX, kind: TrapKind) with Alloc {
        let idx = self.new_trap(kind);
        let pos = self.jcc(cond);
        self.trap_fix.push((pos, idx));
    }

    pub fn trap_always(&mut self, kind: TrapKind) with Alloc {
        let idx = self.new_trap(kind);
        let pos = self.jmp();
        self.trap_fix.push((pos, idx));
    }

    /// Shifts `dst` by `cl`.
    pub fn shift_cl(&mut self, op: Bin, sg: Sg, dst: u32) with Alloc {
        let r = emit_shift_cl(&mut self.code, W::W64, op, sg, dst);
        self.enc(r);
    }

    /// `rdx:rax = rax * src` (unsigned); `OF` set when `rdx != 0`.
    pub fn mul_u(&mut self, src: u32) with Alloc {
        let r = emit_mul1_reg(&mut self.code, W::W64, Sg::U, src);
        self.enc(r);
    }

    /// `rdx:rax / src`, quotient in `rax`, remainder in `rdx`.
    pub fn div(&mut self, sg: Sg, src: u32) with Alloc {
        if sg == Sg::S {
            let r = emit_cqo_cdq(&mut self.code, W::W64);
            self.enc(r);
        } else {
            self.alu(Bin::Xor, REG_RDX, REG_RDX);
        }
        let r = emit_div1_reg(&mut self.code, W::W64, sg, src);
        self.enc(r);
    }

    /// `push rbp; mov rbp, rsp; sub rsp, frame`. Frames above `X64_MAX_SUB_FRAME` are allocated by
    /// the probe loop instead. `touch` appends `or qword [rsp], 0` to a single `sub`.
    pub fn enter(&mut self, frame: u32, touch: bool) with Alloc + div + trap {
        let r = emit_push_reg(&mut self.code, REG_RBP);
        self.enc(r);
        self.mov(REG_RBP, REG_RSP);
        if frame <= X64_MAX_SUB_FRAME {
            self.alu_imm(5u32, REG_RSP, frame.cast_signed());
            if touch {
                for i in 0usize..5usize {
                    self.byte(PROBE_BYTES_OR_RSP[i]);
                }
            }
        } else {
            let probe = emit_probe_prologue_bytes(plan_probe_prologue(frame - (frame % 8u32)));
            for i in 0usize..probe.len() {
                self.byte(probe[i]);
            }
        }
    }

    /// `call rel32` to function index `target`, resolved at link time.
    pub fn call_fix_here(&mut self, target: usize) with Alloc {
        emit_call_rel32(&mut self.code, 0i32);
        let pos = self.code.len() - 4usize;
        self.call_fix.push((pos, target));
    }

    /// `mov rsp, rbp; pop rbp; ret`.
    pub fn frame_ret(&mut self) with Alloc {
        self.mov(REG_RSP, REG_RBP);
        let r = emit_pop_reg(&mut self.code, REG_RBP);
        self.enc(r);
        emit_ret(&mut self.code);
    }

    pub fn rep_movsb(&mut self) with Alloc {
        self.byte(0xf3u8);
        self.byte(0xa4u8);
    }

    pub fn rep_movsq(&mut self) with Alloc {
        self.byte(0xf3u8);
        self.byte(0x48u8);
        self.byte(0xa5u8);
    }

    /// Copies `words` words; clobbers `rax` (and `rsi rdi rcx` for large values).
    pub fn copy_words(&mut self, dst: Mem, src: Mem, words: u64) with Alloc + trap {
        if words <= 8u64 {
            let mut k: u64 = 0u64;
            while k < words
                decreases words - k
            {
                self.load(REG_RAX, src.at(k * 8u64));
                self.store(dst.at(k * 8u64), REG_RAX);
                k += 1u64;
            }
        } else {
            self.lea(REG_RSI, src);
            self.lea(REG_RDI, dst);
            self.mov_imm(REG_RCX, words);
            self.rep_movsq();
        }
    }

    /// Copies `n` bytes; clobbers `rsi rdi rcx`.
    pub fn copy_bytes(&mut self, dst: Mem, src: Mem, n: u64) with Alloc + trap {
        if n != 0u64 {
            self.lea(REG_RSI, src);
            self.lea(REG_RDI, dst);
            self.mov_imm(REG_RCX, n);
            self.rep_movsb();
        }
    }

    pub fn zero_words(&mut self, dst: Mem, words: u64) with Alloc + trap {
        self.mov_imm(REG_RAX, 0u64);
        if words <= 8u64 {
            let mut k: u64 = 0u64;
            while k < words
                decreases words - k
            {
                self.store(dst.at(k * 8u64), REG_RAX);
                k += 1u64;
            }
        } else {
            self.lea(REG_RDI, dst);
            self.mov_imm(REG_RCX, words);
            // `rep stosq`
            self.byte(0xf3u8);
            self.byte(0x48u8);
            self.byte(0xabu8);
        }
    }
}

/// `[rsp + 8k]`, the outgoing argument area.
pub fn x64_out_arg(k: u64) -> Mem with trap {
    Mem { base: REG_RSP, disp: i32::truncate(k * 8u64) }
}
