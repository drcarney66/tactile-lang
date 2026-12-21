//! The code shape of the x86_64 back end and the layout record of one emitted function
//! (`compiler/driver/x64_layout.tl`).
//!
//! Shape v1, the shape a machine-code checker can follow:
//!
//! - Register ABI: parameter words go in order into `rdi rsi rdx rcx r8 r9` (a scalar is one word,
//!   a slice is pointer then length, `()` is none) and the scalar result is in `rax`. `rbx`, `rbp`
//!   and `r12`-`r15` are preserved.
//! - Prologue `push rbp; mov rbp, rsp; sub rsp, frame` with `frame <= 4096` and no jump: the entry
//!   block comes next.
//! - A block finds its parameter words in the registers of `X64_PARAM_REGS`, in order, and first
//!   stores them to its slots `[rbp - 8k]`. Its instructions read and write slots only.
//! - An edge loads the words of its arguments with `mov` and jumps. A conditional branch is a `jcc`
//!   to the move stub of the false edge; the moves of the true edge follow the `jcc`.
//! - Index through a slice: `cmp index, len; jae trap`, the address by `imul` and `add`, then the
//!   load through it (`mov r32, [r8]` for a `u32`).
//! - Epilogue `mov rsp, rbp; pop rbp; ret`.
//! - Out-of-line trap stubs follow the last block, in the order of their checks.
//!
//! Every function of the program is compiled; one that does not have the shape records why. A layout
//! describes the emitted bytes and is not a certificate: nothing here is trusted.

use crate::x64_types::{XShape, XTypes};
use derive::copy::derive;
use ir::dialect::{FunId, W};
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::trap::TrapKind;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;

/// Registers of the parameter words of a block, in order: `rdi rsi rdx rcx r8 r9 r10 r11 rax`. The
/// first six are the argument registers, so the entry block of a register-ABI function finds its
/// words where the caller put them.
pub const X64_PARAM_REGS: [u32; 9] = [7u32, 6u32, 2u32, 1u32, 8u32, 9u32, 10u32, 11u32, 0u32];

/// Most words a block takes in registers. Edges into a block with more write its slots instead.
pub const X64_BLOCK_WORDS: u64 = 9u64;

/// Most argument words of the register ABI.
pub const X64_ABI_WORDS: u64 = 6u64;

/// Largest frame a single `sub rsp, imm` allocates; larger ones are allocated by a probe loop.
pub const X64_MAX_SUB_FRAME: u32 = 4096u32;

/// The type of a value that crosses a function or block boundary in shape v1.
#[derive(Copy, Clone, Eq)]
pub enum X64Shape {
    Unit,
    Bool,
    Word(W),
    SliceBool,
    SliceWord(W),
}

/// The shape of type `t`, or `Option::None` when shape v1 does not have it.
pub fn x64_shape_of(tys: &XTypes, t: u32) -> Option<X64Shape> with trap {
    match tys.shape(t) {
        XShape::Zero => Option::Some(X64Shape::Unit),
        XShape::Bool => Option::Some(X64Shape::Bool),
        XShape::Word(w) => Option::Some(X64Shape::Word(w)),
        XShape::Slice(el) => match tys.shape(el) {
            XShape::Bool => Option::Some(X64Shape::SliceBool),
            XShape::Word(w) => Option::Some(X64Shape::SliceWord(w)),
            _ => Option::None,
        },
        _ => Option::None,
    }
}

/// A parameter and the registers that hold its words.
pub struct X64Value {
    pub shape: X64Shape,
    pub regs: Vec<u32>,
}

impl Drop for X64Value {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let X64Value { shape: _, regs } = self;
        let _ = regs;
    }
}

pub struct X64BlockLayout {
    /// Core0 block id.
    pub id: u32,
    /// Offset of the block's first instruction in the function.
    pub off: u32,
    pub params: Vec<X64Value>,
}

impl Drop for X64BlockLayout {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let X64BlockLayout { id: _, off: _, params } = self;
        let _ = params;
    }
}

#[derive(Copy, Clone, Eq)]
pub struct X64TrapLayout {
    /// Offset of the `ud2` in the function.
    pub off: u32,
    pub kind: TrapKind,
    /// Core0 site of the check.
    pub site: u32,
}

/// Where one function is in the image and, if it has shape v1, what its code looks like.
pub struct X64FunLayout {
    pub name: String,
    pub fid: FunId,
    /// Offset of the code in the ELF file, its load address and its length in bytes.
    pub file_off: u64,
    pub vaddr: u64,
    pub len: u64,
    /// Empty exactly when the function has shape v1; the fields below are filled only then.
    pub not_v1: String,
    /// The `imm` of `sub rsp, imm`. In every block `rbp` is the entry `rsp - 8` and `rsp` is
    /// `rbp - frame`.
    pub frame: u32,
    pub params: Vec<X64Value>,
    pub ret: X64Shape,
    /// Core0 id of the entry block.
    pub entry: u32,
    /// In Core0 block order.
    pub blocks: Vec<X64BlockLayout>,
    pub traps: Vec<X64TrapLayout>,
}

impl Drop for X64FunLayout {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let X64FunLayout {
            name,
            fid: _,
            file_off: _,
            vaddr: _,
            len: _,
            not_v1,
            frame: _,
            params,
            ret: _,
            entry: _,
            blocks,
            traps,
        } = self;
        let _ = (name, not_v1, params, blocks, traps);
    }
}

fn x64_push_byte_hex(out: &mut String, b: u8) with Alloc + trap {
    let digits = b"0123456789abcdef";
    out.push(digits[(b >> 4u32) as usize] as char);
    out.push(digits[(b & 0xfu8) as usize] as char);
}

fn x64_push_dec(out: &mut String, v: u64) with Alloc + trap {
    let mut rev: Vec<u8> = Vec::with_capacity(20usize);
    let mut rest = v;
    rev.push(48u8 + u8::truncate(rest % 10u64));
    rest = rest / 10u64;
    while rest != 0u64
        decreases rest
    {
        rev.push(48u8 + u8::truncate(rest % 10u64));
        rest = rest / 10u64;
    }
    for i in 0usize..rev.len() {
        out.push(rev[rev.len() - 1usize - i] as char);
    }
}

fn x64_push_hex(out: &mut String, v: u64) with Alloc + trap {
    out.push_str("0x");
    let mut started = false;
    for k in 0u32..8u32 {
        let b = u8::truncate(v >> (8u32 * (7u32 - k)));
        if started || b != 0u8 || k == 7u32 {
            started = true;
            x64_push_byte_hex(out, b);
        }
    }
}

fn x64_push_field(out: &mut String, name: &str, v: u64) with Alloc + trap {
    out.push(' ');
    out.push_str(name);
    out.push('=');
    x64_push_dec(out, v);
}

fn x64_reg_name(r: u32) -> (s: &str) {
    if r == 0u32 {
        "rax"
    } else if r == 1u32 {
        "rcx"
    } else if r == 2u32 {
        "rdx"
    } else if r == 6u32 {
        "rsi"
    } else if r == 7u32 {
        "rdi"
    } else if r == 8u32 {
        "r8"
    } else if r == 9u32 {
        "r9"
    } else if r == 10u32 {
        "r10"
    } else if r == 11u32 {
        "r11"
    } else {
        "r?"
    }
}

fn x64_word_name(w: W) -> (s: &str) {
    match w {
        W::W8 => "u8",
        W::W16 => "u16",
        W::W32 => "u32",
        W::W64 => "u64",
    }
}

fn x64_push_shape(out: &mut String, s: X64Shape) with Alloc {
    match s {
        X64Shape::Unit => out.push_str("unit"),
        X64Shape::Bool => out.push_str("bool"),
        X64Shape::Word(w) => out.push_str(x64_word_name(w)),
        X64Shape::SliceBool => out.push_str("slice_bool"),
        X64Shape::SliceWord(w) => {
            out.push_str("slice_");
            out.push_str(x64_word_name(w));
        }
    }
}

fn x64_push_values(out: &mut String, values: &Vec<X64Value>) with Alloc + trap {
    for i in 0usize..values.len() {
        out.push(' ');
        x64_push_shape(out, values[i].shape);
        out.push('[');
        for k in 0usize..values[i].regs.len() {
            if k > 0usize {
                out.push(',');
            }
            out.push_str(x64_reg_name(values[i].regs[k]));
        }
        out.push(']');
    }
}

fn x64_push_trap(out: &mut String, t: X64TrapLayout) with Alloc + trap {
    out.push_str("  trap");
    x64_push_field(out, "off", t.off as u64);
    out.push(' ');
    match t.kind {
        TrapKind::Overflow => out.push_str("Overflow"),
        TrapKind::Bounds => out.push_str("Bounds"),
        TrapKind::DivZero => out.push_str("DivZero"),
        TrapKind::Narrow => out.push_str("Narrow"),
        TrapKind::Unreachable => out.push_str("Unreachable"),
        TrapKind::Requires => out.push_str("Requires"),
        TrapKind::Abort(code) => {
            out.push_str("Abort");
            x64_push_field(out, "code", code as u64);
        }
    }
    x64_push_field(out, "site", t.site as u64);
    out.push('\n');
}

/// Appends the bytes of `exe[off..off + len]`, 32 to a line.
fn x64_push_code(out: &mut String, exe: &[u8], off: u64, len: u64) with Alloc + trap {
    let lo = off as usize;
    let n = len as usize;
    for i in 0usize..n {
        if i % 32usize == 0usize {
            if i > 0usize {
                out.push('\n');
            }
            out.push_str("  code");
        }
        out.push(' ');
        x64_push_byte_hex(out, exe[lo + i]);
    }
    out.push('\n');
}

/// The listing of every function of the image `exe`. Only the `at` lines depend on where a function
/// landed; the other offsets are relative to the function.
pub fn x64_layout_text(funs: &[X64FunLayout], exe: &[u8]) -> String with Alloc + trap {
    let mut out = String::new();
    for fi in 0usize..funs.len() {
        let f = &funs[fi];
        out.push_str("fun ");
        out.push_str(f.name.as_str());
        if f.not_v1.len() != 0usize {
            out.push_str(" not-v1: ");
            out.push_str(f.not_v1.as_str());
            out.push('\n');
        } else {
            x64_push_field(&mut out, "len", f.len);
            x64_push_field(&mut out, "frame", f.frame as u64);
            x64_push_field(&mut out, "entry", f.entry as u64);
            out.push('\n');
        }
        out.push_str("  at");
        x64_push_field(&mut out, "fid", f.fid.raw());
        x64_push_field(&mut out, "file_off", f.file_off);
        out.push_str(" vaddr=");
        x64_push_hex(&mut out, f.vaddr);
        out.push('\n');
        if f.not_v1.len() != 0usize {
            continue;
        }
        out.push_str("  params");
        x64_push_values(&mut out, &f.params);
        out.push_str("\n  result ");
        x64_push_shape(&mut out, f.ret);
        out.push('\n');
        for bi in 0usize..f.blocks.len() {
            out.push_str("  block");
            x64_push_field(&mut out, "id", f.blocks[bi].id as u64);
            x64_push_field(&mut out, "off", f.blocks[bi].off as u64);
            x64_push_values(&mut out, &f.blocks[bi].params);
            out.push('\n');
        }
        for ti in 0usize..f.traps.len() {
            x64_push_trap(&mut out, f.traps[ti]);
        }
        x64_push_code(&mut out, exe, f.file_off, f.len);
    }
    out
}
