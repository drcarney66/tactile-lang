//! multi-crate native ARM64 (AArch64) Mach-O compiler (`compiler/driver/a64_lower.tl`).
//!
//! Compiles any multi-crate Tactile workspace entry point directly to a relocatable Apple Silicon
//! ARM64 `MH_OBJECT` (`.o`) with ZERO `llvm-mc`, ZERO `'a` lifetimes, ZERO hardcoded compiler/test
//! names, and O(1) indexed monomorphization via `compiler::driver::a64_mono`:
//! - Exact AAPCS64 calling convention (`x0..x7` + stack args, `x0`/`x0..x1`/`x8` indirect returns,
//!   4 KiB stack-probe prologue for large frames, `x29`/`x30` frame pointer chain, statement & block
//!   temp-slot reclamation, NEON `_memcpy` for >64B copies).
//! - Deduplicated `__const` rodata (`adrp` + `add :lo12:` with paired `ARM64_RELOC_ADDEND`).
//! - Complete lowering of `#[prim("...")]`, `#[ext_op(...)]`, `#[syscall("...")]`, `#[ffi("...")]`,
//!   `#[derive(Eq, Clone, Copy, Hash)]`, fat closures `(fn_ptr, env_ptr)`, `Fail<E>` (explicit flag),
//!   and tail-resumptive effects (`Diag::report`, `Steps`, etc.).

use crate::mono_text::mono_join_three;
use crate::a64_mono::{
    MonoProgram, MonoTy, MonoTyArena, MonoWorklist, ResolvedCall, ResolvedMethod, TY_BOOL, TY_CHAR,
    TY_I8, TY_I16, TY_I32, TY_I64, TY_ISIZE, TY_NEVER, TY_STR, TY_U8, TY_U16, TY_U32, TY_U64,
    TY_UNIT, TY_USIZE, eval_const_expr, eval_const_expr_at, eval_const_item_value, load_mono_program, load_mono_program_with_extra, Checked,
    mono_align_up, mono_decl_ident, mono_path_seg_str, mono_push_u32_dec, mono_push_u64_dec,
    mono_span_ident, named_prim, resolve_default_entry_path, resolve_type_ast, unify_type_ast_with_mono,
};
use compiler::front::lex::{IntSuffix, Span};
use compiler::front::parse::{
    ArgAst, ArmBody, AsmFnItem, AssignOp, AstArena, AttrArgAst, AttrAst, BinOp, BlockId,
    ClosureBody, EffectRefAst, ExprId, ExprKind, ExprPathOrQual, FieldInitAst, FieldPatAst, FnItem,
    GenericArgAst, GenericParamAst, HandlerArm, ImplMemberKind, ItemId, ItemKind, LitAst, MatchArm,
    PatElem, PatId, PatKind, PathSegKind, RangeEndAst, StmtKind, TypeId, TypePathAst, UnOp,
};
use compiler::obj::macho::{
    ExtraSection, build_a64_macho_object_full, write_macho64_object,
    write_macho64_object_with_extras,
};
use compiler::passes::plugin_wire::{CallSiteFrameInfo, FunFrameLayout, LiveSlotInfo};
use ir::dialect::{Bin, BitSet, ExternId, FunId, Radix, Tree, W};
use ir::fun::Callee;
use lang::bool::bool;
use lang::char::char;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::int::{i8, i16, i32, i64, isize, u8, u16, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::str::str;
use lang::world::World;
use machine::a64::dialect::A64CondX;
use machine::a64::emit::{
    A64RelocKind, EmittedFun, LayoutWitnessX, RelocRequest, append_word_le, emit_mov_imm64,
    encode_add_sub_imm, encode_adrp, encode_alu_reg, encode_alu_reg_signed, encode_b, encode_b_cond,
    encode_bit_data1, encode_bitfield, encode_bl, encode_blr, encode_cbz_cbnz, encode_cond_sel,
    encode_extend, encode_ldst_reg, encode_ldst_uoff, encode_lsl_imm, encode_lsr_imm,
    encode_madd_msub, encode_mov_reg, encode_movn, encode_ret, encode_stp_ldp,
};
use machine::a64::frame::FrameLayout;
use machine::a64::ra::CalleeSaveRecordX;
use machine::a64::trap::TrapTable;
use std::alloc::alloc::Alloc;
use std::alloc::arena::IdRange;
use std::alloc::hashmap::HashMap;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::os::time::monotonic_ns;

// ---- Public Output & Timing Helpers -----------------------------------------------------------------

/// Output summary and raw Mach-O `MH_OBJECT` bytes produced by multi-crate ARM64 compilation.
pub struct MultiA64Output {
    pub obj_bytes: Vec<u8>,
    pub fun_count: usize,
    pub total_insns: usize,
    pub rodata_bytes: usize,
    pub mono_us: u64,
    pub emit_us: u64,
    pub macho_us: u64,
}

impl Drop for MultiA64Output {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let MultiA64Output {
            obj_bytes,
            fun_count: _,
            total_insns: _,
            rodata_bytes: _,
            mono_us: _,
            emit_us: _,
            macho_us: _,
        } = self;
        let _ = obj_bytes;
    }
}

fn lower_now_ns() -> u64 with World {
    match monotonic_ns() {
        Result::Ok(ns) => ns,
        Result::Err(_) => 0u64,
    }
}

// ---- Fixed Runtime Extern IDs -----------------------------------------------------------------------

const EXT_RODATA: u64 = 0u64;
const EXT_MEMCPY: u64 = 1u64;
const EXT_MEMMOVE: u64 = 2u64;
const EXT_MEMSET: u64 = 3u64;
const EXT_MEMCMP: u64 = 4u64;
const EXT_FAIL_IS_ACTIVE: u64 = 5u64;
const EXT_ALLOC_BYTES: u64 = 6u64;
const EXT_TRY_ALLOC_BYTES: u64 = 7u64;
const EXT_DEALLOC_BYTES: u64 = 8u64;
const EXT_REALLOC_BYTES: u64 = 9u64;
const EXT_TRAP: u64 = 10u64;
const EXT_EFF_PUSH: u64 = 11u64;
const EXT_EFF_POP: u64 = 12u64;
const EXT_EFF_DISPATCH: u64 = 13u64;
const EXT_FAIL_PUSH: u64 = 14u64;
const EXT_FAIL_POP: u64 = 15u64;
const EXT_FAIL_THROW: u64 = 16u64;
const EXT_SYS_WRITE: u64 = 17u64;
const EXT_SYS_READ: u64 = 18u64;
const EXT_SYS_CLOSE: u64 = 19u64;
const EXT_SYS_OPENAT: u64 = 20u64;
const EXT_SYS_OPEN: u64 = 21u64;
const EXT_SYS_FSTAT: u64 = 22u64;
const EXT_RT_MKDIRAT: u64 = 23u64;
const EXT_RT_UNLINKAT: u64 = 24u64;
const EXT_RT_RENAMEAT: u64 = 25u64;
const EXT_RT_READDIR: u64 = 26u64;
const EXT_RT_GETCWD: u64 = 27u64;
const EXT_RT_CURRENT_EXE: u64 = 28u64;
const EXT_SYS_CLOCK_GETTIME: u64 = 29u64;
const EXT_SYS_GETRLIMIT: u64 = 30u64;
const EXT_SYS_GETRANDOM: u64 = 31u64;
const EXT_SYS_MMAP: u64 = 32u64;
const EXT_SYS_MUNMAP: u64 = 33u64;
const EXT_SYS_EXIT: u64 = 34u64;
const EXT_RT_ARGV: u64 = 35u64;
const EXT_RT_ENVP: u64 = 36u64;
const EXT_RT_EXEC: u64 = 37u64;
const EXT_FAIL_TAKE_CAUGHT: u64 = 38u64;

/// Fixed outgoing stack argument area reserved at `[sp, 0..OUT_AREA)` in every standard frame.
const OUT_AREA: u32 = 192u32;

/// Reserved size for `tl_fail_frame` (`sizeof(tl_fail_frame) == 48`).
const FAIL_FRAME_BYTES: u32 = 48u32;

/// Reserved size for `tl_eff_frame` (`sizeof(tl_eff_frame) == 32`).
const EFF_FRAME_BYTES: u32 = 32u32;

// ---- String & Path Helpers --------------------------------------------------------------------------

fn join_two(a: &str, b: &str) -> String with Alloc {
    if a.len() == 0usize {
        return String::from_str(b);
    }
    if b.len() == 0usize {
        return String::from_str(a);
    }
    let mut out = String::with_capacity(a.len() + b.len() + 2usize);
    out.push_str(a);
    out.push_str("::");
    out.push_str(b);
    out
}

fn fnv1a_64(s: &str) -> u64 {
    let bs = s.as_bytes();
    let mut h: u64 = 0xcbf2_9ce4_8422_2325u64;
    for i in 0usize..bs.len() {
        h ^= bs[i] as u64;
        h = h.wrapping_mul(0x0100_0000_01b3u64);
    }
    if h == 0u64 { 1u64 } else { h }
}

fn bytes_find(hay: &[u8], needle: &[u8]) -> Option<usize> {
    let nlen = needle.len();
    if nlen == 0usize {
        return Option::Some(0usize);
    }
    if hay.len() < nlen {
        return Option::None;
    }
    let lim = hay.len() - nlen + 1usize;
    for i in 0usize..lim {
        let mut ok = true;
        for j in 0usize..nlen {
            if hay[i + j] != needle[j] {
                ok = false;
                break;
            }
        }
        if ok {
            return Option::Some(i);
        }
    }
    Option::None
}

fn bytes_contains(hay: &[u8], needle: &[u8]) -> bool {
    bytes_find(hay, needle).is_some()
}

fn extract_asm_template_bytes(src: &str, templates: &Vec<Span>) -> Vec<u8> with Alloc {
    let mut out: Vec<u8> = Vec::new();
    for i in 0usize..templates.len() {
        if i > 0usize {
            out.push(b'\n');
        }
        let bs = decode_str_lit_bytes(src, templates[i]);
        out.extend_from_slice(bs.as_slice());
    }
    out
}

fn extract_asm_page_symbol(tpl: &[u8]) -> Option<String> with Alloc {
    let Option::Some(pos) = bytes_find(tpl, b"@PAGE") else {
        return Option::None;
    };
    let mut start = pos;
    while start > 0usize
        decreases start
    {
        let c = tpl[start - 1usize];
        let is_sym = (c >= b'A' && c <= b'Z')
            || (c >= b'a' && c <= b'z')
            || (c >= b'0' && c <= b'9')
            || c == b'_';
        if is_sym {
            start -= 1usize;
        } else {
            break;
        }
    }
    if start == pos {
        return Option::None;
    }
    let mut sym = String::with_capacity(pos - start);
    for i in start..pos {
        sym.push(tpl[i] as char);
    }
    Option::Some(sym)
}

fn is_law_ref_struct(mod_st: &LowerModule, prog: &MonoProgram, ty_id: u32) -> bool with Alloc {
    match mod_st.wl.tys.get(ty_id) {
        MonoTy::Struct { mod_path, name, .. } => {
            if let Option::Some(pair) = prog.lang_items.get(&String::from_str("law_ref")) {
                if pair.0.as_str() == mod_path.as_str() && pair.1.as_str() == name.as_str() {
                    return true;
                }
            }
            name.as_str() == "LawRef"
        }
        _ => false,
    }
}

fn hex_val(c: u8) -> Option<u32> {
    if c >= b'0' && c <= b'9' {
        Option::Some((c - b'0') as u32)
    } else if c >= b'a' && c <= b'f' {
        Option::Some((c - b'a' + 10u8) as u32)
    } else if c >= b'A' && c <= b'F' {
        Option::Some((c - b'A' + 10u8) as u32)
    } else {
        Option::None
    }
}

fn push_utf8_char(out: &mut Vec<u8>, cp: u32) with Alloc {
    if cp <= 0x7fu32 {
        out.push(u8::truncate(cp));
    } else if cp <= 0x7ffu32 {
        out.push(u8::truncate(0xc0u32 | (cp >> 6u32)));
        out.push(u8::truncate(0x80u32 | (cp & 0x3fu32)));
    } else if cp <= 0xffffu32 {
        out.push(u8::truncate(0xe0u32 | (cp >> 12u32)));
        out.push(u8::truncate(0x80u32 | ((cp >> 6u32) & 0x3fu32)));
        out.push(u8::truncate(0x80u32 | (cp & 0x3fu32)));
    } else if cp <= 0x10_ffffu32 {
        out.push(u8::truncate(0xf0u32 | (cp >> 18u32)));
        out.push(u8::truncate(0x80u32 | ((cp >> 12u32) & 0x3fu32)));
        out.push(u8::truncate(0x80u32 | ((cp >> 6u32) & 0x3fu32)));
        out.push(u8::truncate(0x80u32 | (cp & 0x3fu32)));
    }
}

/// Unescapes an ordinary `"..."` or `b"..."` string literal byte slice between quotes.
fn unescape_quoted_bytes(bs: &[u8], lo: usize, hi: usize, is_byte_str: bool) -> Vec<u8> with Alloc {
    let mut out: Vec<u8> = Vec::with_capacity(if hi > lo { hi - lo } else { 0usize });
    let mut i = lo;
    while i < hi
        decreases hi - i
    {
        if bs[i] == b'\\' && i + 1usize < hi {
            let nx = bs[i + 1usize];
            if nx == b'n' {
                out.push(b'\n');
                i += 2usize;
            } else if nx == b'r' {
                out.push(b'\r');
                i += 2usize;
            } else if nx == b't' {
                out.push(b'\t');
                i += 2usize;
            } else if nx == b'0' {
                out.push(0u8);
                i += 2usize;
            } else if nx == b'\\' {
                out.push(b'\\');
                i += 2usize;
            } else if nx == b'"' {
                out.push(b'"');
                i += 2usize;
            } else if nx == b'\'' {
                out.push(b'\'');
                i += 2usize;
            } else if nx == b'x' && i + 3usize < hi {
                let d0 = match hex_val(bs[i + 2usize]) { Option::Some(v) => v, Option::None => 0u32 };
                let d1 = match hex_val(bs[i + 3usize]) { Option::Some(v) => v, Option::None => 0u32 };
                out.push(u8::truncate((d0 << 4u32) | d1));
                i += 4usize;
            } else if !is_byte_str && nx == b'u' && i + 2usize < hi && bs[i + 2usize] == b'{' {
                let mut j = i + 3usize;
                let mut cp: u32 = 0u32;
                while j < hi && bs[j] != b'}'
                    decreases hi - j
                {
                    if let Option::Some(d) = hex_val(bs[j]) {
                        cp = (cp << 4u32) | d;
                    }
                    j += 1usize;
                }
                push_utf8_char(&mut out, cp);
                i = if j < hi { j + 1usize } else { hi };
            } else if nx == b'\n' || nx == b'\r' {
                i += 2usize;
                if nx == b'\r' && i < hi && bs[i] == b'\n' {
                    i += 1usize;
                }
                while i < hi && (bs[i] == b' ' || bs[i] == b'\t' || bs[i] == b'\n' || bs[i] == b'\r')
                    decreases hi - i
                {
                    i += 1usize;
                }
            } else {
                out.push(nx);
                i += 2usize;
            }
        } else {
            out.push(bs[i]);
            i += 1usize;
        }
    }
    out
}

fn decode_str_lit_bytes(src: &str, sp: Span) -> Vec<u8> with Alloc {
    let bs = src.as_bytes();
    let lo = sp.lo as usize;
    let hi = sp.hi as usize;
    if lo + 2usize > hi || hi > bs.len() {
        return Vec::new();
    }
    if bs[lo] == b'r' {
        let mut p = lo + 1usize;
        while p < hi && bs[p] == b'#'
            decreases hi - p
        {
            p += 1usize;
        }
        let hashes = p - (lo + 1usize);
        if p < hi && bs[p] == b'"' && hi >= p + 2usize + hashes {
            let mut out: Vec<u8> = Vec::with_capacity(hi - 1usize - hashes - (p + 1usize));
            out.extend_from_slice(bs.sub_slice(p + 1usize, hi - 1usize - hashes));
            return out;
        }
        return Vec::new();
    }
    if bs[lo] == b'"' && bs[hi - 1usize] == b'"' {
        unescape_quoted_bytes(bs, lo + 1usize, hi - 1usize, false)
    } else {
        let mut out: Vec<u8> = Vec::new();
        out.extend_from_slice(bs.sub_slice(lo, hi));
        out
    }
}

fn decode_byte_str_lit_bytes(src: &str, sp: Span) -> Vec<u8> with Alloc {
    let bs = src.as_bytes();
    let lo = sp.lo as usize;
    let hi = sp.hi as usize;
    if lo + 3usize > hi || hi > bs.len() {
        return Vec::new();
    }
    if bs[lo] == b'b' && bs[lo + 1usize] == b'r' {
        let mut p = lo + 2usize;
        while p < hi && bs[p] == b'#'
            decreases hi - p
        {
            p += 1usize;
        }
        let hashes = p - (lo + 2usize);
        if p < hi && bs[p] == b'"' && hi >= p + 2usize + hashes {
            let mut out: Vec<u8> = Vec::with_capacity(hi - 1usize - hashes - (p + 1usize));
            out.extend_from_slice(bs.sub_slice(p + 1usize, hi - 1usize - hashes));
            return out;
        }
        return Vec::new();
    }
    if bs[lo] == b'b' && bs[lo + 1usize] == b'"' && bs[hi - 1usize] == b'"' {
        unescape_quoted_bytes(bs, lo + 2usize, hi - 1usize, true)
    } else {
        Vec::new()
    }
}

// ---- Extra Attribute Extraction (`#[ext_op(...)]`, `#[syscall("...")]`) -----------------------------

struct ExtraFnAttrs {
    pub ext_op: String,
    pub syscall: String,
}

impl Drop for ExtraFnAttrs {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let ExtraFnAttrs { ext_op, syscall } = self;
        let _ = (ext_op, syscall);
    }
}

fn parse_extra_fn_attrs(src: &str, arena: &AstArena, attrs: IdRange<AttrAst>) -> ExtraFnAttrs with Alloc {
    let mut ext_op = String::new();
    let mut syscall = String::new();
    for i in 0u32..attrs.len() {
        let aid = attrs.at(i);
        let Option::Some(attr) = arena.attrs.get(aid) else {
            continue;
        };
        if attr.path.segs.len() == 0usize {
            continue;
        }
        let nm = mono_path_seg_str(src, attr.path.segs[attr.path.segs.len() - 1usize]);
        if nm.as_str() == "ext_op" {
            if let Option::Some(args) = &attr.args {
                if args.len() > 0usize {
                    if let AttrArgAst::Pos(eid) = &args[0usize] {
                        if let Option::Some(ex) = arena.exprs.get(*eid) {
                            match &ex.kind {
                                ExprKind::Path(tp) => {
                                    if tp.segs.len() > 0usize {
                                        ext_op = mono_path_seg_str(
                                            src,
                                            tp.segs[tp.segs.len() - 1usize].kind,
                                        );
                                    }
                                }
                                ExprKind::Lit(LitAst::Str(sp)) => {
                                    let bs = decode_str_lit_bytes(src, *sp);
                                    if let Result::Ok(s) = String::from_utf8(bs) {
                                        ext_op = s;
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                }
            }
        } else if nm.as_str() == "syscall" {
            if let Option::Some(args) = &attr.args {
                if args.len() > 0usize {
                    if let AttrArgAst::Pos(eid) = &args[0usize] {
                        if let Option::Some(ex) = arena.exprs.get(*eid) {
                            if let ExprKind::Lit(LitAst::Str(sp)) = &ex.kind {
                                let bs = decode_str_lit_bytes(src, *sp);
                                if let Result::Ok(s) = String::from_utf8(bs) {
                                    syscall = s;
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    ExtraFnAttrs { ext_op, syscall }
}

// ---- AAPCS64 Calling Convention Planner -------------------------------------------------------------

/// How one parameter is passed/received under AAPCS64.
/// - `mode == 0`: ZST (skipped)
/// - `mode == 1`: 1..8B in single GP reg `reg` (`x0..x7`)
/// - `mode == 2`: 9..16B in two GP regs `reg`, `reg + 1`
/// - `mode == 3`: >16B indirect pointer in GP reg `reg`
/// - `mode == 4`: 1..8B in stack slot at `stack_off` (8 bytes)
/// - `mode == 5`: 9..16B in stack slot at `stack_off` (16 bytes)
/// - `mode == 6`: >16B indirect pointer in stack slot at `stack_off` (8 bytes)
#[derive(Copy, Clone, Eq)]
struct AbiParamLoc {
    pub ty: u32,
    pub size: u32,
    pub align: u32,
    pub mode: u8,
    pub reg: u32,
    pub stack_off: u32,
}

struct AbiPlan {
    pub params: Vec<AbiParamLoc>,
    pub ret_ty: u32,
    pub ret_size: u32,
    pub ret_align: u32,
    /// `0` = ZST, `1` = 1..8B in `x0`, `2` = 9..16B in `x0,x1`, `3` = >16B via `x8`.
    pub ret_mode: u8,
    pub stack_bytes: u32,
}

impl Drop for AbiPlan {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let AbiPlan {
            params,
            ret_ty: _,
            ret_size: _,
            ret_align: _,
            ret_mode: _,
            stack_bytes: _,
        } = self;
        let _ = params;
    }
}

fn compute_abi_plan(
    prog: &MonoProgram,
    tys: &mut MonoTyArena,
    param_tys: &[u32],
    ret_ty: u32,
) -> AbiPlan with Alloc + div {
    let mut params: Vec<AbiParamLoc> = Vec::with_capacity(param_tys.len());
    let mut next_reg: u32 = 0u32;
    let mut stack_off: u32 = 0u32;

    for i in 0usize..param_tys.len() {
        let pt = param_tys[i];
        let sz = tys.size_of(prog, pt);
        let al = tys.align_of(prog, pt);
        if sz == 0u32 {
            params.push(AbiParamLoc { ty: pt, size: 0u32, align: al, mode: 0u8, reg: 0u32, stack_off: 0u32 });
        } else if sz <= 8u32 {
            if next_reg < 8u32 {
                let r = next_reg;
                next_reg += 1u32;
                params.push(AbiParamLoc { ty: pt, size: sz, align: al, mode: 1u8, reg: r, stack_off: 0u32 });
            } else {
                stack_off = mono_align_up(stack_off, 8u32);
                let so = stack_off;
                stack_off += 8u32;
                params.push(AbiParamLoc { ty: pt, size: sz, align: al, mode: 4u8, reg: 0u32, stack_off: so });
            }
        } else if sz <= 16u32 {
            if next_reg + 2u32 <= 8u32 {
                let r = next_reg;
                next_reg += 2u32;
                params.push(AbiParamLoc { ty: pt, size: sz, align: al, mode: 2u8, reg: r, stack_off: 0u32 });
            } else {
                next_reg = 8u32;
                stack_off = mono_align_up(stack_off, 8u32);
                let so = stack_off;
                stack_off += 16u32;
                params.push(AbiParamLoc { ty: pt, size: sz, align: al, mode: 5u8, reg: 0u32, stack_off: so });
            }
        } else {
            if next_reg < 8u32 {
                let r = next_reg;
                next_reg += 1u32;
                params.push(AbiParamLoc { ty: pt, size: sz, align: al, mode: 3u8, reg: r, stack_off: 0u32 });
            } else {
                stack_off = mono_align_up(stack_off, 8u32);
                let so = stack_off;
                stack_off += 8u32;
                params.push(AbiParamLoc { ty: pt, size: sz, align: al, mode: 6u8, reg: 0u32, stack_off: so });
            }
        }
    }

    let ret_size = tys.size_of(prog, ret_ty);
    let ret_align = tys.align_of(prog, ret_ty);
    let ret_mode: u8 = if ret_size == 0u32 {
        0u8
    } else if ret_size <= 8u32 {
        1u8
    } else if ret_size <= 16u32 {
        2u8
    } else {
        3u8
    };

    AbiPlan {
        params,
        ret_ty,
        ret_size,
        ret_align,
        ret_mode,
        stack_bytes: stack_off,
    }
}

// ---- Low-Level AArch64 Machine Code Buffer (`CodeBuf`) ----------------------------------------------

struct RawLiveSlot {
    pub slot: u32,
    pub size: u32,
    pub type_path: String,
}

impl Drop for RawLiveSlot {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let RawLiveSlot { slot: _, size: _, type_path } = self;
        let _ = type_path;
    }
}

struct RawCallSite {
    pub bl_word_idx: usize,
    pub slots: Vec<RawLiveSlot>,
}

impl Drop for RawCallSite {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let RawCallSite { bl_word_idx: _, slots } = self;
        let _ = slots;
    }
}

#[derive(Copy, Clone)]
struct PeepSlot {
    pub valid: bool,
    pub hi_valid: bool,
    pub w: u8,
    pub ek: u8,
    pub has_reg: bool,
    pub has_const: bool,
    pub reg: u8,
    pub eb: u8,
    pub hi_reg: u8,
    pub bo: u32,
    pub const_v: u32,
    pub ev: u32,
}

impl PeepSlot {
    fn empty() -> PeepSlot {
        PeepSlot {
            valid: false,
            hi_valid: false,
            w: 0u8,
            ek: 0u8,
            has_reg: false,
            has_const: false,
            reg: 0u8,
            eb: 0u8,
            hi_reg: 31u8,
            bo: 0u32,
            const_v: 0u32,
            ev: 0u32,
        }
    }
}

#[derive(Copy, Clone)]
struct PeepDse {
    pub state: u8,
    pub w: u8,
    pub bo: u32,
}

#[derive(Copy, Clone)]
struct PeepSlive {
    pub lo: u64,
    pub hi: u64,
}

/// Recomputes exact `cur_escaped` from surviving `!deleted[i]` stack-address-taking instructions.
fn peephole_recompute_escaped(
    words: &[u32],
    deleted: &[bool],
    sp_escaped: &[bool],
    sp_slot_root: &[u32],
    sp_slot_hi: &[u32],
    has_big_sp_add: bool,
    cur_escaped: &mut Vec<bool>,
) {
    let max_esc_words = sp_escaped.len();
    let n = words.len();
    if max_esc_words == 0usize {
        return;
    }
    if has_big_sp_add {
        for ei in 0usize..max_esc_words {
            let e = sp_escaped[ei];
            if cur_escaped[ei] != e {
                cur_escaped.update(ei, |v| { *v = e; });
            }
        }
        return;
    }
    for ei in 0usize..max_esc_words {
        if cur_escaped[ei] {
            cur_escaped.update(ei, |v| { *v = false; });
        }
    }
    let mut fallback_esc = false;
    for i in 0usize..n {
        if deleted[i] {
            continue;
        }
        let w = words[i];
        if (w & 0xbf20_03e0u32) == 0x0b20_03e0u32 || (w & 0xffc0_03e0u32) == 0x9140_03e0u32 {
            fallback_esc = true;
            break;
        }
        if (w & 0xffc0_03e0u32) == 0x9100_03e0u32 {
            let rd = w & 31u32;
            if rd != 31u32 && rd != 29u32 {
                let bo = (w >> 10u32) & 0xfffu32;
                let idx = (bo / 8u32) as usize;
                if idx < max_esc_words {
                    let lo = sp_slot_root[idx];
                    let hi = sp_slot_hi[idx];
                    let r_idx = (lo / 8u32) as usize;
                    let e_idx = ((hi.wrapping_add(7u32)) / 8u32) as usize;
                    let lim = if e_idx < max_esc_words { e_idx } else { max_esc_words };
                    for wi in r_idx..lim {
                        if !cur_escaped[wi] {
                            cur_escaped.update(wi, |v| { *v = true; });
                        }
                    }
                }
            }
        }
    }
    if fallback_esc {
        for ei in 0usize..max_esc_words {
            let e = sp_escaped[ei];
            if cur_escaped[ei] != e {
                cur_escaped.update(ei, |v| { *v = e; });
            }
        }
    }
}

struct PeepRegState {
    pub kind: [u8; 32],
    pub val: [u32; 32],
    pub base: [u8; 32],
    pub c32_p1: [u8; 32],
    pub sh_k: [u8; 32],
    pub sh_src: [u8; 32],
    pub sh_amt: [u8; 32],
}

/// Pass 2a Step B: Copy-prop (`RegPlus(base, 0)` + 32-bit `c32_p1`) + `ror`/`extr` + small-const folding.
fn peephole_2a_step_b(w_in: u32, rs: &PeepRegState) -> u32 {
    let mut w = w_in;
    let hi10 = w >> 22u32;
    let hi8 = w >> 24u32;
    if (hi10 & 0x0ffu32) == 0x044u32 {
        // `add`/`sub` imm (`0x1100_0000`, `0x5100_0000`, `0x9100_0000`, `0xd100_0000`)
        let is32 = (w >> 31u32) == 0u32;
        let rd = w & 31u32;
        let mut rn = (w >> 5u32) & 31u32;
        if rn < 31u32 {
            if rs.kind[rn as usize] == 3u8 && rs.val[rn as usize] == 0u32 {
                rn = rs.base[rn as usize] as u32;
                w = (w & 0xffff_fc1fu32) | (rn << 5u32);
            } else if is32 && rs.c32_p1[rn as usize] != 0u8 {
                rn = (rs.c32_p1[rn as usize] - 1u8) as u32;
                w = (w & 0xffff_fc1fu32) | (rn << 5u32);
            }
        }
        if rd < 31u32 && rn < 31u32 && rs.kind[rn as usize] == 1u8 {
            let a = rs.val[rn as usize];
            let imm12 = (w >> 10u32) & 0xfffu32;
            let is_sub = ((w >> 30u32) & 1u32) != 0u32;
            if !is_sub && a + imm12 <= 65535u32 {
                w = 0xd280_0000u32 | ((a + imm12) << 5u32) | rd;
            } else if is_sub && a >= imm12 && (a - imm12) <= 65535u32 {
                w = 0xd280_0000u32 | ((a - imm12) << 5u32) | rd;
            }
        }
        return w;
    }
    if (w & 0xffe0_fc1fu32) == 0xeb00_001fu32 || (w & 0xffe0_fc1fu32) == 0x6b00_001fu32 {
        let is32 = (w >> 31u32) == 0u32;
        let mut rn = (w >> 5u32) & 31u32;
        let mut rm = (w >> 16u32) & 31u32;
        let mut changed_c = false;
        if rn < 31u32 {
            if rs.kind[rn as usize] == 3u8 && rs.val[rn as usize] == 0u32 {
                rn = rs.base[rn as usize] as u32;
                changed_c = true;
            } else if is32 && rs.c32_p1[rn as usize] != 0u8 {
                rn = (rs.c32_p1[rn as usize] - 1u8) as u32;
                changed_c = true;
            }
        }
        if rm < 31u32 {
            if rs.kind[rm as usize] == 3u8 && rs.val[rm as usize] == 0u32 {
                rm = rs.base[rm as usize] as u32;
                changed_c = true;
            } else if is32 && rs.c32_p1[rm as usize] != 0u8 {
                rm = (rs.c32_p1[rm as usize] - 1u8) as u32;
                changed_c = true;
            }
        }
        if changed_c {
            w = (w & 0xffe0_fc1fu32) | (rm << 16u32) | (rn << 5u32);
        }
        if rn != 31u32 && rm < 31u32 && rs.kind[rm as usize] == 1u8 && rs.val[rm as usize] < 4096u32 {
            let c = rs.val[rm as usize];
            let is64 = (w >> 31u32) != 0u32;
            w = (if is64 { 0xf100_001fu32 } else { 0x7100_001fu32 }) | (c << 10u32) | (rn << 5u32);
        }
        return w;
    }
    if (w & 0xff80_001fu32) == 0xf100_001fu32 || (w & 0xff80_001fu32) == 0x7100_001fu32 {
        let is32 = (w >> 31u32) == 0u32;
        let rn = (w >> 5u32) & 31u32;
        if rn < 31u32 {
            if rs.kind[rn as usize] == 3u8 && rs.val[rn as usize] == 0u32 {
                let nb = rs.base[rn as usize] as u32;
                w = (w & 0xffff_fc1fu32) | (nb << 5u32);
            } else if is32 && rs.c32_p1[rn as usize] != 0u8 {
                let nb = (rs.c32_p1[rn as usize] - 1u8) as u32;
                w = (w & 0xffff_fc1fu32) | (nb << 5u32);
            }
        }
        return w;
    }
    if (hi8 & 0x7eu32) == 0x34u32 {
        // `cbz`/`cbnz rt`
        let is32 = (w >> 31u32) == 0u32;
        let rt = w & 31u32;
        if rt < 31u32 {
            if rs.kind[rt as usize] == 3u8 && rs.val[rt as usize] == 0u32 {
                let nb = rs.base[rt as usize] as u32;
                w = (w & 0xffff_ffe0u32) | nb;
            } else if is32 && rs.c32_p1[rt as usize] != 0u8 {
                let nb = (rs.c32_p1[rt as usize] - 1u8) as u32;
                w = (w & 0xffff_ffe0u32) | nb;
            }
        }
        return w;
    }
    if ((w >> 21u32) & 0xf1u32) == 0x50u32 && ((w >> 10u32) & 0x3fu32) == 0u32
        && (hi8 == 0x8bu32 || hi8 == 0xcbu32 || hi8 == 0x0bu32 || hi8 == 0x4bu32
            || hi8 == 0x8au32 || hi8 == 0xaau32 || hi8 == 0xcau32
            || hi8 == 0x0au32 || hi8 == 0x2au32 || hi8 == 0x4au32)
        && ((w >> 21u32) & 7u32) == 0u32
    {
        let is32 = (w >> 31u32) == 0u32;
        let rd = w & 31u32;
        let mut rn = (w >> 5u32) & 31u32;
        let mut rm = (w >> 16u32) & 31u32;
        let mut changed_a = false;
        if rn < 31u32 {
            if rs.kind[rn as usize] == 3u8 && rs.val[rn as usize] == 0u32 {
                rn = rs.base[rn as usize] as u32;
                changed_a = true;
            } else if is32 && rs.c32_p1[rn as usize] != 0u8 {
                rn = (rs.c32_p1[rn as usize] - 1u8) as u32;
                changed_a = true;
            }
        }
        if rm < 31u32 {
            if rs.kind[rm as usize] == 3u8 && rs.val[rm as usize] == 0u32 {
                rm = rs.base[rm as usize] as u32;
                changed_a = true;
            } else if is32 && rs.c32_p1[rm as usize] != 0u8 {
                rm = (rs.c32_p1[rm as usize] - 1u8) as u32;
                changed_a = true;
            }
        }
        if changed_a {
            w = (w & 0xffe0_fc1fu32) | (rm << 16u32) | (rn << 5u32) | rd;
        }
        if hi8 == 0x2au32 && rd < 31u32 && rn < 31u32 && rm < 31u32 {
            let kn = rs.sh_k[rn as usize];
            let km = rs.sh_k[rm as usize];
            if kn == 1u8 && km == 2u8
                && rs.sh_src[rn as usize] == rs.sh_src[rm as usize]
                && (rs.sh_amt[rn as usize] as u32) + (rs.sh_amt[rm as usize] as u32) == 32u32
            {
                let sx = rs.sh_src[rn as usize] as u32;
                let sk = rs.sh_amt[rn as usize] as u32;
                w = 0x1380_0000u32 | (sx << 16u32) | (sk << 10u32) | (sx << 5u32) | rd;
            } else if kn == 2u8 && km == 1u8
                && rs.sh_src[rn as usize] == rs.sh_src[rm as usize]
                && (rs.sh_amt[rn as usize] as u32) + (rs.sh_amt[rm as usize] as u32) == 32u32
            {
                let sx = rs.sh_src[rn as usize] as u32;
                let sk = rs.sh_amt[rm as usize] as u32;
                w = 0x1380_0000u32 | (sx << 16u32) | (sk << 10u32) | (sx << 5u32) | rd;
            }
        } else if hi8 == 0xaau32 && rd < 31u32 && rn < 31u32 && rm < 31u32 {
            let kn = rs.sh_k[rn as usize];
            let km = rs.sh_k[rm as usize];
            if kn == 3u8 && km == 4u8
                && rs.sh_src[rn as usize] == rs.sh_src[rm as usize]
                && (rs.sh_amt[rn as usize] as u32) + (rs.sh_amt[rm as usize] as u32) == 64u32
            {
                let sx = rs.sh_src[rn as usize] as u32;
                let sk = rs.sh_amt[rn as usize] as u32;
                w = 0x93c0_0000u32 | (sx << 16u32) | (sk << 10u32) | (sx << 5u32) | rd;
            } else if kn == 4u8 && km == 3u8
                && rs.sh_src[rn as usize] == rs.sh_src[rm as usize]
                && (rs.sh_amt[rn as usize] as u32) + (rs.sh_amt[rm as usize] as u32) == 64u32
            {
                let sx = rs.sh_src[rn as usize] as u32;
                let sk = rs.sh_amt[rm as usize] as u32;
                w = 0x93c0_0000u32 | (sx << 16u32) | (sk << 10u32) | (sx << 5u32) | rd;
            }
        }
        if (hi8 == 0xaau32 || hi8 == 0xcau32) && rd < 31u32 {
            if rn < 31u32 && rs.kind[rn as usize] == 1u8 && rs.val[rn as usize] == 0u32 {
                w = 0xaa00_03e0u32 | (rm << 16u32) | rd;
            } else if rm < 31u32 && rs.kind[rm as usize] == 1u8 && rs.val[rm as usize] == 0u32 {
                w = 0xaa00_03e0u32 | (rn << 16u32) | rd;
            }
        } else if (hi8 == 0x2au32 || hi8 == 0x4au32) && rd < 31u32 {
            if rn < 31u32 && rs.kind[rn as usize] == 1u8 && rs.val[rn as usize] == 0u32 {
                w = 0x2a00_03e0u32 | (rm << 16u32) | rd;
            } else if rm < 31u32 && rs.kind[rm as usize] == 1u8 && rs.val[rm as usize] == 0u32 {
                w = 0x2a00_03e0u32 | (rn << 16u32) | rd;
            }
        }
        if (hi8 == 0x8bu32 || hi8 == 0xcbu32 || hi8 == 0x0bu32 || hi8 == 0x4bu32)
            && rd != 31u32 && rn != 31u32 && rm < 31u32 && rs.kind[rm as usize] == 1u8 && rs.val[rm as usize] < 4096u32
        {
            let c = rs.val[rm as usize];
            let imm_op = if hi8 == 0x8bu32 {
                0x9100_0000u32
            } else if hi8 == 0xcbu32 {
                0xd100_0000u32
            } else if hi8 == 0x0bu32 {
                0x1100_0000u32
            } else {
                0x5100_0000u32
            };
            w = imm_op | (c << 10u32) | (rn << 5u32) | rd;
        }
        return w;
    }
    if ((w >> 23u32) & 0x7fu32) == 0x26u32 {
        // `ubfm`/`sbfm` (`(w & 0x3f80_0000) == 0x1300_0000`)
        let is32 = (w >> 31u32) == 0u32;
        let rd = w & 31u32;
        let mut rn = (w >> 5u32) & 31u32;
        if rn < 31u32 {
            if rs.kind[rn as usize] == 3u8 && rs.val[rn as usize] == 0u32 {
                rn = rs.base[rn as usize] as u32;
                w = (w & 0xffff_fc1fu32) | (rn << 5u32);
            } else if is32 && rs.c32_p1[rn as usize] != 0u8 {
                rn = (rs.c32_p1[rn as usize] - 1u8) as u32;
                w = (w & 0xffff_fc1fu32) | (rn << 5u32);
            }
        }
        if rd < 31u32 && rn < 31u32 && rs.kind[rn as usize] == 1u8
            && (hi10 == 0x14cu32 || hi10 == 0x34du32)
        {
            let bits = if is32 { 32u32 } else { 64u32 };
            let immr = (w >> 16u32) & 63u32;
            let imms = (w >> 10u32) & 63u32;
            if imms + 1u32 == immr && immr > 0u32 && immr < bits {
                let sh = bits - immr;
                if sh < 16u32 {
                    let val = (rs.val[rn as usize] as u64) << (sh as u64);
                    if val <= 65535u64 {
                        w = 0xd280_0000u32 | (u32::truncate(val) << 5u32) | rd;
                    }
                }
            } else if imms + 1u32 == bits && immr > 0u32 && immr < bits {
                let val = rs.val[rn as usize] >> immr;
                w = 0xd280_0000u32 | (val << 5u32) | rd;
            }
        }
        return w;
    }
    if (w & 0x7fe0_cc00u32) == 0x1ac0_0800u32 || (w & 0x7fe0_f000u32) == 0x1ac0_2000u32 {
        let is32 = (w >> 31u32) == 0u32;
        let rd = w & 31u32;
        let mut rn = (w >> 5u32) & 31u32;
        let mut rm = (w >> 16u32) & 31u32;
        let mut changed_s = false;
        if rn < 31u32 {
            if rs.kind[rn as usize] == 3u8 && rs.val[rn as usize] == 0u32 {
                rn = rs.base[rn as usize] as u32;
                changed_s = true;
            } else if is32 && rs.c32_p1[rn as usize] != 0u8 {
                rn = (rs.c32_p1[rn as usize] - 1u8) as u32;
                changed_s = true;
            }
        }
        if rm < 31u32 {
            if rs.kind[rm as usize] == 3u8 && rs.val[rm as usize] == 0u32 {
                rm = rs.base[rm as usize] as u32;
                changed_s = true;
            } else if is32 && rs.c32_p1[rm as usize] != 0u8 {
                rm = (rs.c32_p1[rm as usize] - 1u8) as u32;
                changed_s = true;
            }
        }
        if changed_s {
            w = (w & 0xffe0_fc1fu32) | (rm << 16u32) | (rn << 5u32);
        }
        if (w & 0x7fe0_f000u32) == 0x1ac0_2000u32 && rd < 31u32 && rn < 31u32 && rm < 31u32 && rs.kind[rm as usize] == 1u8 {
            let is64 = (w >> 31u32) != 0u32;
            let bits = if is64 { 64u32 } else { 32u32 };
            let sh = rs.val[rm as usize] & (bits - 1u32);
            let subop = (w >> 10u32) & 3u32;
            if sh > 0u32 && (subop == 0u32 || subop == 1u32) {
                let sw = if is64 { W::W64 } else { W::W32 };
                let enc = if subop == 0u32 {
                    encode_lsl_imm(sw, rd, rn, sh)
                } else {
                    encode_lsr_imm(sw, rd, rn, sh)
                };
                if let Result::Ok(nw) = enc {
                    w = nw;
                }
            }
        }
        if (w & 0x7fe0_fc00u32) == 0x1ac0_0800u32 && rd < 31u32 && rn < 31u32 && rm < 31u32 && rs.kind[rm as usize] == 1u8 {
            let c = rs.val[rm as usize];
            let is64 = (w >> 31u32) != 0u32;
            if c == 1u32 {
                w = (if is64 { 0xaa00_03e0u32 } else { 0x2a00_03e0u32 }) | (rn << 16u32) | rd;
            } else if c > 1u32 && (c & (c - 1u32)) == 0u32 {
                let mut sh: u32 = 0u32;
                let mut t = c;
                for _ in 0u32..16u32 {
                    if t <= 1u32 { break; }
                    t = t >> 1u32;
                    sh += 1u32;
                }
                let sw = if is64 { W::W64 } else { W::W32 };
                if let Result::Ok(nw) = encode_lsr_imm(sw, rd, rn, sh) {
                    w = nw;
                }
            }
        }
        return w;
    }
    if (w & 0x7fe0_0000u32) == 0x1b00_0000u32 {
        let is32 = (w >> 31u32) == 0u32;
        let rd = w & 31u32;
        let mut rn = (w >> 5u32) & 31u32;
        let mut ra = (w >> 10u32) & 31u32;
        let mut rm = (w >> 16u32) & 31u32;
        let mut changed_m = false;
        if rn < 31u32 {
            if rs.kind[rn as usize] == 3u8 && rs.val[rn as usize] == 0u32 {
                rn = rs.base[rn as usize] as u32;
                changed_m = true;
            } else if is32 && rs.c32_p1[rn as usize] != 0u8 {
                rn = (rs.c32_p1[rn as usize] - 1u8) as u32;
                changed_m = true;
            }
        }
        if rm < 31u32 {
            if rs.kind[rm as usize] == 3u8 && rs.val[rm as usize] == 0u32 {
                rm = rs.base[rm as usize] as u32;
                changed_m = true;
            } else if is32 && rs.c32_p1[rm as usize] != 0u8 {
                rm = (rs.c32_p1[rm as usize] - 1u8) as u32;
                changed_m = true;
            }
        }
        if ra < 31u32 {
            if rs.kind[ra as usize] == 3u8 && rs.val[ra as usize] == 0u32 {
                ra = rs.base[ra as usize] as u32;
                changed_m = true;
            } else if is32 && rs.c32_p1[ra as usize] != 0u8 {
                ra = (rs.c32_p1[ra as usize] - 1u8) as u32;
                changed_m = true;
            }
        }
        if changed_m {
            w = (w & 0xffe0_801fu32) | (rm << 16u32) | (ra << 10u32) | (rn << 5u32);
        }
        if (w & 0xffe0_8000u32) == 0x9b00_0000u32 && rm < 31u32 && rs.kind[rm as usize] == 1u8 && rs.val[rm as usize] == 1u32 && ra != 31u32 {
            w = 0x8b00_0000u32 | (rn << 16u32) | (ra << 5u32) | rd;
        }
    }
    w
}

/// Pass 2a: Forward intra-basic-block value, copy, addressing, and stack-slot forwarding.
/// Uses stack-allocated `PeepRegState` and `u32` bitmasks (`dirty_regs_mask`,
/// `dep_src_mask`, `slot_reg_mask`) to keep BB resets and register invalidation O(live).
fn peephole_pass_2a(
    words: &mut Vec<u32>,
    deleted: &mut Vec<bool>,
    is_target: &[bool],
    has_reloc: &[bool],
    slots: &mut Vec<PeepSlot>,
    dirty_slots: &mut Vec<usize>,
) -> bool with Alloc {
    let n = words.len();
    let slot_cap = slots.len();
    let mut changed = false;

    let mut rs = PeepRegState {
        kind: [0u8; 32],
        val: [0u32; 32],
        base: [0u8; 32],
        c32_p1: [0u8; 32],
        sh_k: [0u8; 32],
        sh_src: [0u8; 32],
        sh_amt: [0u8; 32],
    };
    let mut reg_z32_mask: u32 = 0u32;
    let mut reg_z8_mask: u32 = 0u32;

    let mut dirty_regs_mask: u32 = 0u32;
    let mut dirty_regs_list: [u8; 32] = [0u8; 32];
    let mut dirty_regs_len: usize = 0usize;
    let mut dep_reg_mask: u32 = 0u32;
    let mut dep_list: [u8; 32] = [0u8; 32];
    let mut dep_list_len: usize = 0usize;
    let mut dep_src_mask: u32 = 0u32;
    let mut slot_reg_mask: u32 = 0u32;

    for di in 0usize..dirty_slots.len() {
        let s = dirty_slots[di];
        slots.update(s, |e| { e.valid = false; e.hi_valid = false; });
    }
    dirty_slots.clear();

    for i in 0usize..n {
        if is_target[i] || has_reloc[i] {
            if dirty_regs_len > 0usize {
                for dri in 0usize..dirty_regs_len {
                    let r = dirty_regs_list[dri] as usize;
                    rs.kind[r] = 0u8;
                    rs.c32_p1[r] = 0u8;
                    rs.sh_k[r] = 0u8;
                }
                dirty_regs_len = 0usize;
                dirty_regs_mask = 0u32;
                dep_list_len = 0usize;
                dep_reg_mask = 0u32;
                dep_src_mask = 0u32;
            }
            reg_z32_mask = 0u32;
            reg_z8_mask = 0u32;
            if dirty_slots.len() > 0usize {
                for di in 0usize..dirty_slots.len() {
                    let s = dirty_slots[di];
                    slots.update(s, |e| { e.valid = false; e.hi_valid = false; });
                }
                dirty_slots.clear();
                slot_reg_mask = 0u32;
            }
            if has_reloc[i] {
                continue;
            }
        }
        if deleted[i] {
            continue;
        }
        let orig_w = words[i];
        let mut w = orig_w;

        // Step A: Try rewriting base-pointer load/store `[xB, #0]` -> `[sp, #off]`, `[xR, #off]`, or `[xB, xI]`
        let hi10_orig = w >> 22u32;
        let is_uoff_ldst = (hi10_orig & 0xfeu32) == 0xe4u32;
        if dirty_regs_len > 0usize {
            if is_uoff_ldst {
                let rn = (w >> 5u32) & 31u32;
                let imm12 = (w >> 10u32) & 0xfffu32;
                if rn != 31u32 {
                    let sz = hi10_orig >> 8u32;
                    let scale: u32 = 1u32 << sz;
                    let rk = rs.kind[rn as usize];
                    if rk == 2u8 || rk == 3u8 {
                        let new_bo = rs.val[rn as usize] + (imm12 << sz);
                        let new_base = if rk == 2u8 { 31u32 } else { rs.base[rn as usize] as u32 };
                        if (new_bo & (scale - 1u32)) == 0u32 && (new_bo >> sz) < 4096u32 {
                            let new_imm12 = new_bo >> sz;
                            w = (w & 0xffc0_001fu32) | (new_imm12 << 10u32) | (new_base << 5u32);
                        }
                    } else if rk == 4u8 && imm12 == 0u32 && sz != 1u32 {
                        let base_r = rs.base[rn as usize] as u32;
                        let idx_r = rs.val[rn as usize];
                        let rt = w & 31u32;
                        if base_r < 31u32 && idx_r < 31u32 {
                            let reg_op: u32 = if hi10_orig == 0x0e5u32 {
                                0x3860_6800u32
                            } else if hi10_orig == 0x0e4u32 {
                                0x3820_6800u32
                            } else if hi10_orig == 0x2e5u32 {
                                0xb860_6800u32
                            } else if hi10_orig == 0x2e4u32 {
                                0xb820_6800u32
                            } else if hi10_orig == 0x3e5u32 {
                                0xf860_6800u32
                            } else {
                                0xf820_6800u32
                            };
                            w = reg_op | (idx_r << 16u32) | (base_r << 5u32) | rt;
                        }
                    }
                }
            } else {
                // Step B: Copy-prop + `ror`/`extr` + fold small constant RHS
                w = peephole_2a_step_b(w, &rs);
            }
            // Copy-prop source register on `str/strw/strh/strb` (both uoff and reg-offset)
            if (hi10_orig & 0xffu32) == 0xe4u32
                || ((w & 0x3ba0_fc00u32) == 0x3820_6800u32 && ((w >> 22u32) & 1u32) == 0u32)
            {
                let is32_st = (w >> 30u32) != 3u32;
                let rt = w & 31u32;
                if rt < 31u32 {
                    if rs.kind[rt as usize] == 3u8 && rs.val[rt as usize] == 0u32 {
                        let nb = rs.base[rt as usize] as u32;
                        w = (w & 0xffff_ffe0u32) | nb;
                    } else if is32_st && rs.c32_p1[rt as usize] != 0u8 {
                        let nb = (rs.c32_p1[rt as usize] - 1u8) as u32;
                        w = (w & 0xffff_ffe0u32) | nb;
                    }
                }
            }
        }

        // Step C: Forward `[sp, #bo]` loads from tracked live registers or small constants
        let hi10 = w >> 22u32;
        if dirty_slots.len() > 0usize
            && ((w >> 5u32) & 31u32) == 31u32
            && (hi10 == 0x3e5u32 || hi10 == 0x2e5u32 || hi10 == 0x0e5u32)
        {
            let rd = w & 31u32;
            let imm12 = (w >> 10u32) & 0xfffu32;
            let width: u8 = if hi10 == 0x3e5u32 { 8u8 } else if hi10 == 0x2e5u32 { 4u8 } else { 1u8 };
            let bo = imm12 * (width as u32);
            let wi = (bo >> 3u32) as usize;
            if rd != 31u32 && wi < slot_cap {
                let sl = slots[wi];
                if sl.valid && sl.bo == bo && sl.w == width {
                    let mut forwarded = false;
                    if sl.has_reg {
                        let sr = sl.reg as u32;
                        if width == 8u8 {
                            if sr == rd {
                                deleted.update(i, |d| { *d = true; });
                                changed = true;
                                continue;
                            } else {
                                w = 0xaa00_03e0u32 | (sr << 16u32) | rd;
                                forwarded = true;
                            }
                        } else if width == 4u8 {
                            if sr == rd && (reg_z32_mask & (1u32 << sr)) != 0u32 {
                                deleted.update(i, |d| { *d = true; });
                                changed = true;
                                continue;
                            } else {
                                w = 0x2a00_03e0u32 | (sr << 16u32) | rd;
                                forwarded = true;
                            }
                        } else if (reg_z8_mask & (1u32 << sr)) != 0u32 {
                            if sr == rd {
                                deleted.update(i, |d| { *d = true; });
                                changed = true;
                                continue;
                            } else {
                                w = 0x2a00_03e0u32 | (sr << 16u32) | rd;
                                forwarded = true;
                            }
                        } else {
                            w = 0x5300_1c00u32 | (sr << 5u32) | rd;
                            forwarded = true;
                        }
                    }
                    if !forwarded && sl.has_const {
                        let c = sl.const_v;
                        if (width == 1u8 && c <= 255u32) || (width >= 4u8 && c <= 65535u32) {
                            w = 0xd280_0000u32 | (c << 5u32) | rd;
                            forwarded = true;
                        }
                    }
                    if !forwarded && width == 8u8 && sl.ek == 2u8 && sl.ev < 4096u32 {
                        w = 0x9100_03e0u32 | (sl.ev << 10u32) | rd;
                    } else if !forwarded && width == 8u8 && sl.ek == 3u8 && sl.ev < 4096u32 {
                        let eb = sl.eb as u32;
                        let ev = sl.ev;
                        if ev == 0u32 {
                            w = 0xaa00_03e0u32 | (eb << 16u32) | rd;
                        } else {
                            w = 0x9100_0000u32 | (ev << 10u32) | (eb << 5u32) | rd;
                        }
                    }
                } else if sl.valid && sl.w == 8u8 && sl.has_reg {
                    let sr = sl.reg as u32;
                    if width == 4u8 && bo == sl.bo {
                        w = 0x2a00_03e0u32 | (sr << 16u32) | rd;
                    } else if width == 4u8 && bo == sl.bo + 4u32 {
                        w = 0xd360_fc00u32 | (sr << 5u32) | rd;
                    } else if width == 1u8 && bo == sl.bo {
                        w = 0x5300_1c00u32 | (sr << 5u32) | rd;
                    } else if width == 1u8 && bo == sl.bo + 4u32 {
                        w = 0xd360_9c00u32 | (sr << 5u32) | rd;
                    }
                } else if width == 8u8 && (bo & 7u32) == 0u32 && sl.valid && sl.w == 4u8 && sl.bo == bo && sl.hi_valid {
                    let lo_r: u32 = if sl.has_reg {
                        sl.reg as u32
                    } else if sl.has_const && sl.const_v == 0u32 {
                        31u32
                    } else {
                        32u32
                    };
                    let hi_r = sl.hi_reg as u32;
                    if lo_r == 31u32 && hi_r == 31u32 {
                        w = 0xd280_0000u32 | rd;
                    } else if lo_r == 31u32 && hi_r < 31u32 {
                        w = 0xaa00_83e0u32 | (hi_r << 16u32) | rd;
                    } else if lo_r < 31u32 && hi_r == 31u32 && (reg_z32_mask & (1u32 << lo_r)) != 0u32 {
                        w = 0x2a00_03e0u32 | (lo_r << 16u32) | rd;
                    } else if lo_r < 31u32 && hi_r < 31u32 && (reg_z32_mask & (1u32 << lo_r)) != 0u32 {
                        w = 0xaa00_8000u32 | (hi_r << 16u32) | (lo_r << 5u32) | rd;
                    }
                }
            }
        }

        // Step D: Delete self-`mov xR, xR` (and `mov wR, wR` when `reg_z32[R]`)
        let hi8_d = w >> 24u32;
        if hi8_d == 0xaau32 && (w & 0xffe0_ffe0u32) == 0xaa00_03e0u32 {
            let rd = w & 31u32;
            let rm = (w >> 16u32) & 31u32;
            if rd == rm {
                deleted.update(i, |d| { *d = true; });
                changed = true;
                continue;
            }
        } else if hi8_d == 0x2au32 && (w & 0xffe0_ffe0u32) == 0x2a00_03e0u32 {
            let rd = w & 31u32;
            let rm = (w >> 16u32) & 31u32;
            if rd == rm && rd < 31u32 && (reg_z32_mask & (1u32 << rd)) != 0u32 {
                deleted.update(i, |d| { *d = true; });
                changed = true;
                continue;
            }
        } else if hi8_d == 0x53u32 && (w & 0xffff_fc00u32) == 0x5300_1c00u32 {
            let rd = w & 31u32;
            let rn = (w >> 5u32) & 31u32;
            if rn < 31u32 && (reg_z8_mask & (1u32 << rn)) != 0u32 {
                if rd == rn {
                    deleted.update(i, |d| { *d = true; });
                    changed = true;
                    continue;
                } else if rd < 31u32 {
                    w = 0xaa00_03e0u32 | (rn << 16u32) | rd;
                }
            }
        }

        if w != orig_w {
            words.update(i, |slot| { *slot = w; });
            changed = true;
        }

        // Step E: Update BB abstract state after instruction `w`
        let op6 = w >> 26u32;
        let hi10_e = w >> 22u32;
        let is_bb_end = op6 == 0x05u32
            || op6 == 0x25u32
            || (op6 == 0x15u32 && (w & 0xff00_0010u32) == 0x5400_0000u32)
            || ((op6 & 0x1fu32) == 0x0du32 && (w & 0x7e00_0000u32) == 0x3400_0000u32)
            || (op6 == 0x35u32 && ((w & 0xff9f_fc1fu32) == 0xd61f_0000u32 || (w & 0xffe0_001fu32) == 0xd420_0000u32))
            || w == 0x9100_03bfu32;
        if is_bb_end {
            if dirty_regs_len > 0usize {
                for dri in 0usize..dirty_regs_len {
                    let r = dirty_regs_list[dri] as usize;
                    rs.kind[r] = 0u8;
                    rs.c32_p1[r] = 0u8;
                    rs.sh_k[r] = 0u8;
                }
                dirty_regs_len = 0usize;
                dirty_regs_mask = 0u32;
                dep_list_len = 0usize;
                dep_reg_mask = 0u32;
                dep_src_mask = 0u32;
            }
            reg_z32_mask = 0u32;
            reg_z8_mask = 0u32;
            if dirty_slots.len() > 0usize {
                for di in 0usize..dirty_slots.len() {
                    let s = dirty_slots[di];
                    slots.update(s, |e| { e.valid = false; e.hi_valid = false; });
                }
                dirty_slots.clear();
                slot_reg_mask = 0u32;
            }
            continue;
        }

        let is_uoff_store = (hi10_e & 0xffu32) == 0xe4u32;
        let p9_e = hi10_e & 0x1ffu32;
        let is_reg_store = (w & 0x3ba0_fc00u32) == 0x3820_6800u32 && ((w >> 22u32) & 1u32) == 0u32;
        let is_any_store = is_uoff_store
            || is_reg_store
            || p9_e == 0x0a4u32
            || p9_e == 0x0a6u32
            || p9_e == 0x0a2u32;
        if is_any_store {
            let rn = (w >> 5u32) & 31u32;
            if rn != 31u32 || is_reg_store {
                if dirty_slots.len() > 0usize {
                    for di in 0usize..dirty_slots.len() {
                        let s = dirty_slots[di];
                        slots.update(s, |e| { e.valid = false; e.hi_valid = false; });
                    }
                    dirty_slots.clear();
                    slot_reg_mask = 0u32;
                }
            } else if is_uoff_store {
                let rt = w & 31u32;
                let imm12 = (w >> 10u32) & 0xfffu32;
                let sz = hi10_e >> 8u32;
                let width: u8 = if sz == 3u32 { 8u8 } else if sz == 2u32 { 4u8 } else if sz == 1u32 { 2u8 } else { 1u8 };
                let bo = imm12 << sz;
                let wi = (bo >> 3u32) as usize;
                if wi < slot_cap {
                    let prev = slots[wi];
                    if width == 4u8 && (bo & 7u32) == 4u32 && prev.valid && prev.w == 4u8 && prev.bo == bo - 4u32 {
                        let mut nsl = prev;
                        nsl.hi_valid = true;
                        nsl.hi_reg = u8::truncate(rt);
                        slots.update(wi, |e| { *e = nsl; });
                        if rt < 31u32 {
                            slot_reg_mask = slot_reg_mask | (1u32 << rt);
                        }
                    } else {
                        if !prev.valid {
                            dirty_slots.push(wi);
                        }
                        let mut nsl = PeepSlot::empty();
                        nsl.valid = true;
                        nsl.bo = bo;
                        nsl.w = width;
                        if rt == 31u32 {
                            nsl.has_const = true;
                            nsl.const_v = 0u32;
                        } else {
                            nsl.has_reg = true;
                            nsl.reg = u8::truncate(rt);
                            slot_reg_mask = slot_reg_mask | (1u32 << rt);
                            let rtk = rs.kind[rt as usize];
                            if rtk == 1u8 {
                                nsl.has_const = true;
                                nsl.const_v = rs.val[rt as usize];
                            } else if width == 8u8 && (rtk == 2u8 || rtk == 3u8) {
                                let rtb = rs.base[rt as usize];
                                nsl.ek = rtk;
                                nsl.eb = rtb;
                                nsl.ev = rs.val[rt as usize];
                                if rtk == 3u8 && rtb < 31u8 {
                                    slot_reg_mask = slot_reg_mask | (1u32 << (rtb as u32));
                                }
                            }
                        }
                        slots.update(wi, |e| { *e = nsl; });
                    }
                }
            } else if hi10_e == 0x2a4u32 {
                let imm7 = (w >> 15u32) & 0x7fu32;
                if (imm7 & 0x40u32) == 0u32 {
                    let wi = imm7 as usize;
                    if wi < slot_cap && (slots[wi].valid || slots[wi].hi_valid) {
                        slots.update(wi, |e| { e.valid = false; e.hi_valid = false; });
                    }
                    if wi + 1usize < slot_cap && (slots[wi + 1usize].valid || slots[wi + 1usize].hi_valid) {
                        slots.update(wi + 1usize, |e| { e.valid = false; e.hi_valid = false; });
                    }
                } else if dirty_slots.len() > 0usize {
                    for di in 0usize..dirty_slots.len() {
                        let s = dirty_slots[di];
                        slots.update(s, |e| { e.valid = false; e.hi_valid = false; });
                    }
                    dirty_slots.clear();
                    slot_reg_mask = 0u32;
                }
            } else if dirty_slots.len() > 0usize {
                for di in 0usize..dirty_slots.len() {
                    let s = dirty_slots[di];
                    slots.update(s, |e| { e.valid = false; e.hi_valid = false; });
                }
                dirty_slots.clear();
                slot_reg_mask = 0u32;
            }
            continue;
        }

        // Decode written register(s) & update register/slot state
        let mut wd1: u32 = 31u32;
        let mut wd2: u32 = 31u32;
        let mut new_rk: u8 = 0u8;
        let mut new_rv: u32 = 0u32;
        let mut new_rb: u32 = 0u32;
        let mut new_z32 = false;
        let mut new_z8 = false;
        let mut new_c32_p1: u8 = 0u8;
        let mut new_sh_k: u8 = 0u8;
        let mut new_sh_src: u32 = 31u32;
        let mut new_sh_amt: u32 = 0u32;
        let mut record_sp_load_wi: usize = slot_cap;
        let mut record_sp_load_bo: u32 = 0u32;
        let mut record_sp_load_w: u8 = 0u8;

        if (hi10_e & 0xffu32) == 0xe5u32 {
            wd1 = w & 31u32;
            let rn = (w >> 5u32) & 31u32;
            let imm12 = (w >> 10u32) & 0xfffu32;
            let sz = hi10_e >> 8u32;
            let width: u8 = if sz == 3u32 { 8u8 } else if sz == 2u32 { 4u8 } else if sz == 1u32 { 2u8 } else { 1u8 };
            new_z32 = width <= 4u8;
            new_z8 = width == 1u8;
            if rn == 31u32 && wd1 != 31u32 && (width == 8u8 || width == 4u8 || width == 1u8) {
                let bo = imm12 << sz;
                let wi = (bo >> 3u32) as usize;
                if wi < slot_cap {
                    record_sp_load_wi = wi;
                    record_sp_load_bo = bo;
                    record_sp_load_w = width;
                }
            }
        } else if hi10_e == 0x244u32 {
            wd1 = w & 31u32;
            let rn = (w >> 5u32) & 31u32;
            let imm12 = (w >> 10u32) & 0xfffu32;
            if rn == 31u32 {
                new_rk = 2u8;
                new_rv = imm12;
            } else if rs.kind[rn as usize] == 2u8 {
                new_rk = 2u8;
                new_rv = rs.val[rn as usize] + imm12;
            } else if rs.kind[rn as usize] == 3u8 && (rs.base[rn as usize] as u32) != wd1 {
                new_rk = 3u8;
                new_rb = rs.base[rn as usize] as u32;
                new_rv = rs.val[rn as usize] + imm12;
            } else if rn != wd1 {
                new_rk = 3u8;
                new_rb = rn;
                new_rv = imm12;
            }
        } else if (w >> 21u32) == 0x694u32 {
            wd1 = w & 31u32;
            let imm16 = (w >> 5u32) & 0xffffu32;
            new_rk = 1u8;
            new_rv = imm16;
            new_z32 = true;
            new_z8 = imm16 <= 255u32;
        } else if (w & 0xffe0_ffe0u32) == 0xaa00_03e0u32 {
            wd1 = w & 31u32;
            let rm = (w >> 16u32) & 31u32;
            if rm == 31u32 {
                new_rk = 1u8;
                new_rv = 0u32;
                new_z32 = true;
                new_z8 = true;
            } else {
                new_z32 = (reg_z32_mask & (1u32 << rm)) != 0u32;
                new_z8 = (reg_z8_mask & (1u32 << rm)) != 0u32;
                let mk = rs.kind[rm as usize];
                if mk == 1u8 || mk == 2u8 {
                    new_rk = mk;
                    new_rv = rs.val[rm as usize];
                } else if mk == 3u8 && (rs.base[rm as usize] as u32) != wd1 {
                    new_rk = 3u8;
                    new_rb = rs.base[rm as usize] as u32;
                    new_rv = rs.val[rm as usize];
                } else if rm != wd1 {
                    new_rk = 3u8;
                    new_rb = rm;
                    new_rv = 0u32;
                }
            }
        } else if (w & 0xffe0_ffe0u32) == 0x2a00_03e0u32 {
            wd1 = w & 31u32;
            let rm = (w >> 16u32) & 31u32;
            new_z32 = true;
            if rm == 31u32 {
                new_rk = 1u8;
                new_rv = 0u32;
                new_z8 = true;
            } else {
                new_z8 = (reg_z8_mask & (1u32 << rm)) != 0u32;
                if rs.kind[rm as usize] == 1u8 {
                    new_rk = 1u8;
                    new_rv = rs.val[rm as usize];
                } else if rm != wd1 {
                    let c32_m = rs.c32_p1[rm as usize];
                    let src32 = if c32_m != 0u8 { (c32_m - 1u8) as u32 } else { rm };
                    if src32 != wd1 {
                        new_c32_p1 = u8::truncate(src32 + 1u32);
                    }
                }
            }
        } else if (w & 0xffff_fc00u32) == 0x5300_1c00u32 || (w & 0xffff_fc00u32) == 0xd360_9c00u32 {
            wd1 = w & 31u32;
            new_z32 = true;
            new_z8 = true;
        } else if hi10_e == 0x14cu32 || hi10_e == 0x34du32 {
            wd1 = w & 31u32;
            let rn = (w >> 5u32) & 31u32;
            let immr = (w >> 16u32) & 63u32;
            let imms = (w >> 10u32) & 63u32;
            let is64 = (w >> 31u32) != 0u32;
            new_z32 = !is64;
            if rn < 31u32 && rn != wd1 {
                if !is64 {
                    if imms == 31u32 && immr >= 1u32 && immr <= 31u32 {
                        new_sh_k = 1u8;
                        new_sh_src = rn;
                        new_sh_amt = immr;
                    } else if imms + 1u32 == immr && immr >= 1u32 && immr <= 31u32 {
                        new_sh_k = 2u8;
                        new_sh_src = rn;
                        new_sh_amt = 32u32 - immr;
                    }
                } else {
                    if imms == 63u32 && immr >= 1u32 && immr <= 63u32 {
                        new_sh_k = 3u8;
                        new_sh_src = rn;
                        new_sh_amt = immr;
                    } else if imms + 1u32 == immr && immr >= 1u32 && immr <= 63u32 {
                        new_sh_k = 4u8;
                        new_sh_src = rn;
                        new_sh_amt = 64u32 - immr;
                    }
                }
            }
        } else if (w & 0xffe0_fc00u32) == 0x8b00_0000u32 {
            wd1 = w & 31u32;
            let rn = (w >> 5u32) & 31u32;
            let rm = (w >> 16u32) & 31u32;
            if wd1 < 31u32 && rn < 31u32 && rm < 31u32 && rn != wd1 && rm != wd1 {
                new_rk = 4u8;
                new_rb = rn;
                new_rv = rm;
            }
        } else if (w & 0x3ba0_fc00u32) == 0x3820_6800u32 && ((w >> 22u32) & 1u32) == 1u32 {
            wd1 = w & 31u32;
            let sz_bits = w >> 30u32;
            new_z32 = sz_bits < 3u32;
            new_z8 = sz_bits == 0u32;
        } else if (w & 0xffff_0fe0u32) == 0x9a9f_07e0u32 {
            wd1 = w & 31u32;
            new_z32 = true;
            new_z8 = true;
        } else if p9_e == 0x0a5u32 || p9_e == 0x0a7u32 || p9_e == 0x0a3u32 {
            wd1 = w & 31u32;
            wd2 = (w >> 10u32) & 31u32;
        } else if (w & 0xffe0_fc1fu32) == 0xeb00_001fu32
            || (w & 0xffe0_fc1fu32) == 0x6b00_001fu32
            || (w & 0xff80_001fu32) == 0xf100_001fu32
            || (w & 0xff80_001fu32) == 0x7100_001fu32
        {
            wd1 = 31u32;
        } else {
            wd1 = w & 31u32;
            if (w >> 31u32) == 0u32 {
                new_z32 = true;
            }
        }

        // Invalidate `wd1` (and `wd2`) across tracked dependents & stack slots in O(active)
        if wd1 < 31u32 {
            let w1_bit = 1u32 << wd1;
            if (dep_src_mask & w1_bit) != 0u32 {
                dep_src_mask = dep_src_mask & !w1_bit;
                let w1_p1 = u8::truncate(wd1 + 1u32);
                for dpi in 0usize..dep_list_len {
                    let r = dep_list[dpi] as usize;
                    if r != (wd1 as usize) {
                        let rk = rs.kind[r];
                        if rk == 3u8 && (rs.base[r] as u32) == wd1 {
                            rs.kind[r] = 0u8;
                        } else if rk == 4u8 && ((rs.base[r] as u32) == wd1 || rs.val[r] == wd1) {
                            rs.kind[r] = 0u8;
                        }
                        if rs.c32_p1[r] == w1_p1 {
                            rs.c32_p1[r] = 0u8;
                        }
                        if rs.sh_k[r] != 0u8 && (rs.sh_src[r] as u32) == wd1 {
                            rs.sh_k[r] = 0u8;
                        }
                    }
                }
            }
            if new_z32 {
                reg_z32_mask = reg_z32_mask | w1_bit;
            } else {
                reg_z32_mask = reg_z32_mask & !w1_bit;
            }
            if new_z8 {
                reg_z8_mask = reg_z8_mask | w1_bit;
            } else {
                reg_z8_mask = reg_z8_mask & !w1_bit;
            }
            let has_state = new_rk != 0u8 || new_c32_p1 != 0u8 || new_sh_k != 0u8;
            if has_state || (dirty_regs_mask & w1_bit) != 0u32 {
                let w1u = wd1 as usize;
                rs.kind[w1u] = new_rk;
                rs.val[w1u] = new_rv;
                rs.base[w1u] = u8::truncate(new_rb);
                rs.c32_p1[w1u] = new_c32_p1;
                rs.sh_k[w1u] = new_sh_k;
                rs.sh_src[w1u] = u8::truncate(new_sh_src);
                rs.sh_amt[w1u] = u8::truncate(new_sh_amt);
                if has_state && (dirty_regs_mask & w1_bit) == 0u32 {
                    dirty_regs_mask = dirty_regs_mask | w1_bit;
                    dirty_regs_list[dirty_regs_len] = u8::truncate(wd1);
                    dirty_regs_len += 1usize;
                }
                if new_rk == 3u8 || new_rk == 4u8 || new_c32_p1 != 0u8 || new_sh_k != 0u8 {
                    if (dep_reg_mask & w1_bit) == 0u32 {
                        dep_reg_mask = dep_reg_mask | w1_bit;
                        dep_list[dep_list_len] = u8::truncate(wd1);
                        dep_list_len += 1usize;
                    }
                    if new_rk == 3u8 {
                        dep_src_mask = dep_src_mask | (1u32 << new_rb);
                    } else if new_rk == 4u8 {
                        dep_src_mask = dep_src_mask | (1u32 << new_rb) | (1u32 << new_rv);
                    }
                    if new_c32_p1 != 0u8 {
                        dep_src_mask = dep_src_mask | (1u32 << ((new_c32_p1 - 1u8) as u32));
                    }
                    if new_sh_k != 0u8 {
                        dep_src_mask = dep_src_mask | (1u32 << new_sh_src);
                    }
                }
            }
            if (slot_reg_mask & w1_bit) != 0u32 {
                slot_reg_mask = slot_reg_mask & !w1_bit;
                let w1_u8 = u8::truncate(wd1);
                for di in 0usize..dirty_slots.len() {
                    let s = dirty_slots[di];
                    let mut nsl = slots[s];
                    let mut mod_s = false;
                    if nsl.valid {
                        if nsl.has_reg && nsl.reg == w1_u8 {
                            nsl.has_reg = false;
                            mod_s = true;
                        }
                        if nsl.ek == 3u8 && nsl.eb == w1_u8 {
                            nsl.ek = 0u8;
                            mod_s = true;
                        }
                    }
                    if nsl.hi_valid && nsl.hi_reg == w1_u8 {
                        nsl.hi_valid = false;
                        mod_s = true;
                    }
                    if mod_s {
                        slots.update(s, |e| { *e = nsl; });
                    }
                }
            }
        }
        if wd2 < 31u32 {
            let w2_bit = 1u32 << wd2;
            if (dep_src_mask & w2_bit) != 0u32 {
                dep_src_mask = dep_src_mask & !w2_bit;
                let w2_p1 = u8::truncate(wd2 + 1u32);
                for dpi in 0usize..dep_list_len {
                    let r = dep_list[dpi] as usize;
                    let rk = rs.kind[r];
                    if rk == 3u8 && (rs.base[r] as u32) == wd2 {
                        rs.kind[r] = 0u8;
                    } else if rk == 4u8 && ((rs.base[r] as u32) == wd2 || rs.val[r] == wd2) {
                        rs.kind[r] = 0u8;
                    }
                    if rs.c32_p1[r] == w2_p1 {
                        rs.c32_p1[r] = 0u8;
                    }
                    if rs.sh_k[r] != 0u8 && (rs.sh_src[r] as u32) == wd2 {
                        rs.sh_k[r] = 0u8;
                    }
                }
            }
            reg_z32_mask = reg_z32_mask & !w2_bit;
            reg_z8_mask = reg_z8_mask & !w2_bit;
            if (dirty_regs_mask & w2_bit) != 0u32 {
                let w2u = wd2 as usize;
                rs.kind[w2u] = 0u8;
                rs.c32_p1[w2u] = 0u8;
                rs.sh_k[w2u] = 0u8;
            }
            if (slot_reg_mask & w2_bit) != 0u32 {
                slot_reg_mask = slot_reg_mask & !w2_bit;
                let w2_u8 = u8::truncate(wd2);
                for di in 0usize..dirty_slots.len() {
                    let s = dirty_slots[di];
                    let mut nsl = slots[s];
                    let mut mod_s = false;
                    if nsl.valid {
                        if nsl.has_reg && nsl.reg == w2_u8 {
                            nsl.has_reg = false;
                            mod_s = true;
                        }
                        if nsl.ek == 3u8 && nsl.eb == w2_u8 {
                            nsl.ek = 0u8;
                            mod_s = true;
                        }
                    }
                    if nsl.hi_valid && nsl.hi_reg == w2_u8 {
                        nsl.hi_valid = false;
                        mod_s = true;
                    }
                    if mod_s {
                        slots.update(s, |e| { *e = nsl; });
                    }
                }
            }
        }
        if record_sp_load_wi < slot_cap && wd1 < 31u32 {
            if !slots[record_sp_load_wi].valid {
                dirty_slots.push(record_sp_load_wi);
            }
            let mut nsl = PeepSlot::empty();
            nsl.valid = true;
            nsl.bo = record_sp_load_bo;
            nsl.w = record_sp_load_w;
            nsl.has_reg = true;
            nsl.reg = u8::truncate(wd1);
            slots.update(record_sp_load_wi, |e| { *e = nsl; });
            slot_reg_mask = slot_reg_mask | (1u32 << wd1);
        }
    }
    changed
}

/// Pass 2b: Whole-function non-escaped DSE + 128-bit CFG-wide exact liveness DSE.
fn peephole_pass_2b(
    words: &[u32],
    deleted: &mut Vec<bool>,
    is_target: &[bool],
    has_reloc: &[bool],
    br_target: &[i32],
    targets: &[usize],
    has_back_edge: bool,
    has_big_sp_add: bool,
    cur_escaped: &[bool],
    slive: &mut Vec<PeepSlive>,
) -> bool with Alloc {
    let n = words.len();
    let max_esc_words = cur_escaped.len();
    let mut changed = false;

    let mut word_read: Vec<bool> = Vec::with_capacity(max_esc_words);
    for _ in 0usize..max_esc_words {
        word_read.push(false);
    }
    for i in 0usize..n {
        if deleted[i] {
            continue;
        }
        let w = words[i];
        if ((w >> 5u32) & 31u32) != 31u32 {
            continue;
        }
        let hi10 = w >> 22u32;
        if (hi10 & 0xffu32) == 0xe5u32 {
            let sz = hi10 >> 8u32;
            let imm12 = (w >> 10u32) & 0xfffu32;
            let wi: usize = if sz == 3u32 {
                imm12 as usize
            } else if sz == 2u32 {
                (imm12 >> 1u32) as usize
            } else if sz == 1u32 {
                (imm12 >> 2u32) as usize
            } else {
                (imm12 >> 3u32) as usize
            };
            if wi < max_esc_words && !word_read[wi] {
                word_read.update(wi, |v| { *v = true; });
            }
        } else if hi10 == 0x2a5u32 {
            let imm7 = (w >> 15u32) & 0x7fu32;
            if (imm7 & 0x40u32) == 0u32 {
                let wi = imm7 as usize;
                if wi < max_esc_words && !word_read[wi] { word_read.update(wi, |v| { *v = true; }); }
                if wi + 1usize < max_esc_words && !word_read[wi + 1usize] { word_read.update(wi + 1usize, |v| { *v = true; }); }
            }
        }
    }
    for i in 0usize..n {
        if deleted[i] || has_reloc[i] {
            continue;
        }
        let w = words[i];
        if ((w >> 5u32) & 31u32) != 31u32 {
            continue;
        }
        let hi10 = w >> 22u32;
        if (hi10 & 0xffu32) == 0xe4u32 {
            let sz = hi10 >> 8u32;
            let imm12 = (w >> 10u32) & 0xfffu32;
            let bo = imm12 << sz;
            if bo >= OUT_AREA && (!has_big_sp_add || bo < 4096u32) {
                let wi = (bo >> 3u32) as usize;
                if wi < max_esc_words && !cur_escaped[wi] && !word_read[wi] {
                    deleted.update(i, |d| { *d = true; });
                    changed = true;
                }
            }
        }
    }

    // 128-bit CFG-wide exact liveness for non-escaped stack words `wi in 24..152`
    let base_wi: usize = (OUT_AREA / 8u32) as usize;
    let mut track_lo: u64 = 0u64;
    let mut track_hi: u64 = 0u64;
    let max_t: usize = if max_esc_words < base_wi + 128usize { max_esc_words } else { base_wi + 128usize };
    for wi in base_wi..max_t {
        if !cur_escaped[wi] && word_read[wi] {
            let bit = u32::truncate(wi - base_wi);
            if bit < 64u32 {
                track_lo = track_lo | (1u64 << bit);
            } else {
                track_hi = track_hi | (1u64 << (bit - 64u32));
            }
        }
    }
    if track_lo != 0u64 || track_hi != 0u64 {
        for ti in 0usize..targets.len() {
            let t = targets[ti];
            let p = slive[t];
            if p.lo != 0u64 || p.hi != 0u64 {
                slive.update(t, |v| { *v = PeepSlive { lo: 0u64, hi: 0u64 }; });
            }
        }
        let mut s_conv = !has_back_edge;
        if has_back_edge {
            for _spass in 0usize..6usize {
                let mut schanged = false;
                let mut cur_lo: u64 = 0u64;
                let mut cur_hi: u64 = 0u64;
                let mut si: usize = n;
                while si > 0usize
                    decreases si
                {
                    si -= 1usize;
                    if !deleted[si] {
                        let w = words[si];
                        let op6 = w >> 26u32;
                        let rn = (w >> 5u32) & 31u32;
                        if rn == 31u32 {
                            let hi10 = w >> 22u32;
                            if (hi10 & 0xffu32) == 0xe5u32 {
                                let sz = hi10 >> 8u32;
                                let imm12 = (w >> 10u32) & 0xfffu32;
                                let wi = ((imm12 << sz) >> 3u32) as usize;
                                if wi >= base_wi && wi < max_t {
                                    let b = u32::truncate(wi - base_wi);
                                    if b < 64u32 { cur_lo = cur_lo | (1u64 << b); } else { cur_hi = cur_hi | (1u64 << (b - 64u32)); }
                                }
                            } else if hi10 == 0x3e4u32 {
                                let wi = ((w >> 10u32) & 0xfffu32) as usize;
                                if wi >= base_wi && wi < max_t {
                                    let b = u32::truncate(wi - base_wi);
                                    if b < 64u32 { cur_lo = cur_lo & !(1u64 << b); } else { cur_hi = cur_hi & !(1u64 << (b - 64u32)); }
                                }
                            } else if hi10 == 0x2a5u32 {
                                let imm7 = (w >> 15u32) & 0x7fu32;
                                if (imm7 & 0x40u32) == 0u32 {
                                    let wi = imm7 as usize;
                                    if wi >= base_wi && wi < max_t {
                                        let b = u32::truncate(wi - base_wi);
                                        if b < 64u32 { cur_lo = cur_lo | (1u64 << b); } else { cur_hi = cur_hi | (1u64 << (b - 64u32)); }
                                    }
                                    if wi + 1usize >= base_wi && wi + 1usize < max_t {
                                        let b = u32::truncate(wi + 1usize - base_wi);
                                        if b < 64u32 { cur_lo = cur_lo | (1u64 << b); } else { cur_hi = cur_hi | (1u64 << (b - 64u32)); }
                                    }
                                }
                            } else if hi10 == 0x2a4u32 {
                                let imm7 = (w >> 15u32) & 0x7fu32;
                                if (imm7 & 0x40u32) == 0u32 {
                                    let wi = imm7 as usize;
                                    if wi >= base_wi && wi < max_t {
                                        let b = u32::truncate(wi - base_wi);
                                        if b < 64u32 { cur_lo = cur_lo & !(1u64 << b); } else { cur_hi = cur_hi & !(1u64 << (b - 64u32)); }
                                    }
                                    if wi + 1usize >= base_wi && wi + 1usize < max_t {
                                        let b = u32::truncate(wi + 1usize - base_wi);
                                        if b < 64u32 { cur_lo = cur_lo & !(1u64 << b); } else { cur_hi = cur_hi & !(1u64 << (b - 64u32)); }
                                    }
                                }
                            } else if w == 0xd65f_03c0u32 {
                                cur_lo = 0u64;
                                cur_hi = 0u64;
                            } else if (w & 0xff9f_fc1fu32) == 0xd61f_0000u32 {
                                cur_lo = track_lo;
                                cur_hi = track_hi;
                            } else if !has_reloc[si] && op6 == 0x05u32 {
                                let tgt = br_target[si];
                                if tgt >= 0i32 && (tgt.cast_unsigned() as usize) < n {
                                    let p = slive[tgt.cast_unsigned() as usize];
                                    cur_lo = p.lo;
                                    cur_hi = p.hi;
                                } else if tgt >= 0i32 && (tgt.cast_unsigned() as usize) == n {
                                    cur_lo = 0u64;
                                    cur_hi = 0u64;
                                } else {
                                    cur_lo = track_lo;
                                    cur_hi = track_hi;
                                }
                            } else if !has_reloc[si]
                                && ((w & 0xff00_0010u32) == 0x5400_0000u32 || (w & 0x7e00_0000u32) == 0x3400_0000u32)
                            {
                                let tgt = br_target[si];
                                if tgt >= 0i32 && (tgt.cast_unsigned() as usize) < n {
                                    let p = slive[tgt.cast_unsigned() as usize];
                                    cur_lo = cur_lo | p.lo;
                                    cur_hi = cur_hi | p.hi;
                                } else if tgt < 0i32 || (tgt.cast_unsigned() as usize) > n {
                                    cur_lo = track_lo;
                                    cur_hi = track_hi;
                                }
                            }
                        } else if op6 == 0x05u32 && !has_reloc[si] {
                            let tgt = br_target[si];
                            if tgt >= 0i32 && (tgt.cast_unsigned() as usize) < n {
                                let p = slive[tgt.cast_unsigned() as usize];
                                cur_lo = p.lo;
                                cur_hi = p.hi;
                            } else if tgt >= 0i32 && (tgt.cast_unsigned() as usize) == n {
                                cur_lo = 0u64;
                                cur_hi = 0u64;
                            } else {
                                cur_lo = track_lo;
                                cur_hi = track_hi;
                            }
                        } else if (op6 == 0x15u32 || (op6 & 0x1fu32) == 0x0du32) && !has_reloc[si] {
                            if (w & 0xff00_0010u32) == 0x5400_0000u32 || (w & 0x7e00_0000u32) == 0x3400_0000u32 {
                                let tgt = br_target[si];
                                if tgt >= 0i32 && (tgt.cast_unsigned() as usize) < n {
                                    let p = slive[tgt.cast_unsigned() as usize];
                                    cur_lo = cur_lo | p.lo;
                                    cur_hi = cur_hi | p.hi;
                                } else if tgt < 0i32 || (tgt.cast_unsigned() as usize) > n {
                                    cur_lo = track_lo;
                                    cur_hi = track_hi;
                                }
                            }
                        } else if w == 0x9100_03bfu32 || w == 0xd65f_03c0u32 {
                            cur_lo = 0u64;
                            cur_hi = 0u64;
                        } else if op6 == 0x35u32 && (w & 0xff9f_fc1fu32) == 0xd61f_0000u32 {
                            cur_lo = track_lo;
                            cur_hi = track_hi;
                        }
                        cur_lo = cur_lo & track_lo;
                        cur_hi = cur_hi & track_hi;
                    }
                    if is_target[si] {
                        let old_p = slive[si];
                        let nlo = old_p.lo | cur_lo;
                        let nhi = old_p.hi | cur_hi;
                        if nlo != old_p.lo || nhi != old_p.hi {
                            slive.update(si, |v| { *v = PeepSlive { lo: nlo, hi: nhi }; });
                            schanged = true;
                        }
                    }
                }
                if !schanged {
                    s_conv = true;
                    break;
                }
            }
        }
        if s_conv {
            let record_targets = !has_back_edge;
            let mut cur_lo: u64 = 0u64;
            let mut cur_hi: u64 = 0u64;
            let mut si: usize = n;
            while si > 0usize
                decreases si
            {
                si -= 1usize;
                if !deleted[si] {
                    let w = words[si];
                    let op6 = w >> 26u32;
                    let rn = (w >> 5u32) & 31u32;
                    if rn == 31u32 {
                        let hi10 = w >> 22u32;
                        if (hi10 & 0xffu32) == 0xe5u32 {
                            let sz = hi10 >> 8u32;
                            let imm12 = (w >> 10u32) & 0xfffu32;
                            let wi = ((imm12 << sz) >> 3u32) as usize;
                            if wi >= base_wi && wi < max_t {
                                let b = u32::truncate(wi - base_wi);
                                if b < 64u32 { cur_lo = cur_lo | (1u64 << b); } else { cur_hi = cur_hi | (1u64 << (b - 64u32)); }
                            }
                        } else if !has_reloc[si] && (hi10 & 0xffu32) == 0xe4u32 {
                            let sz = hi10 >> 8u32;
                            let imm12 = (w >> 10u32) & 0xfffu32;
                            let wi = ((imm12 << sz) >> 3u32) as usize;
                            if wi >= base_wi && wi < max_t && !cur_escaped[wi] {
                                let b = u32::truncate(wi - base_wi);
                                let is_live = if b < 64u32 { (cur_lo & (1u64 << b)) != 0u64 } else { (cur_hi & (1u64 << (b - 64u32))) != 0u64 };
                                if !is_live {
                                    deleted.update(si, |d| { *d = true; });
                                    changed = true;
                                } else if sz == 3u32 {
                                    if b < 64u32 { cur_lo = cur_lo & !(1u64 << b); } else { cur_hi = cur_hi & !(1u64 << (b - 64u32)); }
                                }
                            }
                        } else if hi10 == 0x2a5u32 {
                            let imm7 = (w >> 15u32) & 0x7fu32;
                            if (imm7 & 0x40u32) == 0u32 {
                                let wi = imm7 as usize;
                                if wi >= base_wi && wi < max_t {
                                    let b = u32::truncate(wi - base_wi);
                                    if b < 64u32 { cur_lo = cur_lo | (1u64 << b); } else { cur_hi = cur_hi | (1u64 << (b - 64u32)); }
                                }
                                if wi + 1usize >= base_wi && wi + 1usize < max_t {
                                    let b = u32::truncate(wi + 1usize - base_wi);
                                    if b < 64u32 { cur_lo = cur_lo | (1u64 << b); } else { cur_hi = cur_hi | (1u64 << (b - 64u32)); }
                                }
                            }
                        } else if hi10 == 0x2a4u32 {
                            let imm7 = (w >> 15u32) & 0x7fu32;
                            if (imm7 & 0x40u32) == 0u32 {
                                let wi = imm7 as usize;
                                if wi >= base_wi && wi < max_t {
                                    let b = u32::truncate(wi - base_wi);
                                    if b < 64u32 { cur_lo = cur_lo & !(1u64 << b); } else { cur_hi = cur_hi & !(1u64 << (b - 64u32)); }
                                }
                                if wi + 1usize >= base_wi && wi + 1usize < max_t {
                                    let b = u32::truncate(wi + 1usize - base_wi);
                                    if b < 64u32 { cur_lo = cur_lo & !(1u64 << b); } else { cur_hi = cur_hi & !(1u64 << (b - 64u32)); }
                                }
                            }
                        } else if w == 0xd65f_03c0u32 {
                            cur_lo = 0u64;
                            cur_hi = 0u64;
                        } else if (w & 0xff9f_fc1fu32) == 0xd61f_0000u32 {
                            cur_lo = track_lo;
                            cur_hi = track_hi;
                        } else if !has_reloc[si] && op6 == 0x05u32 {
                            let tgt = br_target[si];
                            if tgt >= 0i32 && (tgt.cast_unsigned() as usize) < n {
                                let p = slive[tgt.cast_unsigned() as usize];
                                cur_lo = p.lo;
                                cur_hi = p.hi;
                            } else if tgt >= 0i32 && (tgt.cast_unsigned() as usize) == n {
                                cur_lo = 0u64;
                                cur_hi = 0u64;
                            } else {
                                cur_lo = track_lo;
                                cur_hi = track_hi;
                            }
                        } else if !has_reloc[si]
                            && ((w & 0xff00_0010u32) == 0x5400_0000u32 || (w & 0x7e00_0000u32) == 0x3400_0000u32)
                        {
                            let tgt = br_target[si];
                            if tgt >= 0i32 && (tgt.cast_unsigned() as usize) < n {
                                let p = slive[tgt.cast_unsigned() as usize];
                                cur_lo = cur_lo | p.lo;
                                cur_hi = cur_hi | p.hi;
                            } else if tgt < 0i32 || (tgt.cast_unsigned() as usize) > n {
                                cur_lo = track_lo;
                                cur_hi = track_hi;
                            }
                        }
                    } else if op6 == 0x05u32 && !has_reloc[si] {
                        let tgt = br_target[si];
                        if tgt >= 0i32 && (tgt.cast_unsigned() as usize) < n {
                            let p = slive[tgt.cast_unsigned() as usize];
                            cur_lo = p.lo;
                            cur_hi = p.hi;
                        } else if tgt >= 0i32 && (tgt.cast_unsigned() as usize) == n {
                            cur_lo = 0u64;
                            cur_hi = 0u64;
                        } else {
                            cur_lo = track_lo;
                            cur_hi = track_hi;
                        }
                    } else if (op6 == 0x15u32 || (op6 & 0x1fu32) == 0x0du32) && !has_reloc[si] {
                        if (w & 0xff00_0010u32) == 0x5400_0000u32 || (w & 0x7e00_0000u32) == 0x3400_0000u32 {
                            let tgt = br_target[si];
                            if tgt >= 0i32 && (tgt.cast_unsigned() as usize) < n {
                                let p = slive[tgt.cast_unsigned() as usize];
                                cur_lo = cur_lo | p.lo;
                                cur_hi = cur_hi | p.hi;
                            } else if tgt < 0i32 || (tgt.cast_unsigned() as usize) > n {
                                cur_lo = track_lo;
                                cur_hi = track_hi;
                            }
                        }
                    } else if w == 0x9100_03bfu32 || w == 0xd65f_03c0u32 {
                        cur_lo = 0u64;
                        cur_hi = 0u64;
                    } else if op6 == 0x35u32 && (w & 0xff9f_fc1fu32) == 0xd61f_0000u32 {
                        cur_lo = track_lo;
                        cur_hi = track_hi;
                    }
                    cur_lo = cur_lo & track_lo;
                    cur_hi = cur_hi & track_hi;
                }
                if record_targets && is_target[si] {
                    if cur_lo != 0u64 || cur_hi != 0u64 {
                        slive.update(si, |v| { *v = PeepSlive { lo: cur_lo, hi: cur_hi }; });
                    }
                }
            }
        }
    }
    changed
}

/// Pass 2c + 2c2: Intra-BB backward DSE (overwritten stack stores & dead stores before epilogue)
/// plus `cset x9, cond; cbz/cbnz w9, T` -> `b.!cond / b.cond T` folding.
fn peephole_pass_2c(
    words: &mut Vec<u32>,
    deleted: &mut Vec<bool>,
    is_target: &[bool],
    has_reloc: &[bool],
    dse: &mut Vec<PeepDse>,
    dirty_dse: &mut Vec<usize>,
    ret_read: &mut Vec<bool>,
    dirty_ret: &mut Vec<usize>,
) -> bool with Alloc {
    let n = words.len();
    let slot_cap = dse.len();
    let mut changed = false;

    for di in 0usize..dirty_dse.len() {
        dse.update(dirty_dse[di], |v| { v.state = 0u8; });
    }
    dirty_dse.clear();
    for di in 0usize..dirty_ret.len() {
        ret_read.update(dirty_ret[di], |v| { *v = false; });
    }
    dirty_ret.clear();
    let mut dead_before_ret = false;

    let mut bi: usize = n;
    while bi > 0usize
        decreases bi
    {
        bi -= 1usize;
        if deleted[bi] {
            continue;
        }
        let w = words[bi];
        let hi10 = w >> 22u32;
        let rn = (w >> 5u32) & 31u32;
        if (hi10 & 0xffu32) == 0xe4u32 && !has_reloc[bi] {
            if rn == 31u32 {
                let sz = hi10 >> 8u32;
                let width: u8 = if sz == 3u32 { 8u8 } else if sz == 2u32 { 4u8 } else if sz == 1u32 { 2u8 } else { 1u8 };
                let imm12 = (w >> 10u32) & 0xfffu32;
                let bo = imm12 << sz;
                let wi = (bo >> 3u32) as usize;
                if bo >= OUT_AREA && wi < slot_cap {
                    let cur = dse[wi];
                    let is_dead = (dead_before_ret && !ret_read[wi])
                        || cur.state == 1u8
                        || (cur.state == 2u8 && cur.bo == bo && cur.w == width);
                    if is_dead {
                        deleted.update(bi, |d| { *d = true; });
                        changed = true;
                    } else {
                        if cur.state == 0u8 {
                            dirty_dse.push(wi);
                        }
                        let nd = if width == 8u8 {
                            PeepDse { state: 1u8, w: 8u8, bo }
                        } else {
                            PeepDse { state: 2u8, w: width, bo }
                        };
                        dse.update(wi, |v| { *v = nd; });
                    }
                }
            }
            continue;
        }
        if (hi10 & 0xffu32) == 0xe5u32 && !has_reloc[bi] {
            if rn == 31u32 {
                let sz = hi10 >> 8u32;
                let imm12 = (w >> 10u32) & 0xfffu32;
                let wi = ((imm12 << sz) >> 3u32) as usize;
                if wi < slot_cap {
                    if dse[wi].state != 0u8 {
                        dse.update(wi, |v| { v.state = 0u8; });
                    }
                    if dead_before_ret && !ret_read[wi] {
                        ret_read.update(wi, |v| { *v = true; });
                        dirty_ret.push(wi);
                    }
                }
            } else {
                dead_before_ret = false;
                if dirty_dse.len() > 0usize {
                    for di in 0usize..dirty_dse.len() {
                        dse.update(dirty_dse[di], |v| { v.state = 0u8; });
                    }
                    dirty_dse.clear();
                }
                if dirty_ret.len() > 0usize {
                    for di in 0usize..dirty_ret.len() {
                        ret_read.update(dirty_ret[di], |v| { *v = false; });
                    }
                    dirty_ret.clear();
                }
            }
            continue;
        }
        if w == 0x9100_03bfu32 || w == 0xd65f_03c0u32 || (w & 0xffe0_001fu32) == 0xd420_0000u32 {
            if dirty_dse.len() > 0usize {
                for di in 0usize..dirty_dse.len() {
                    dse.update(dirty_dse[di], |v| { v.state = 0u8; });
                }
                dirty_dse.clear();
            }
            if dirty_ret.len() > 0usize {
                for di in 0usize..dirty_ret.len() {
                    ret_read.update(dirty_ret[di], |v| { *v = false; });
                }
                dirty_ret.clear();
            }
            dead_before_ret = true;
            continue;
        }
        let op6 = w >> 26u32;
        let is_branch_or_call = has_reloc[bi]
            || op6 == 0x05u32
            || op6 == 0x25u32
            || (op6 == 0x15u32 && (w & 0xff00_0010u32) == 0x5400_0000u32)
            || ((op6 & 0x1fu32) == 0x0du32 && (w & 0x7e00_0000u32) == 0x3400_0000u32)
            || (op6 == 0x35u32 && (w & 0xff9f_fc1fu32) == 0xd61f_0000u32);
        let is_sp_addr = rn == 31u32 && (hi10 & 0x3feu32) == 0x244u32 && (w & 31u32) != 31u32;
        let is_non_sp_load = rn != 31u32
            && (((w & 0x3ba0_fc00u32) == 0x3820_6800u32 && ((w >> 22u32) & 1u32) == 1u32)
                || (hi10 & 0x1ffu32) == 0x0a5u32);
        if is_branch_or_call || is_sp_addr || is_non_sp_load {
            dead_before_ret = false;
            if dirty_dse.len() > 0usize {
                for di in 0usize..dirty_dse.len() {
                    dse.update(dirty_dse[di], |v| { v.state = 0u8; });
                }
                dirty_dse.clear();
            }
            if dirty_ret.len() > 0usize {
                for di in 0usize..dirty_ret.len() {
                    ret_read.update(dirty_ret[di], |v| { *v = false; });
                }
                dirty_ret.clear();
            }
            continue;
        }
        if hi10 == 0x2a5u32 && rn == 31u32 {
            let imm7 = (w >> 15u32) & 0x7fu32;
            if (imm7 & 0x40u32) == 0u32 {
                let wi = imm7 as usize;
                if wi < slot_cap {
                    if dse[wi].state != 0u8 {
                        dse.update(wi, |v| { v.state = 0u8; });
                    }
                    if dead_before_ret && !ret_read[wi] {
                        ret_read.update(wi, |v| { *v = true; });
                        dirty_ret.push(wi);
                    }
                }
                if wi + 1usize < slot_cap {
                    if dse[wi + 1usize].state != 0u8 {
                        dse.update(wi + 1usize, |v| { v.state = 0u8; });
                    }
                    if dead_before_ret && !ret_read[wi + 1usize] {
                        ret_read.update(wi + 1usize, |v| { *v = true; });
                        dirty_ret.push(wi + 1usize);
                    }
                }
            }
        }
    }

    // Pass 2c2: Fold `cset x9, cond; cbz/cbnz w9, T` -> `b.!cond / b.cond T`
    let mut prev_cset_i: usize = n;
    for i in 0usize..n {
        if is_target[i] {
            prev_cset_i = n;
        }
        if deleted[i] {
            continue;
        }
        if prev_cset_i < n && !is_target[i] && !has_reloc[i] {
            let cw = words[i];
            if ((cw >> 25u32) & 0x3fu32) == 0x1au32 && (cw & 31u32) == 9u32 {
                let pw = words[prev_cset_i];
                if (pw & 0xffff_0fe0u32) == 0x9a9f_07e0u32 && (pw & 31u32) == 9u32 {
                    let inv_c = (pw >> 12u32) & 0xfu32;
                    let is_cbnz = ((cw >> 24u32) & 1u32) != 0u32;
                    let b_cond_code = if is_cbnz { inv_c ^ 1u32 } else { inv_c };
                    let b_w = 0x5400_0000u32 | b_cond_code;
                    words.update(i, |slot| { *slot = b_w; });
                    deleted.update(prev_cset_i, |d| { *d = true; });
                    changed = true;
                    prev_cset_i = i;
                    continue;
                }
            }
        }
        prev_cset_i = i;
    }
    changed
}

/// Pass 2d: Exact cross-BB backward liveness (`x9..x17` + `promoted_leaf_mask` + `x19..x28`),
/// dead-def elimination, and destination-register folding.
fn peephole_pass_2d(
    words: &mut Vec<u32>,
    deleted: &mut Vec<bool>,
    is_target: &[bool],
    has_reloc: &[bool],
    in_jtab: &[bool],
    br_target: &[i32],
    targets: &[usize],
    has_back_edge: bool,
    promoted_leaf_mask: u32,
    live_in: &mut Vec<u32>,
) -> bool {
    let n = words.len();
    let mut any_changed = false;
    let all_tracked: u32 = 0x1ffb_fe00u32 | promoted_leaf_mask;
    let callee_only: u32 = 0x1ff8_0000u32;
    for ti in 0usize..targets.len() {
        let t = targets[ti];
        if live_in[t] != 0u32 {
            live_in.update(t, |v| { *v = 0u32; });
        }
    }
    let mut converged = !has_back_edge;
    if has_back_edge {
        for _lpass in 0usize..6usize {
            let mut changed = false;
            let mut live_s: u32 = 0u32;
            let mut di: usize = n;
            while di > 0usize
                decreases di
            {
                di -= 1usize;
                if !deleted[di] {
                    let w = words[di];
                    let op6 = w >> 26u32;
                    let hi10 = w >> 22u32;
                    if has_reloc[di] {
                        if op6 == 0x25u32 {
                            live_s = live_s & callee_only;
                        } else if ((w >> 24u32) & 0x9fu32) == 0x90u32 {
                            let rd = w & 31u32;
                            if rd < 31u32 { live_s = live_s & !(1u32 << rd); }
                        } else if ((w >> 23u32) & 0x7fu32) == 0x22u32 {
                            let rd = w & 31u32;
                            let rn = (w >> 5u32) & 31u32;
                            if rd < 31u32 { live_s = live_s & !(1u32 << rd); }
                            if rn < 31u32 { live_s = live_s | ((1u32 << rn) & all_tracked); }
                        } else {
                            live_s = all_tracked;
                        }
                    } else if (hi10 & 0xffu32) == 0xe5u32 {
                        let def_rd = w & 31u32;
                        let rn = (w >> 5u32) & 31u32;
                        if def_rd < 31u32 { live_s = live_s & !(1u32 << def_rd); }
                        if rn < 31u32 { live_s = live_s | ((1u32 << rn) & all_tracked); }
                    } else if (hi10 & 0xffu32) == 0xe4u32 {
                        let rt = w & 31u32;
                        let rn = (w >> 5u32) & 31u32;
                        if rt < 31u32 { live_s = live_s | ((1u32 << rt) & all_tracked); }
                        if rn < 31u32 { live_s = live_s | ((1u32 << rn) & all_tracked); }
                    } else if w == 0x9100_03bfu32 || w == 0xd65f_03c0u32 {
                        live_s = 0u32;
                    } else if op6 == 0x25u32 {
                        live_s = live_s & callee_only;
                    } else if op6 == 0x05u32 {
                        let tgt = br_target[di];
                        if tgt >= 0i32 && (tgt.cast_unsigned() as usize) < n {
                            live_s = live_in[tgt.cast_unsigned() as usize];
                        } else if tgt >= 0i32 && (tgt.cast_unsigned() as usize) == n {
                            live_s = 0u32;
                        } else {
                            live_s = all_tracked;
                        }
                    } else if op6 == 0x15u32 && (w & 0xff00_0010u32) == 0x5400_0000u32 {
                        let tgt = br_target[di];
                        if tgt >= 0i32 && (tgt.cast_unsigned() as usize) < n {
                            live_s = live_s | live_in[tgt.cast_unsigned() as usize];
                        } else if tgt < 0i32 || (tgt.cast_unsigned() as usize) > n {
                            live_s = all_tracked;
                        }
                    } else if (op6 & 0x1fu32) == 0x0du32 && (w & 0x7e00_0000u32) == 0x3400_0000u32 {
                        let rt = w & 31u32;
                        let tgt = br_target[di];
                        if tgt >= 0i32 && (tgt.cast_unsigned() as usize) < n {
                            live_s = live_s | live_in[tgt.cast_unsigned() as usize];
                        } else if tgt < 0i32 || (tgt.cast_unsigned() as usize) > n {
                            live_s = all_tracked;
                        }
                        if rt < 31u32 {
                            live_s = live_s | ((1u32 << rt) & all_tracked);
                        }
                    } else if op6 == 0x35u32 && (w & 0xffff_fc1fu32) == 0xd63f_0000u32 {
                        let rn = (w >> 5u32) & 31u32;
                        live_s = (live_s & callee_only) | (if rn < 31u32 { (1u32 << rn) & all_tracked } else { 0u32 });
                    } else if op6 == 0x35u32 && (w & 0xff9f_fc1fu32) == 0xd61f_0000u32 {
                        live_s = all_tracked;
                    } else if op6 == 0x35u32 && (w & 0xffe0_001fu32) == 0xd420_0000u32 {
                        live_s = 0u32;
                    } else {
                        let mut def_rd: u32 = 31u32;
                        let mut def_rd2: u32 = 31u32;
                        let mut read_m: u32 = 0u32;
                        let mut recognized = true;
                        let hi9_lo8 = (w >> 23u32) & 0xffu32;
                        let hi11_alu = (w >> 21u32) & 0xf1u32;
                        let p9 = hi10 & 0x1ffu32;
                        if (hi9_lo8 & 0x7fu32) == 0x22u32 || (hi9_lo8 & 0x7fu32) == 0x62u32 {
                            def_rd = w & 31u32;
                            let rn = (w >> 5u32) & 31u32;
                            if rn < 31u32 { read_m = 1u32 << rn; }
                        } else if hi11_alu == 0x50u32 {
                            def_rd = w & 31u32;
                            let rn = (w >> 5u32) & 31u32;
                            let rm = (w >> 16u32) & 31u32;
                            if rn < 31u32 { read_m = read_m | (1u32 << rn); }
                            if rm < 31u32 { read_m = read_m | (1u32 << rm); }
                        } else if hi9_lo8 == 0xa5u32 || hi9_lo8 == 0x25u32 || ((w >> 24u32) & 0x9fu32) == 0x10u32 {
                            def_rd = w & 31u32;
                        } else if hi9_lo8 == 0xe5u32 {
                            def_rd = w & 31u32;
                            if def_rd < 31u32 { read_m = 1u32 << def_rd; }
                        } else if (hi9_lo8 & 0x7fu32) == 0x26u32 || (w & 0x7fff_f800u32) == 0x5ac0_0000u32 {
                            def_rd = w & 31u32;
                            let rn = (w >> 5u32) & 31u32;
                            if rn < 31u32 { read_m = 1u32 << rn; }
                        } else if (w & 0xffff_0fe0u32) == 0x9a9f_07e0u32 {
                            def_rd = w & 31u32;
                        } else if p9 == 0x0a5u32 || p9 == 0x0a7u32 || p9 == 0x0a3u32 {
                            def_rd = w & 31u32;
                            def_rd2 = (w >> 10u32) & 31u32;
                            let rn = (w >> 5u32) & 31u32;
                            if rn < 31u32 { read_m = 1u32 << rn; }
                        } else if p9 == 0x0a4u32 || p9 == 0x0a6u32 || p9 == 0x0a2u32 {
                            let rt1 = w & 31u32;
                            let rt2 = (w >> 10u32) & 31u32;
                            let rn = (w >> 5u32) & 31u32;
                            if rt1 < 31u32 { read_m = read_m | (1u32 << rt1); }
                            if rt2 < 31u32 { read_m = read_m | (1u32 << rt2); }
                            if rn < 31u32 { read_m = read_m | (1u32 << rn); }
                        } else if (w & 0x3ba0_fc00u32) == 0x3820_6800u32 {
                            let rt = w & 31u32;
                            let rn = (w >> 5u32) & 31u32;
                            let rm = (w >> 16u32) & 31u32;
                            if ((w >> 22u32) & 1u32) == 1u32 {
                                def_rd = rt;
                            } else if rt < 31u32 {
                                read_m = read_m | (1u32 << rt);
                            }
                            if rn < 31u32 { read_m = read_m | (1u32 << rn); }
                            if rm < 31u32 { read_m = read_m | (1u32 << rm); }
                        } else if (w & 0x7fe0_0000u32) == 0x1b00_0000u32 {
                            def_rd = w & 31u32;
                            let rn = (w >> 5u32) & 31u32;
                            let ra = (w >> 10u32) & 31u32;
                            let rm = (w >> 16u32) & 31u32;
                            if rn < 31u32 { read_m = read_m | (1u32 << rn); }
                            if ra < 31u32 { read_m = read_m | (1u32 << ra); }
                            if rm < 31u32 { read_m = read_m | (1u32 << rm); }
                        } else if (w & 0x7fe0_cc00u32) == 0x1ac0_0800u32
                            || (w & 0x7fe0_f000u32) == 0x1ac0_2000u32
                            || (w & 0x7fe0_0c00u32) == 0x1a80_0000u32
                            || (w & 0xffe0_0000u32) == 0x1380_0000u32
                            || (w & 0xffe0_0000u32) == 0x93c0_0000u32
                        {
                            def_rd = w & 31u32;
                            let rn = (w >> 5u32) & 31u32;
                            let rm = (w >> 16u32) & 31u32;
                            if rn < 31u32 { read_m = read_m | (1u32 << rn); }
                            if rm < 31u32 { read_m = read_m | (1u32 << rm); }
                        } else {
                            recognized = false;
                        }
                        if !recognized {
                            live_s = all_tracked;
                        } else {
                            if def_rd < 31u32 && ((all_tracked & (1u32 << def_rd)) != 0u32) {
                                live_s = live_s & !(1u32 << def_rd);
                            }
                            if def_rd2 < 31u32 && ((all_tracked & (1u32 << def_rd2)) != 0u32) {
                                live_s = live_s & !(1u32 << def_rd2);
                            }
                            live_s = live_s | (read_m & all_tracked);
                        }
                    }
                }
                if is_target[di] {
                    let old_l = live_in[di];
                    let new_l = old_l | live_s;
                    if new_l != old_l {
                        live_in.update(di, |v| { *v = new_l; });
                        changed = true;
                    }
                }
            }
            if !changed {
                converged = true;
                break;
            }
        }
    }

    // Converged deletion & destination-fold pass using exact `live_in` (single-pass when `!has_back_edge`)
    let record_targets = !has_back_edge;
    let mut live_s: u32 = if converged { 0u32 } else { all_tracked };
    let mut next_i: usize = n;
    let mut live_after_next: u32 = 0u32;
    let mut di: usize = n;
    while di > 0usize
        decreases di
    {
        di -= 1usize;
        if deleted[di] {
            if is_target[di] {
                next_i = n;
                if record_targets && live_s != 0u32 {
                    live_in.update(di, |v| { *v = live_s; });
                }
            }
            continue;
        }
        let cur_next_i = next_i;
        let cur_live_after_next = live_after_next;
        let live_after_di = live_s;
        let w = words[di];
        let op6 = w >> 26u32;
        let hi10 = w >> 22u32;
        let mut handled_ctrl = true;
        if has_reloc[di] {
            if op6 == 0x25u32 {
                live_s = live_s & callee_only;
            } else if ((w >> 24u32) & 0x9fu32) == 0x90u32 {
                let rd = w & 31u32;
                if rd < 31u32 { live_s = live_s & !(1u32 << rd); }
            } else if ((w >> 23u32) & 0x7fu32) == 0x22u32 {
                let rd = w & 31u32;
                let rn = (w >> 5u32) & 31u32;
                if rd < 31u32 { live_s = live_s & !(1u32 << rd); }
                if rn < 31u32 { live_s = live_s | ((1u32 << rn) & all_tracked); }
            } else {
                live_s = all_tracked;
            }
            next_i = if is_target[di] { n } else { di };
            live_after_next = live_after_di;
        } else if w == 0x9100_03bfu32 || w == 0xd65f_03c0u32 {
            live_s = 0u32;
            next_i = n;
        } else if op6 == 0x25u32 {
            live_s = live_s & callee_only;
            next_i = n;
        } else if op6 == 0x05u32 {
            let tgt = br_target[di];
            if converged && tgt >= 0i32 && (tgt.cast_unsigned() as usize) < n {
                live_s = live_in[tgt.cast_unsigned() as usize];
            } else if converged && tgt >= 0i32 && (tgt.cast_unsigned() as usize) == n {
                live_s = 0u32;
            } else {
                live_s = all_tracked;
            }
            next_i = n;
        } else if op6 == 0x15u32 && (w & 0xff00_0010u32) == 0x5400_0000u32 {
            let tgt = br_target[di];
            if converged && tgt >= 0i32 && (tgt.cast_unsigned() as usize) < n {
                live_s = live_s | live_in[tgt.cast_unsigned() as usize];
            } else if !converged || tgt < 0i32 || (tgt.cast_unsigned() as usize) > n {
                live_s = all_tracked;
            }
            next_i = n;
        } else if (op6 & 0x1fu32) == 0x0du32 && (w & 0x7e00_0000u32) == 0x3400_0000u32 {
            let rt = w & 31u32;
            let tgt = br_target[di];
            if converged && tgt >= 0i32 && (tgt.cast_unsigned() as usize) < n {
                live_s = live_s | live_in[tgt.cast_unsigned() as usize];
            } else if !converged || tgt < 0i32 || (tgt.cast_unsigned() as usize) > n {
                live_s = all_tracked;
            }
            if rt < 31u32 {
                live_s = live_s | ((1u32 << rt) & all_tracked);
            }
            next_i = n;
        } else if op6 == 0x35u32 && (w & 0xffff_fc1fu32) == 0xd63f_0000u32 {
            let rn = (w >> 5u32) & 31u32;
            live_s = (live_s & callee_only) | (if rn < 31u32 { (1u32 << rn) & all_tracked } else { 0u32 });
            next_i = n;
        } else if op6 == 0x35u32 && (w & 0xffe0_001fu32) == 0xd420_0000u32 {
            live_s = 0u32;
            next_i = n;
        } else if op6 == 0x35u32 && (w & 0xff9f_fc1fu32) == 0xd61f_0000u32 {
            live_s = all_tracked;
            next_i = n;
        } else {
            handled_ctrl = false;
        }

        if !handled_ctrl {
            let mut pure_def = false;
            let mut can_fold = false;
            let mut z32_def = false;
            let mut def_rd: u32 = 31u32;
            let mut def_rd2: u32 = 31u32;
            let mut read_m: u32 = 0u32;
            let mut recognized = true;
            let hi9_lo8 = (w >> 23u32) & 0xffu32;
            let hi11_alu = (w >> 21u32) & 0xf1u32;
            let p9 = hi10 & 0x1ffu32;

            if (hi10 & 0xffu32) == 0xe5u32 {
                def_rd = w & 31u32;
                let rn = (w >> 5u32) & 31u32;
                if rn < 31u32 { read_m = 1u32 << rn; }
                pure_def = rn == 31u32 && def_rd != 31u32;
                can_fold = def_rd != 31u32;
                z32_def = hi10 != 0x3e5u32;
            } else if (hi10 & 0xffu32) == 0xe4u32 {
                let rt = w & 31u32;
                let rn = (w >> 5u32) & 31u32;
                if rt < 31u32 { read_m = read_m | (1u32 << rt); }
                if rn < 31u32 { read_m = read_m | (1u32 << rn); }
            } else if (hi9_lo8 & 0x7fu32) == 0x22u32 {
                def_rd = w & 31u32;
                let rn = (w >> 5u32) & 31u32;
                if rn < 31u32 { read_m = 1u32 << rn; }
                pure_def = def_rd != 31u32;
                can_fold = def_rd != 31u32;
                z32_def = (w >> 31u32) == 0u32;
            } else if hi11_alu == 0x50u32 {
                if (w & 0xffe0_ffe0u32) == 0xaa00_03e0u32 || (w & 0xffe0_ffe0u32) == 0x2a00_03e0u32 {
                    def_rd = w & 31u32;
                    let rm = (w >> 16u32) & 31u32;
                    if rm < 31u32 { read_m = 1u32 << rm; }
                    pure_def = true;
                    can_fold = true;
                    z32_def = (w >> 31u32) == 0u32;
                } else {
                    let sets_flags = ((w >> 29u32) & 1u32) != 0u32 && (((w >> 24u32) & 1u32) != 0u32 || ((w >> 29u32) & 3u32) == 3u32);
                    def_rd = w & 31u32;
                    let rn = (w >> 5u32) & 31u32;
                    let rm = (w >> 16u32) & 31u32;
                    if rn < 31u32 { read_m = read_m | (1u32 << rn); }
                    if rm < 31u32 { read_m = read_m | (1u32 << rm); }
                    pure_def = !sets_flags && def_rd != 31u32;
                    can_fold = pure_def;
                    z32_def = (w >> 31u32) == 0u32;
                }
            } else if hi9_lo8 == 0xa5u32 || hi9_lo8 == 0x25u32 {
                def_rd = w & 31u32;
                pure_def = true;
                can_fold = true;
                z32_def = (w >> 21u32) == 0x694u32 || (w >> 31u32) == 0u32;
            } else if (hi9_lo8 & 0x7fu32) == 0x62u32 {
                def_rd = w & 31u32;
                let rn = (w >> 5u32) & 31u32;
                if rn < 31u32 { read_m = 1u32 << rn; }
            } else if hi9_lo8 == 0xe5u32 {
                def_rd = w & 31u32;
                if def_rd < 31u32 { read_m = 1u32 << def_rd; }
                pure_def = true;
            } else if (hi9_lo8 & 0x7fu32) == 0x26u32 || (w & 0x7fff_f800u32) == 0x5ac0_0000u32 {
                def_rd = w & 31u32;
                let rn = (w >> 5u32) & 31u32;
                if rn < 31u32 { read_m = 1u32 << rn; }
                pure_def = def_rd != 31u32;
                can_fold = pure_def;
                z32_def = (w >> 31u32) == 0u32;
            } else if (w & 0xffff_0fe0u32) == 0x9a9f_07e0u32 {
                def_rd = w & 31u32;
                pure_def = def_rd != 31u32;
                can_fold = pure_def;
                z32_def = true;
            } else if p9 == 0x0a5u32 || p9 == 0x0a7u32 || p9 == 0x0a3u32 {
                def_rd = w & 31u32;
                def_rd2 = (w >> 10u32) & 31u32;
                let rn = (w >> 5u32) & 31u32;
                if rn < 31u32 { read_m = 1u32 << rn; }
            } else if p9 == 0x0a4u32 || p9 == 0x0a6u32 || p9 == 0x0a2u32 {
                let rt1 = w & 31u32;
                let rt2 = (w >> 10u32) & 31u32;
                let rn = (w >> 5u32) & 31u32;
                if rt1 < 31u32 { read_m = read_m | (1u32 << rt1); }
                if rt2 < 31u32 { read_m = read_m | (1u32 << rt2); }
                if rn < 31u32 { read_m = read_m | (1u32 << rn); }
            } else if (w & 0x3ba0_fc00u32) == 0x3820_6800u32 {
                let rt = w & 31u32;
                let rn = (w >> 5u32) & 31u32;
                let rm = (w >> 16u32) & 31u32;
                if ((w >> 22u32) & 1u32) == 1u32 {
                    def_rd = rt;
                    can_fold = def_rd != 31u32;
                    z32_def = (w >> 30u32) != 3u32;
                } else if rt < 31u32 {
                    read_m = read_m | (1u32 << rt);
                }
                if rn < 31u32 { read_m = read_m | (1u32 << rn); }
                if rm < 31u32 { read_m = read_m | (1u32 << rm); }
            } else if (w & 0x7fe0_0000u32) == 0x1b00_0000u32 {
                def_rd = w & 31u32;
                let rn = (w >> 5u32) & 31u32;
                let ra = (w >> 10u32) & 31u32;
                let rm = (w >> 16u32) & 31u32;
                if rn < 31u32 { read_m = read_m | (1u32 << rn); }
                if ra < 31u32 { read_m = read_m | (1u32 << ra); }
                if rm < 31u32 { read_m = read_m | (1u32 << rm); }
                pure_def = def_rd != 31u32;
                can_fold = pure_def;
                z32_def = (w >> 31u32) == 0u32;
            } else if (w & 0x7fe0_cc00u32) == 0x1ac0_0800u32
                || (w & 0x7fe0_f000u32) == 0x1ac0_2000u32
                || (w & 0x7fe0_0c00u32) == 0x1a80_0000u32
                || (w & 0xffe0_0000u32) == 0x1380_0000u32
                || (w & 0xffe0_0000u32) == 0x93c0_0000u32
            {
                def_rd = w & 31u32;
                let rn = (w >> 5u32) & 31u32;
                let rm = (w >> 16u32) & 31u32;
                if rn < 31u32 { read_m = read_m | (1u32 << rn); }
                if rm < 31u32 { read_m = read_m | (1u32 << rm); }
                pure_def = def_rd != 31u32;
                can_fold = pure_def;
                z32_def = (w >> 31u32) == 0u32;
            } else if ((w >> 24u32) & 0x9fu32) == 0x10u32 {
                def_rd = w & 31u32;
                pure_def = !in_jtab[di];
            } else {
                recognized = false;
            }

            if !recognized {
                live_s = all_tracked;
                next_i = n;
            } else if pure_def
                && !in_jtab[di]
                && def_rd < 31u32
                && ((all_tracked & (1u32 << def_rd)) != 0u32)
                && (live_s & (1u32 << def_rd)) == 0u32
            {
                deleted.update(di, |d| { *d = true; });
                any_changed = true;
                if is_target[di] {
                    next_i = n;
                }
            } else {
                let mut did_fold = false;
                if can_fold
                    && !in_jtab[di]
                    && def_rd < 31u32
                    && ((all_tracked & (1u32 << def_rd)) != 0u32)
                    && cur_next_i < n
                    && !deleted[cur_next_i]
                    && !is_target[cur_next_i]
                    && !has_reloc[cur_next_i]
                    && !in_jtab[cur_next_i]
                    && (cur_live_after_next & (1u32 << def_rd)) == 0u32
                {
                    let nw = words[cur_next_i];
                    let is_mov64 = (nw & 0xffe0_ffe0u32) == 0xaa00_03e0u32;
                    let is_mov32 = (nw & 0xffe0_ffe0u32) == 0x2a00_03e0u32;
                    if is_mov64 || (is_mov32 && z32_def) {
                        let m_rd = nw & 31u32;
                        let m_rm = (nw >> 16u32) & 31u32;
                        if m_rm == def_rd && m_rd < 31u32 {
                            let folded_w = (w & 0xffff_ffe0u32) | m_rd;
                            words.update(di, |s| { *s = folded_w; });
                            deleted.update(cur_next_i, |d| { *d = true; });
                            any_changed = true;
                            live_s = cur_live_after_next;
                            if (all_tracked & (1u32 << m_rd)) != 0u32 {
                                live_s = live_s & !(1u32 << m_rd);
                            }
                            live_s = live_s | (read_m & all_tracked);
                            next_i = if is_target[di] { n } else { di };
                            live_after_next = cur_live_after_next;
                            did_fold = true;
                        }
                    } else if def_rd != 9u32
                        && (((nw & 0xffe0_001fu32) == 0x1380_0009u32 && z32_def)
                            || (nw & 0xffe0_001fu32) == 0x93c0_0009u32)
                    {
                        let r_rn = (nw >> 5u32) & 31u32;
                        let r_rm = (nw >> 16u32) & 31u32;
                        if r_rn == def_rd && r_rm == def_rd {
                            let fw = (w & 0xffff_ffe0u32) | 9u32;
                            let fnw = (nw & 0xffe0_fc1fu32) | (9u32 << 16u32) | (9u32 << 5u32);
                            words.update(di, |s| { *s = fw; });
                            words.update(cur_next_i, |s| { *s = fnw; });
                            any_changed = true;
                            live_s = (cur_live_after_next & !(1u32 << 9u32)) | (read_m & all_tracked);
                            next_i = if is_target[di] { n } else { di };
                            live_after_next = live_after_di;
                            did_fold = true;
                        }
                    }
                }
                if !did_fold {
                    if def_rd < 31u32 && ((all_tracked & (1u32 << def_rd)) != 0u32) {
                        live_s = live_s & !(1u32 << def_rd);
                    }
                    if def_rd2 < 31u32 && ((all_tracked & (1u32 << def_rd2)) != 0u32) {
                        live_s = live_s & !(1u32 << def_rd2);
                    }
                    live_s = live_s | (read_m & all_tracked);
                    next_i = if is_target[di] { n } else { di };
                    live_after_next = live_after_di;
                }
            }
        }
        if record_targets && is_target[di] && live_s != 0u32 {
            live_in.update(di, |v| { *v = live_s; });
        }
    }
    any_changed
}

#[derive(Copy, Clone)]
struct PeepPromoSlot {
    pub w: u8,
    pub cnt: u32,
    pub lo: u32,
    pub hi: u32,
}

/// Pass 2e: Promote hottest non-escaped uniform-width stack locals into leaf/callee-saved registers.
fn peephole_pass_2e(
    words: &mut Vec<u32>,
    deleted: &mut Vec<bool>,
    has_reloc: &[bool],
    br_target: &[i32],
    cur_escaped: &[bool],
    relocs_len: usize,
    has_back_edge: bool,
    is_topup: bool,
    promoted_pairs_in: u32,
    promoted_leaf_mask_in: u32,
) -> (bool, usize, u32, u32) with Alloc {
    let n = words.len();
    let max_esc_words = cur_escaped.len();
    let lim_w: usize = if max_esc_words < 512usize { max_esc_words } else { 512usize };
    let base_wi: usize = (OUT_AREA / 8u32) as usize;
    let mut promoted_pairs = promoted_pairs_in;
    let mut promoted_leaf_mask = promoted_leaf_mask_in;
    if lim_w <= base_wi {
        return (false, 0usize, promoted_pairs, promoted_leaf_mask);
    }

    let mut loop_delta: Vec<i32> = Vec::new();
    let mut back_lo: Vec<u32> = Vec::new();
    let mut back_hi: Vec<u32> = Vec::new();
    if has_back_edge {
        loop_delta = Vec::with_capacity(n + 1usize);
        for _ in 0usize..(n + 1usize) {
            loop_delta.push(0i32);
        }
        for j in 0usize..n {
            if !deleted[j] && !has_reloc[j] && br_target[j] >= 0i32 {
                let tu = br_target[j].cast_unsigned() as usize;
                if tu <= j {
                    loop_delta.update(tu, |d| { *d += 1i32; });
                    loop_delta.update(j + 1usize, |d| { *d -= 1i32; });
                    back_lo.push(u32::truncate(tu));
                    back_hi.push(u32::truncate(j));
                }
            }
        }
    }
    let mut ps: Vec<PeepPromoSlot> = Vec::with_capacity(lim_w);
    let init_ps = PeepPromoSlot { w: 0u8, cnt: 0u32, lo: u32::truncate(n), hi: 0u32 };
    for _ in 0usize..lim_w {
        ps.push(init_ps);
    }
    let mut loop_depth: i32 = 0i32;
    let has_ld = loop_delta.len() > 0usize;
    for i in 0usize..n {
        if has_ld {
            loop_depth += loop_delta[i];
        }
        if deleted[i] { continue; }
        let w = words[i];
        if ((w >> 5u32) & 31u32) != 31u32 {
            continue;
        }
        let hi10 = w >> 22u32;
        if (hi10 & 0xfeu32) == 0xe4u32 {
            let iu = u32::truncate(i);
            let weight: u32 = if loop_depth > 0i32 { 8u32 } else { 1u32 };
            let sz = hi10 >> 8u32;
            if sz == 3u32 {
                let wi = ((w >> 10u32) & 0xfffu32) as usize;
                if wi >= base_wi && wi < lim_w {
                    let mut s = ps[wi];
                    if s.w == 0u8 { s.w = 8u8; } else if s.w != 8u8 { s.w = 255u8; }
                    s.cnt += weight;
                    if iu < s.lo { s.lo = iu; }
                    if iu > s.hi { s.hi = iu; }
                    ps.update(wi, |v| { *v = s; });
                }
            } else if sz == 2u32 {
                let bo = ((w >> 10u32) & 0xfffu32) * 4u32;
                let wi = (bo / 8u32) as usize;
                if wi >= base_wi && wi < lim_w {
                    let mut s = ps[wi];
                    if (bo & 7u32) != 0u32 { s.w = 255u8; }
                    else if s.w == 0u8 { s.w = 4u8; }
                    else if s.w != 4u8 { s.w = 255u8; }
                    s.cnt += weight;
                    if iu < s.lo { s.lo = iu; }
                    if iu > s.hi { s.hi = iu; }
                    ps.update(wi, |v| { *v = s; });
                }
            } else if sz == 1u32 {
                let wi = ((((w >> 10u32) & 0xfffu32) * 2u32) / 8u32) as usize;
                if wi >= base_wi && wi < lim_w && ps[wi].w != 255u8 {
                    ps.update(wi, |v| { v.w = 255u8; });
                }
            } else {
                let bo = (w >> 10u32) & 0xfffu32;
                let wi = (bo / 8u32) as usize;
                if wi >= base_wi && wi < lim_w {
                    let mut s = ps[wi];
                    if (bo & 7u32) != 0u32 { s.w = 255u8; }
                    else if s.w == 0u8 { s.w = 1u8; }
                    else if s.w != 1u8 { s.w = 255u8; }
                    s.cnt += weight;
                    if iu < s.lo { s.lo = iu; }
                    if iu > s.hi { s.hi = iu; }
                    ps.update(wi, |v| { *v = s; });
                }
            }
        } else if hi10 == 0x2a5u32 || hi10 == 0x2a4u32 {
            let imm7 = (w >> 15u32) & 0x7fu32;
            if (imm7 & 0x40u32) == 0u32 {
                let wi = imm7 as usize;
                if wi < lim_w && ps[wi].w != 255u8 { ps.update(wi, |v| { v.w = 255u8; }); }
                if wi + 1usize < lim_w && ps[wi + 1usize].w != 255u8 { ps.update(wi + 1usize, |v| { v.w = 255u8; }); }
            }
        }
    }

    // Collect compact eligible candidate slots so coloring & loop extension run in O(cands) instead of O(lim_w)
    let mut cands: Vec<usize> = Vec::with_capacity(32usize);
    for wi in base_wi..lim_w {
        let s = ps[wi];
        if !cur_escaped[wi] && s.cnt > 0u32 && (s.w == 8u8 || s.w == 4u8 || s.w == 1u8) {
            cands.push(wi);
        }
    }
    if cands.len() == 0usize {
        return (false, 0usize, promoted_pairs, promoted_leaf_mask);
    }

    if back_lo.len() > 0usize {
        for _pass in 0u32..4u32 {
            let mut any_ext = false;
            for ci in 0usize..cands.len() {
                let wi = cands[ci];
                let s = ps[wi];
                let mut lo = s.lo;
                let mut hi = s.hi;
                for bi in 0usize..back_lo.len() {
                    let blo = back_lo[bi];
                    let bhi = back_hi[bi];
                    if lo <= bhi && hi >= blo {
                        if blo < lo { lo = blo; any_ext = true; }
                        if bhi > hi { hi = bhi; any_ext = true; }
                    }
                }
                if lo != s.lo || hi != s.hi {
                    let ns = PeepPromoSlot { w: s.w, cnt: s.cnt, lo, hi };
                    ps.update(wi, |v| { *v = ns; });
                }
            }
            if !any_ext { break; }
        }
    }
    let mut is_leaf_fn = relocs_len == 0usize;
    let mut used_low_mask: u32 = 0u32;
    let mut used_hi_mask: u32 = 0u32;
    if is_leaf_fn || is_topup {
        for i in 0usize..n {
            if deleted[i] { continue; }
            let w = words[i];
            let op6 = w >> 26u32;
            if op6 == 0x25u32 || (w & 0xffff_fc1fu32) == 0xd63f_0000u32 {
                is_leaf_fn = false;
                if !is_topup {
                    break;
                }
            }
            let hi10 = w >> 22u32;
            let mut u0: u32 = 31u32;
            let mut u1: u32 = 31u32;
            let mut u2: u32 = 31u32;
            let mut u3: u32 = 31u32;
            if (hi10 & 0xfeu32) == 0xe4u32 {
                u0 = w & 31u32;
                u1 = (w >> 5u32) & 31u32;
            } else if op6 == 0x05u32 || op6 == 0x25u32 || (w & 0xff00_0010u32) == 0x5400_0000u32 || w == 0x9100_03bfu32 || w == 0xd65f_03c0u32 || (w & 0xffe0_001fu32) == 0xd420_0000u32 {
                // no GP reg operand
            } else if (w & 0x7e00_0000u32) == 0x3400_0000u32
                || (w & 0x7f80_0000u32) == 0x1280_0000u32
                || (w & 0x7f80_0000u32) == 0x5280_0000u32
                || (w & 0x7f80_0000u32) == 0x7280_0000u32
                || (w & 0x9f00_0000u32) == 0x9000_0000u32
                || (w & 0x9f00_0000u32) == 0x1000_0000u32
                || (w & 0xffff_0fe0u32) == 0x9a9f_07e0u32
            {
                u0 = w & 31u32;
            } else if (w & 0xff9f_fc1fu32) == 0xd61f_0000u32 {
                u1 = (w >> 5u32) & 31u32;
            } else if (w & 0x3f80_0000u32) == 0x1100_0000u32
                || (w & 0x3f80_0000u32) == 0x3100_0000u32
                || (w & 0x3f80_0000u32) == 0x1300_0000u32
                || (w & 0x7fff_f800u32) == 0x5ac0_0000u32
            {
                u0 = w & 31u32;
                u1 = (w >> 5u32) & 31u32;
            } else if (w & 0x1f20_0000u32) == 0x0b00_0000u32
                || (w & 0x1f20_0000u32) == 0x0a00_0000u32
                || (w & 0x7fe0_cc00u32) == 0x1ac0_0800u32
                || (w & 0x7fe0_f000u32) == 0x1ac0_2000u32
                || (w & 0x7fe0_0c00u32) == 0x1a80_0000u32
                || (w & 0xffe0_0000u32) == 0x1380_0000u32
                || (w & 0xffe0_0000u32) == 0x93c0_0000u32
                || (w & 0x3ba0_fc00u32) == 0x3820_6800u32
            {
                u0 = w & 31u32;
                u1 = (w >> 5u32) & 31u32;
                u2 = (w >> 16u32) & 31u32;
            } else if (w & 0x7fe0_0000u32) == 0x1b00_0000u32 {
                u0 = w & 31u32;
                u1 = (w >> 5u32) & 31u32;
                u2 = (w >> 16u32) & 31u32;
                u3 = (w >> 10u32) & 31u32;
            } else if (w & 0x3a00_0000u32) == 0x2800_0000u32 {
                u0 = w & 31u32;
                u1 = (w >> 5u32) & 31u32;
                u3 = (w >> 10u32) & 31u32;
            } else {
                used_low_mask = 0x3ffffu32;
                used_hi_mask = 0x3ffu32;
            }
            if u0 < 18u32 { used_low_mask = used_low_mask | (1u32 << u0); } else if u0 >= 19u32 && u0 <= 28u32 { used_hi_mask = used_hi_mask | (1u32 << (u0 - 19u32)); }
            if u1 < 18u32 { used_low_mask = used_low_mask | (1u32 << u1); } else if u1 >= 19u32 && u1 <= 28u32 { used_hi_mask = used_hi_mask | (1u32 << (u1 - 19u32)); }
            if u2 < 18u32 { used_low_mask = used_low_mask | (1u32 << u2); } else if u2 >= 19u32 && u2 <= 28u32 { used_hi_mask = used_hi_mask | (1u32 << (u2 - 19u32)); }
            if u3 < 18u32 { used_low_mask = used_low_mask | (1u32 << u3); } else if u3 >= 19u32 && u3 <= 28u32 { used_hi_mask = used_hi_mask | (1u32 << (u3 - 19u32)); }
        }
    }
    let mut reg_pool: Vec<u32> = Vec::with_capacity(24usize);
    if is_leaf_fn {
        let leaf_cands: [u32; 13] = [17u32, 16u32, 15u32, 14u32, 13u32, 12u32, 8u32, 7u32, 6u32, 5u32, 4u32, 3u32, 2u32];
        for ci in 0usize..13usize {
            let cr = leaf_cands[ci];
            if (used_low_mask & (1u32 << cr)) == 0u32 {
                reg_pool.push(cr);
            }
        }
    }
    if !is_topup {
        for cr in 19u32..29u32 {
            reg_pool.push(cr);
        }
    } else if !is_leaf_fn {
        for cr in 19u32..29u32 {
            if (used_hi_mask & (1u32 << (cr - 19u32))) == 0u32 {
                reg_pool.push(cr);
            }
        }
    }
    if reg_pool.len() == 0usize {
        return (false, 0usize, promoted_pairs, promoted_leaf_mask);
    }

    let mut slot_to_reg: Vec<u32> = Vec::with_capacity(lim_w);
    for _ in 0usize..lim_w {
        slot_to_reg.push(0u32);
    }
    let has_call_or_loop = !is_leaf_fn || back_lo.len() > 0usize;
    let mut promoted_cnt: usize = 0usize;
    let mut callee_used_mask: u32 = 0u32;
    let mut callee_used_cnt: u32 = 0u32;
    let mut iv_reg: Vec<u32> = Vec::with_capacity(64usize);
    let mut iv_lo: Vec<u32> = Vec::with_capacity(64usize);
    let mut iv_hi: Vec<u32> = Vec::with_capacity(64usize);
    let n_cands = cands.len();
    let mut cand_done: Vec<bool> = Vec::with_capacity(n_cands);
    for _ in 0usize..n_cands {
        cand_done.push(false);
    }
    let max_assign: usize = if n_cands < 64usize { n_cands } else { 64usize };
    for _k in 0usize..max_assign {
        let mut best_ci: usize = n_cands;
        let mut best_wi: usize = lim_w;
        let mut best_cnt: u32 = 0u32;
        for ci in 0usize..n_cands {
            if !cand_done[ci] {
                let wi = cands[ci];
                let cnt = ps[wi].cnt;
                if cnt > best_cnt {
                    best_cnt = cnt;
                    best_wi = wi;
                    best_ci = ci;
                }
            }
        }
        if best_ci >= n_cands {
            break;
        }
        cand_done.update(best_ci, |b| { *b = true; });
        let slo = ps[best_wi].lo;
        let shi = ps[best_wi].hi;
        let mut chosen_reg: u32 = 0u32;
        for rpi in 0usize..reg_pool.len() {
            let cand = reg_pool[rpi];
            let is_free_reg = cand < 18u32
                || (cand >= 19u32 && cand <= 28u32 && (callee_used_mask & (1u32 << (cand - 19u32))) != 0u32);
            if !is_free_reg {
                let min_c: u32 = if is_topup {
                    7u32
                } else if has_call_or_loop || (callee_used_cnt & 1u32) == 1u32 {
                    1u32
                } else {
                    2u32
                };
                if best_cnt <= min_c {
                    continue;
                }
            }
            let mut conflict = false;
            for ii in 0usize..iv_reg.len() {
                if iv_reg[ii] == cand && slo <= iv_hi[ii] && shi >= iv_lo[ii] {
                    conflict = true;
                    break;
                }
            }
            if !conflict {
                chosen_reg = cand;
                break;
            }
        }
        if chosen_reg == 0u32 {
            continue;
        }
        slot_to_reg.update(best_wi, |r| { *r = chosen_reg; });
        iv_reg.push(chosen_reg);
        iv_lo.push(slo);
        iv_hi.push(shi);
        promoted_cnt += 1usize;
        if chosen_reg >= 19u32 && chosen_reg <= 28u32 {
            let bit = 1u32 << (chosen_reg - 19u32);
            if (callee_used_mask & bit) == 0u32 {
                callee_used_mask = callee_used_mask | bit;
                callee_used_cnt += 1u32;
            }
        } else if chosen_reg < 18u32 {
            promoted_leaf_mask = promoted_leaf_mask | (1u32 << chosen_reg);
        }
    }
    if promoted_cnt > 0usize {
        if !is_topup {
            promoted_pairs = (callee_used_cnt + 1u32) / 2u32;
        } else if callee_used_cnt > 0u32 {
            promoted_pairs = 5u32;
        }
        for i in 0usize..n {
            if deleted[i] || has_reloc[i] { continue; }
            let w = words[i];
            if ((w >> 5u32) & 31u32) != 31u32 {
                continue;
            }
            let hi10 = w >> 22u32;
            if hi10 == 0x3e4u32 {
                let wi = ((w >> 10u32) & 0xfffu32) as usize;
                if wi < lim_w && slot_to_reg[wi] != 0u32 {
                    let reg = slot_to_reg[wi];
                    let rt = w & 31u32;
                    let nw = if rt == 31u32 { 0xd280_0000u32 | reg } else { 0xaa00_03e0u32 | (rt << 16u32) | reg };
                    words.update(i, |s| { *s = nw; });
                }
            } else if hi10 == 0x3e5u32 {
                let wi = ((w >> 10u32) & 0xfffu32) as usize;
                if wi < lim_w && slot_to_reg[wi] != 0u32 {
                    let reg = slot_to_reg[wi];
                    let rd = w & 31u32;
                    if rd == 31u32 { deleted.update(i, |d| { *d = true; }); }
                    else { words.update(i, |s| { *s = 0xaa00_03e0u32 | (reg << 16u32) | rd; }); }
                }
            } else if hi10 == 0x2e4u32 {
                let bo = ((w >> 10u32) & 0xfffu32) * 4u32;
                let wi = (bo / 8u32) as usize;
                if (bo & 7u32) == 0u32 && wi < lim_w && slot_to_reg[wi] != 0u32 {
                    let reg = slot_to_reg[wi];
                    let rt = w & 31u32;
                    let nw = if rt == 31u32 { 0xd280_0000u32 | reg } else { 0x2a00_03e0u32 | (rt << 16u32) | reg };
                    words.update(i, |s| { *s = nw; });
                }
            } else if hi10 == 0x2e5u32 {
                let bo = ((w >> 10u32) & 0xfffu32) * 4u32;
                let wi = (bo / 8u32) as usize;
                if (bo & 7u32) == 0u32 && wi < lim_w && slot_to_reg[wi] != 0u32 {
                    let reg = slot_to_reg[wi];
                    let rd = w & 31u32;
                    if rd == 31u32 { deleted.update(i, |d| { *d = true; }); }
                    else { words.update(i, |s| { *s = 0xaa00_03e0u32 | (reg << 16u32) | rd; }); }
                }
            } else if hi10 == 0x0e4u32 {
                let bo = (w >> 10u32) & 0xfffu32;
                let wi = (bo / 8u32) as usize;
                if (bo & 7u32) == 0u32 && wi < lim_w && slot_to_reg[wi] != 0u32 {
                    let reg = slot_to_reg[wi];
                    let rt = w & 31u32;
                    let nw = if rt == 31u32 { 0xd280_0000u32 | reg } else { 0x5300_1c00u32 | (rt << 5u32) | reg };
                    words.update(i, |s| { *s = nw; });
                }
            } else if hi10 == 0x0e5u32 {
                let bo = (w >> 10u32) & 0xfffu32;
                let wi = (bo / 8u32) as usize;
                if (bo & 7u32) == 0u32 && wi < lim_w && slot_to_reg[wi] != 0u32 {
                    let reg = slot_to_reg[wi];
                    let rd = w & 31u32;
                    if rd == 31u32 { deleted.update(i, |d| { *d = true; }); }
                    else { words.update(i, |s| { *s = 0xaa00_03e0u32 | (reg << 16u32) | rd; }); }
                }
            }
        }
    }
    (promoted_cnt > 0usize, promoted_cnt, promoted_pairs, promoted_leaf_mask)
}

/// Compacts surviving callee-saved registers (`x19..x28`) densely from `x19` upward & trims `promoted_pairs`.
fn peephole_compact_callee_saved(
    words: &mut Vec<u32>,
    deleted: &[bool],
    relocs_len: usize,
    promoted_pairs_in: u32,
) -> u32 with Alloc {
    let n = words.len();
    let mut promoted_pairs = promoted_pairs_in;
    let mut used_cmask: u32 = 0u32;
    let mut surv_low_mask: u32 = 0u32;
    let mut surv_is_leaf = relocs_len == 0usize;
    let mut all_rec = true;
    for i in 0usize..n {
        if deleted[i] { continue; }
        let w = words[i];
        if (w >> 26u32) == 0x25u32 || (w & 0xffff_fc1fu32) == 0xd63f_0000u32 {
            surv_is_leaf = false;
        }
        let wt = w & 0xffc0_0000u32;
        let mut r0: u32 = 31u32;
        let mut r1: u32 = 31u32;
        let mut r2: u32 = 31u32;
        let mut r3: u32 = 31u32;
        if (w >> 26u32) == 0x05u32
            || (w >> 26u32) == 0x25u32
            || (w & 0xff00_0010u32) == 0x5400_0000u32
            || w == 0x9100_03bfu32
            || w == 0xd65f_03c0u32
            || (w & 0xffe0_001fu32) == 0xd420_0000u32
        {
            // no GP reg operand
        } else if (w & 0x7e00_0000u32) == 0x3400_0000u32
            || (w & 0x7f80_0000u32) == 0x1280_0000u32
            || (w & 0x7f80_0000u32) == 0x5280_0000u32
            || (w & 0x7f80_0000u32) == 0x7280_0000u32
            || (w & 0x9f00_0000u32) == 0x9000_0000u32
            || (w & 0x9f00_0000u32) == 0x1000_0000u32
            || (w & 0xffff_0fe0u32) == 0x9a9f_07e0u32
        {
            r0 = w & 31u32;
        } else if (w & 0xff9f_fc1fu32) == 0xd61f_0000u32 {
            r1 = (w >> 5u32) & 31u32;
        } else if (w & 0x3f80_0000u32) == 0x1100_0000u32
            || (w & 0x3f80_0000u32) == 0x3100_0000u32
            || (w & 0x3f80_0000u32) == 0x1300_0000u32
            || (w & 0x7fff_f800u32) == 0x5ac0_0000u32
            || wt == 0xf940_0000u32 || wt == 0xb940_0000u32 || wt == 0x7940_0000u32 || wt == 0x3940_0000u32
            || wt == 0xf900_0000u32 || wt == 0xb900_0000u32 || wt == 0x7900_0000u32 || wt == 0x3900_0000u32
        {
            r0 = w & 31u32;
            r1 = (w >> 5u32) & 31u32;
        } else if (w & 0x1f20_0000u32) == 0x0b00_0000u32
            || (w & 0x1f20_0000u32) == 0x0a00_0000u32
            || (w & 0x7fe0_cc00u32) == 0x1ac0_0800u32
            || (w & 0x7fe0_f000u32) == 0x1ac0_2000u32
            || (w & 0x7fe0_0c00u32) == 0x1a80_0000u32
            || (w & 0xffe0_0000u32) == 0x1380_0000u32
            || (w & 0xffe0_0000u32) == 0x93c0_0000u32
            || (w & 0x3ba0_fc00u32) == 0x3820_6800u32
        {
            r0 = w & 31u32;
            r1 = (w >> 5u32) & 31u32;
            r2 = (w >> 16u32) & 31u32;
        } else if (w & 0x7fe0_0000u32) == 0x1b00_0000u32 {
            r0 = w & 31u32;
            r1 = (w >> 5u32) & 31u32;
            r2 = (w >> 16u32) & 31u32;
            r3 = (w >> 10u32) & 31u32;
        } else if (w & 0x3a00_0000u32) == 0x2800_0000u32 {
            r0 = w & 31u32;
            r1 = (w >> 5u32) & 31u32;
            r3 = (w >> 10u32) & 31u32;
        } else {
            all_rec = false;
            break;
        }
        if r0 < 18u32 { surv_low_mask = surv_low_mask | (1u32 << r0); } else if r0 >= 19u32 && r0 <= 28u32 { used_cmask = used_cmask | (1u32 << (r0 - 19u32)); }
        if r1 < 18u32 { surv_low_mask = surv_low_mask | (1u32 << r1); } else if r1 >= 19u32 && r1 <= 28u32 { used_cmask = used_cmask | (1u32 << (r1 - 19u32)); }
        if r2 < 18u32 { surv_low_mask = surv_low_mask | (1u32 << r2); } else if r2 >= 19u32 && r2 <= 28u32 { used_cmask = used_cmask | (1u32 << (r2 - 19u32)); }
        if r3 < 18u32 { surv_low_mask = surv_low_mask | (1u32 << r3); } else if r3 >= 19u32 && r3 <= 28u32 { used_cmask = used_cmask | (1u32 << (r3 - 19u32)); }
    }
    if all_rec {
        if used_cmask == 0u32 {
            promoted_pairs = 0u32;
        } else {
            let mut remap: [u32; 10] = [19u32, 20u32, 21u32, 22u32, 23u32, 24u32, 25u32, 26u32, 27u32, 28u32];
            let mut surv_cnt: u32 = 0u32;
            for ci in 0usize..10usize {
                if (used_cmask & (1u32 << u32::truncate(ci))) != 0u32 {
                    surv_cnt += 1u32;
                }
            }
            let mut free_leaf: Vec<u32> = Vec::with_capacity(13usize);
            if surv_is_leaf {
                let lc: [u32; 13] = [17u32, 16u32, 15u32, 14u32, 13u32, 12u32, 8u32, 7u32, 6u32, 5u32, 4u32, 3u32, 2u32];
                for li in 0usize..13usize {
                    if (surv_low_mask & (1u32 << lc[li])) == 0u32 {
                        free_leaf.push(lc[li]);
                    }
                }
            }
            let mut need_remap = false;
            let mut new_pairs: u32 = (surv_cnt + 1u32) / 2u32;
            if surv_is_leaf && free_leaf.len() >= (surv_cnt as usize) {
                let mut fl_i: usize = 0usize;
                for ci in 0usize..10usize {
                    if (used_cmask & (1u32 << u32::truncate(ci))) != 0u32 {
                        remap[ci] = free_leaf[fl_i];
                        fl_i += 1usize;
                        need_remap = true;
                    }
                }
                new_pairs = 0u32;
            } else {
                let mut next_r: u32 = 19u32;
                for ci in 0usize..10usize {
                    if (used_cmask & (1u32 << u32::truncate(ci))) != 0u32 {
                        remap[ci] = next_r;
                        if next_r != 19u32 + u32::truncate(ci) {
                            need_remap = true;
                        }
                        next_r += 1u32;
                    }
                }
            }
            if need_remap {
                for i in 0usize..n {
                    if deleted[i] { continue; }
                    let mut w = words[i];
                    let wt = w & 0xffc0_0000u32;
                    let mut m0 = false;
                    let mut m1 = false;
                    let mut m2 = false;
                    let mut m3 = false;
                    if (w >> 26u32) == 0x05u32
                        || (w >> 26u32) == 0x25u32
                        || (w & 0xff00_0010u32) == 0x5400_0000u32
                        || w == 0x9100_03bfu32
                        || w == 0xd65f_03c0u32
                        || (w & 0xffe0_001fu32) == 0xd420_0000u32
                    {
                        continue;
                    } else if (w & 0x7e00_0000u32) == 0x3400_0000u32
                        || (w & 0x7f80_0000u32) == 0x1280_0000u32
                        || (w & 0x7f80_0000u32) == 0x5280_0000u32
                        || (w & 0x7f80_0000u32) == 0x7280_0000u32
                        || (w & 0x9f00_0000u32) == 0x9000_0000u32
                        || (w & 0x9f00_0000u32) == 0x1000_0000u32
                        || (w & 0xffff_0fe0u32) == 0x9a9f_07e0u32
                    {
                        m0 = true;
                    } else if (w & 0xff9f_fc1fu32) == 0xd61f_0000u32 {
                        m1 = true;
                    } else if (w & 0x3f80_0000u32) == 0x1100_0000u32
                        || (w & 0x3f80_0000u32) == 0x3100_0000u32
                        || (w & 0x3f80_0000u32) == 0x1300_0000u32
                        || (w & 0x7fff_f800u32) == 0x5ac0_0000u32
                        || wt == 0xf940_0000u32 || wt == 0xb940_0000u32 || wt == 0x7940_0000u32 || wt == 0x3940_0000u32
                        || wt == 0xf900_0000u32 || wt == 0xb900_0000u32 || wt == 0x7900_0000u32 || wt == 0x3900_0000u32
                    {
                        m0 = true;
                        m1 = true;
                    } else if (w & 0x1f20_0000u32) == 0x0b00_0000u32
                        || (w & 0x1f20_0000u32) == 0x0a00_0000u32
                        || (w & 0x7fe0_cc00u32) == 0x1ac0_0800u32
                        || (w & 0x7fe0_f000u32) == 0x1ac0_2000u32
                        || (w & 0x7fe0_0c00u32) == 0x1a80_0000u32
                        || (w & 0xffe0_0000u32) == 0x1380_0000u32
                        || (w & 0xffe0_0000u32) == 0x93c0_0000u32
                        || (w & 0x3ba0_fc00u32) == 0x3820_6800u32
                    {
                        m0 = true;
                        m1 = true;
                        m2 = true;
                    } else if (w & 0x7fe0_0000u32) == 0x1b00_0000u32 {
                        m0 = true;
                        m1 = true;
                        m2 = true;
                        m3 = true;
                    } else if (w & 0x3a00_0000u32) == 0x2800_0000u32 {
                        m0 = true;
                        m1 = true;
                        m3 = true;
                    }
                    let mut mod_w = false;
                    if m0 {
                        let r0 = w & 31u32;
                        if r0 >= 19u32 && r0 <= 28u32 {
                            w = (w & 0xffff_ffe0u32) | remap[(r0 - 19u32) as usize];
                            mod_w = true;
                        }
                    }
                    if m1 {
                        let r1 = (w >> 5u32) & 31u32;
                        if r1 >= 19u32 && r1 <= 28u32 {
                            w = (w & 0xffff_fc1fu32) | (remap[(r1 - 19u32) as usize] << 5u32);
                            mod_w = true;
                        }
                    }
                    if m2 {
                        let r2 = (w >> 16u32) & 31u32;
                        if r2 >= 19u32 && r2 <= 28u32 {
                            w = (w & 0xffe0_ffffu32) | (remap[(r2 - 19u32) as usize] << 16u32);
                            mod_w = true;
                        }
                    }
                    if m3 {
                        let r3 = (w >> 10u32) & 31u32;
                        if r3 >= 19u32 && r3 <= 28u32 {
                            w = (w & 0xffff_83ffu32) | (remap[(r3 - 19u32) as usize] << 10u32);
                            mod_w = true;
                        }
                    }
                    if mod_w {
                        words.update(i, |slot| { *slot = w; });
                    }
                }
            }
            promoted_pairs = new_pairs;
        }
    }
    promoted_pairs
}

/// Pass 2f: 64-bit Constant CSE / Loop-Invariant Hoisting in frameless leaves.
fn peephole_pass_2f_hoist(
    words: &mut Vec<u32>,
    deleted: &mut Vec<bool>,
    is_target: &[bool],
    has_reloc: &[bool],
    br_target: &[i32],
    has_back_edge: bool,
) -> Vec<u32> with Alloc {
    let n = words.len();
    let mut prepend_words: Vec<u32> = Vec::new();
    let mut leaf_ok = true;
    let mut low_mask_f: u32 = 0u32;
    let mut ldelta: Vec<i32> = Vec::new();
    if has_back_edge {
        ldelta = Vec::with_capacity(n + 1usize);
        for _ in 0usize..(n + 1usize) {
            ldelta.push(0i32);
        }
    }
    let has_ld = ldelta.len() > 0usize;
    for i in 0usize..n {
        if deleted[i] { continue; }
        let w = words[i];
        if has_ld && !has_reloc[i] && br_target[i] >= 0i32 {
            let tu = br_target[i].cast_unsigned() as usize;
            if tu <= i {
                ldelta.update(tu, |d| { *d += 1i32; });
                ldelta.update(i + 1usize, |d| { *d -= 1i32; });
            }
        }
        if (w >> 26u32) == 0x25u32 || (w & 0xffff_fc1fu32) == 0xd63f_0000u32 {
            leaf_ok = false;
            break;
        }
        let wt = w & 0xffc0_0000u32;
        let mut u0: u32 = 31u32;
        let mut u1: u32 = 31u32;
        let mut u2: u32 = 31u32;
        let mut u3: u32 = 31u32;
        if (w >> 26u32) == 0x05u32
            || (w & 0xff00_0010u32) == 0x5400_0000u32
            || w == 0x9100_03bfu32
            || w == 0xd65f_03c0u32
            || (w & 0xffe0_001fu32) == 0xd420_0000u32
        {
            // no GP reg operand
        } else if (w & 0x7e00_0000u32) == 0x3400_0000u32
            || (w & 0x7f80_0000u32) == 0x1280_0000u32
            || (w & 0x7f80_0000u32) == 0x5280_0000u32
            || (w & 0x7f80_0000u32) == 0x7280_0000u32
            || (w & 0x9f00_0000u32) == 0x9000_0000u32
            || (w & 0x9f00_0000u32) == 0x1000_0000u32
            || (w & 0xffff_0fe0u32) == 0x9a9f_07e0u32
        {
            u0 = w & 31u32;
        } else if (w & 0xff9f_fc1fu32) == 0xd61f_0000u32 {
            u1 = (w >> 5u32) & 31u32;
        } else if (w & 0x3f80_0000u32) == 0x1100_0000u32
            || (w & 0x3f80_0000u32) == 0x3100_0000u32
            || (w & 0x3f80_0000u32) == 0x1300_0000u32
            || (w & 0x7fff_f800u32) == 0x5ac0_0000u32
            || wt == 0xf940_0000u32 || wt == 0xb940_0000u32 || wt == 0x7940_0000u32 || wt == 0x3940_0000u32
            || wt == 0xf900_0000u32 || wt == 0xb900_0000u32 || wt == 0x7900_0000u32 || wt == 0x3900_0000u32
        {
            u0 = w & 31u32;
            u1 = (w >> 5u32) & 31u32;
        } else if (w & 0x1f20_0000u32) == 0x0b00_0000u32
            || (w & 0x1f20_0000u32) == 0x0a00_0000u32
            || (w & 0x7fe0_cc00u32) == 0x1ac0_0800u32
            || (w & 0x7fe0_f000u32) == 0x1ac0_2000u32
            || (w & 0x7fe0_0c00u32) == 0x1a80_0000u32
            || (w & 0xffe0_0000u32) == 0x1380_0000u32
            || (w & 0xffe0_0000u32) == 0x93c0_0000u32
            || (w & 0x3ba0_fc00u32) == 0x3820_6800u32
        {
            u0 = w & 31u32;
            u1 = (w >> 5u32) & 31u32;
            u2 = (w >> 16u32) & 31u32;
        } else if (w & 0x7fe0_0000u32) == 0x1b00_0000u32 {
            u0 = w & 31u32;
            u1 = (w >> 5u32) & 31u32;
            u2 = (w >> 16u32) & 31u32;
            u3 = (w >> 10u32) & 31u32;
        } else if (w & 0x3a00_0000u32) == 0x2800_0000u32 {
            u0 = w & 31u32;
            u1 = (w >> 5u32) & 31u32;
            u3 = (w >> 10u32) & 31u32;
        } else {
            leaf_ok = false;
            break;
        }
        if u0 < 18u32 { low_mask_f = low_mask_f | (1u32 << u0); }
        if u1 < 18u32 { low_mask_f = low_mask_f | (1u32 << u1); }
        if u2 < 18u32 { low_mask_f = low_mask_f | (1u32 << u2); }
        if u3 < 18u32 { low_mask_f = low_mask_f | (1u32 << u3); }
    }
    if leaf_ok {
        let mut free_c_regs: Vec<u32> = Vec::with_capacity(13usize);
        let cands_f: [u32; 13] = [17u32, 16u32, 15u32, 14u32, 13u32, 12u32, 8u32, 7u32, 6u32, 5u32, 4u32, 3u32, 2u32];
        for ci in 0usize..13usize {
            if (low_mask_f & (1u32 << cands_f[ci])) == 0u32 {
                free_c_regs.push(cands_f[ci]);
            }
        }
        if free_c_regs.len() > 0usize {
            let mut c_vals: Vec<u64> = Vec::new();
            let mut c_cnts: Vec<u32> = Vec::new();
            let mut c_in_loop: Vec<bool> = Vec::new();
            let mut sites_i0: Vec<usize> = Vec::new();
            let mut sites_i1: Vec<usize> = Vec::new();
            let mut sites_i2: Vec<usize> = Vec::new();
            let mut sites_i3: Vec<usize> = Vec::new();
            let mut sites_cid: Vec<usize> = Vec::new();
            let mut sites_rd: Vec<u32> = Vec::new();
            let mut ld_cur: i32 = 0i32;
            for i in 0usize..n {
                if has_ld {
                    ld_cur += ldelta[i];
                }
                if deleted[i] {
                    continue;
                }
                let w0 = words[i];
                if (w0 & 0xffe0_0000u32) == 0xd280_0000u32 {
                    let rd = w0 & 31u32;
                    if rd < 31u32 {
                        let mut k1: usize = n;
                        for j in (i + 1usize)..n {
                            if !deleted[j] { k1 = j; break; }
                        }
                        if k1 < n && !is_target[k1] && (words[k1] & 0xffe0_001fu32) == (0xf2a0_0000u32 | rd) {
                            let mut k2: usize = n;
                            for j in (k1 + 1usize)..n {
                                if !deleted[j] { k2 = j; break; }
                            }
                            if k2 < n && !is_target[k2] && (words[k2] & 0xffe0_001fu32) == (0xf2c0_0000u32 | rd) {
                                let mut k3: usize = n;
                                for j in (k2 + 1usize)..n {
                                    if !deleted[j] { k3 = j; break; }
                                }
                                if k3 < n && !is_target[k3] && (words[k3] & 0xffe0_001fu32) == (0xf2e0_0000u32 | rd) {
                                    let b0 = ((w0 >> 5u32) & 0xffffu32) as u64;
                                    let b1 = ((words[k1] >> 5u32) & 0xffffu32) as u64;
                                    let b2 = ((words[k2] >> 5u32) & 0xffffu32) as u64;
                                    let b3 = ((words[k3] >> 5u32) & 0xffffu32) as u64;
                                    let val64 = b0 | (b1 << 16u64) | (b2 << 32u64) | (b3 << 48u64);
                                    let mut found_cid: usize = c_vals.len();
                                    for ci in 0usize..c_vals.len() {
                                        if c_vals[ci] == val64 {
                                            found_cid = ci;
                                            break;
                                        }
                                    }
                                    if found_cid == c_vals.len() {
                                        c_vals.push(val64);
                                        c_cnts.push(1u32);
                                        c_in_loop.push(ld_cur > 0i32);
                                    } else {
                                        c_cnts.update(found_cid, |c| { *c += 1u32; });
                                        if ld_cur > 0i32 {
                                            c_in_loop.update(found_cid, |b| { *b = true; });
                                        }
                                    }
                                    sites_i0.push(i);
                                    sites_i1.push(k1);
                                    sites_i2.push(k2);
                                    sites_i3.push(k3);
                                    sites_cid.push(found_cid);
                                    sites_rd.push(rd);
                                }
                            }
                        }
                    }
                }
            }
            let mut cid_to_reg: Vec<u32> = Vec::with_capacity(c_vals.len());
            let mut fr_cursor: usize = 0usize;
            for ci in 0usize..c_vals.len() {
                if fr_cursor < free_c_regs.len() && (c_in_loop[ci] || c_cnts[ci] >= 2u32) {
                    let hr = free_c_regs[fr_cursor];
                    fr_cursor += 1usize;
                    cid_to_reg.push(hr);
                    let v = c_vals[ci];
                    let b0 = u32::truncate(v & 0xffffu64);
                    let b1 = u32::truncate((v >> 16u64) & 0xffffu64);
                    let b2 = u32::truncate((v >> 32u64) & 0xffffu64);
                    let b3 = u32::truncate((v >> 48u64) & 0xffffu64);
                    prepend_words.push(0xd280_0000u32 | (b0 << 5u32) | hr);
                    prepend_words.push(0xf2a0_0000u32 | (b1 << 5u32) | hr);
                    prepend_words.push(0xf2c0_0000u32 | (b2 << 5u32) | hr);
                    prepend_words.push(0xf2e0_0000u32 | (b3 << 5u32) | hr);
                } else {
                    cid_to_reg.push(31u32);
                }
            }
            for si in 0usize..sites_i0.len() {
                let hr = cid_to_reg[sites_cid[si]];
                if hr < 31u32 {
                    let rd = sites_rd[si];
                    words.update(sites_i0[si], |slot| { *slot = 0xaa00_03e0u32 | (hr << 16u32) | rd; });
                    deleted.update(sites_i1[si], |d| { *d = true; });
                    deleted.update(sites_i2[si], |d| { *d = true; });
                    deleted.update(sites_i3[si], |d| { *d = true; });
                }
            }
        }
    }
    prepend_words
}

struct CodeBuf {
    pub words: Vec<u32>,
    pub relocs: Vec<RelocRequest>,
    pub err: String,
    pub sp_slot_hi: Vec<u32>,
    pub sp_slot_root: Vec<u32>,
    pub sp_escaped: Vec<bool>,
}

impl Drop for CodeBuf {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let CodeBuf { words, relocs, err, sp_slot_hi, sp_slot_root, sp_escaped } = self;
        let _ = (words, relocs, err, sp_slot_hi, sp_slot_root, sp_escaped);
    }
}

impl CodeBuf {
    fn new() -> CodeBuf with Alloc {
        CodeBuf {
            words: Vec::with_capacity(128usize),
            relocs: Vec::with_capacity(16usize),
            err: String::new(),
            sp_slot_hi: Vec::new(),
            sp_slot_root: Vec::new(),
            sp_escaped: Vec::new(),
        }
    }

    /// Records a stack slot allocation `[off, off + padded)` (8-byte aligned) for sound dead-temp DSE.
    fn record_slot(&mut self, off: u32, padded: u32) with Alloc {
        if padded == 0u32 {
            return;
        }
        let s_idx = (off / 8u32) as usize;
        let e_idx = ((off.wrapping_add(padded).wrapping_add(7u32)) / 8u32) as usize;
        while self.sp_slot_hi.len() < e_idx
            decreases e_idx - self.sp_slot_hi.len()
        {
            let cur_i = u32::truncate(self.sp_slot_hi.len());
            self.sp_slot_hi.push((cur_i + 1u32) * 8u32);
            self.sp_slot_root.push(cur_i * 8u32);
            self.sp_escaped.push(false);
        }
        let end_b = off.wrapping_add(padded);
        for wi in s_idx..e_idx {
            if end_b > self.sp_slot_hi[wi] {
                self.sp_slot_hi.update(wi, |h| { *h = end_b; });
            }
            if off < self.sp_slot_root[wi] {
                self.sp_slot_root.update(wi, |r| { *r = off; });
            }
        }
    }

    /// Marks the entire enclosing stack allocation containing `off` as address-escaped.
    fn mark_sp_escaped(&mut self, off: u32) with Alloc {
        let idx = (off / 8u32) as usize;
        if idx >= self.sp_slot_root.len() {
            return;
        }
        let lo_off = self.sp_slot_root[idx];
        let hi_off = self.sp_slot_hi[idx];
        let r_idx = (lo_off / 8u32) as usize;
        let e_idx = ((hi_off.wrapping_add(7u32)) / 8u32) as usize;
        let lim = if e_idx < self.sp_escaped.len() { e_idx } else { self.sp_escaped.len() };
        for wi in r_idx..lim {
            self.sp_escaped.update(wi, |e| { *e = true; });
        }
    }

    fn set_err(&mut self, msg: &str) with Alloc {
        if self.err.is_empty() {
            self.err = String::from_str(msg);
        }
    }

    fn cur_word(&self) -> usize {
        self.words.len()
    }

    fn cur_byte_off(&self) -> u32 {
        u32::truncate(self.words.len()) * 4u32
    }

    fn push(&mut self, w: u32) with Alloc {
        self.words.push(w);
    }

    fn push_res(&mut self, r: Result<u32, machine::a64::emit::EmitErr>, ctx: &str) with Alloc {
        match r {
            Result::Ok(w) => self.words.push(w),
            Result::Err(_) => {
                self.set_err(ctx);
                self.words.push(0xd503_201fu32);
            }
        }
    }

    fn emit_mov_imm64_val(&mut self, rd: u32, val: u64) with Alloc {
        if let Result::Err(_) = emit_mov_imm64(&mut self.words, rd, val) {
            self.set_err("a64_lower: emit_mov_imm64 failed");
        }
    }

    fn emit_mov_reg_val(&mut self, w: W, rd: u32, rm: u32) with Alloc {
        if rd == rm && w == W::W64 {
            return;
        }
        self.push_res(encode_mov_reg(w, rd, rm), "a64_lower: encode_mov_reg");
    }

    /// Computes `rd = base + off` safely for ANY `off: u32`, including `base == 31` (`sp`).
    /// May clobber `x16` when `off >= 16_777_216`.
    fn emit_addr_off(&mut self, rd: u32, base: u32, off: u32) with Alloc {
        if base == 31u32 {
            self.mark_sp_escaped(off);
        }
        if off == 0u32 {
            if rd != base {
                self.push_res(
                    encode_add_sub_imm(W::W64, false, false, rd, base, 0u32, false),
                    "a64_lower: add0",
                );
            }
            return;
        }
        if off < 4096u32 {
            self.push_res(
                encode_add_sub_imm(W::W64, false, false, rd, base, off, false),
                "a64_lower: add_imm12",
            );
            return;
        }
        let pages = off >> 12u32;
        let lo = off & 4095u32;
        if pages < 4096u32 {
            self.push_res(
                encode_add_sub_imm(W::W64, false, false, rd, base, pages, true),
                "a64_lower: add_pages",
            );
            if lo != 0u32 {
                self.push_res(
                    encode_add_sub_imm(W::W64, false, false, rd, rd, lo, false),
                    "a64_lower: add_lo",
                );
            }
            return;
        }
        // Very large offset >= 16 MiB
        if base == 31u32 {
            self.push_res(
                encode_add_sub_imm(W::W64, false, false, rd, 31u32, 0u32, false),
                "a64_lower: mov_sp_large",
            );
            self.emit_mov_imm64_val(16u32, off as u64);
            self.push_res(
                encode_alu_reg(W::W64, Bin::Add, false, rd, rd, 16u32),
                "a64_lower: add_large",
            );
        } else {
            self.emit_mov_imm64_val(16u32, off as u64);
            self.push_res(
                encode_alu_reg(W::W64, Bin::Add, false, rd, base, 16u32),
                "a64_lower: add_large2",
            );
        }
    }

    /// Emits `ldr{b/h/w/x} rt, [base, #off]` safely for arbitrary `off` (using `x17` if out of range/unaligned).
    fn emit_load_off(&mut self, w: W, rt: u32, base: u32, off: u32) with Alloc {
        let stride: u32 = match w {
            W::W8 => 1u32,
            W::W16 => 2u32,
            W::W32 => 4u32,
            W::W64 => 8u32,
        };
        if (off % stride) == 0u32 && (off / stride) < 4096u32 {
            self.push_res(encode_ldst_uoff(w, true, rt, base, off), "a64_lower: ldr_uoff");
        } else {
            self.emit_addr_off(17u32, base, off);
            self.push_res(encode_ldst_uoff(w, true, rt, 17u32, 0u32), "a64_lower: ldr_uoff0");
        }
    }

    /// Emits `str{b/h/w/x} rt, [base, #off]` safely for arbitrary `off` (using `x17` if out of range/unaligned).
    fn emit_store_off(&mut self, w: W, rt: u32, base: u32, off: u32) with Alloc {
        let stride: u32 = match w {
            W::W8 => 1u32,
            W::W16 => 2u32,
            W::W32 => 4u32,
            W::W64 => 8u32,
        };
        if (off % stride) == 0u32 && (off / stride) < 4096u32 {
            self.push_res(encode_ldst_uoff(w, false, rt, base, off), "a64_lower: str_uoff");
        } else {
            self.emit_addr_off(17u32, base, off);
            self.push_res(encode_ldst_uoff(w, false, rt, 17u32, 0u32), "a64_lower: str_uoff0");
        }
    }

    /// Emits `adrp rd, target+addend@PAGE; add rd, rd, target+addend@PAGEOFF`.
    fn emit_adrp_add(&mut self, rd: u32, target: Callee, addend: i32) with Alloc {
        let pc0 = self.cur_byte_off();
        self.push_res(encode_adrp(rd), "a64_lower: adrp");
        self.relocs.push(RelocRequest {
            pc_off: pc0,
            kind: A64RelocKind::AdrpPage21,
            target,
            addend,
        });
        let pc1 = self.cur_byte_off();
        self.push_res(
            encode_add_sub_imm(W::W64, false, false, rd, rd, 0u32, false),
            "a64_lower: add_lo12",
        );
        self.relocs.push(RelocRequest {
            pc_off: pc1,
            kind: A64RelocKind::AddLo12,
            target,
            addend,
        });
    }

    /// Emits `bl target` with an `A64RelocKind::Bl26` relocation.
    fn emit_bl_target(&mut self, target: Callee) with Alloc {
        let pc = self.cur_byte_off();
        self.push_res(encode_bl(0i32), "a64_lower: bl");
        self.relocs.push(RelocRequest {
            pc_off: pc,
            kind: A64RelocKind::Bl26,
            target,
            addend: 0i32,
        });
    }

    fn emit_bl_ext(&mut self, ext_id: u64) with Alloc {
        self.emit_bl_target(Callee::Extern(ExternId(ext_id)));
    }

    fn emit_b_ph(&mut self) -> usize with Alloc {
        let idx = self.cur_word();
        self.push_res(encode_b(0i32), "a64_lower: b_ph");
        idx
    }

    fn patch_b(&mut self, idx: usize, target_word: usize) with Alloc {
        let rel = u32::truncate(target_word).wrapping_sub(u32::truncate(idx)).cast_signed();
        match encode_b(rel) {
            Result::Ok(w) => {
                self.words.update(idx, |slot| {
                    *slot = w;
                });
            }
            Result::Err(_) => self.set_err("a64_lower: b offset out of range"),
        }
    }

    fn emit_b_cond_ph(&mut self, cond: A64CondX) -> usize with Alloc {
        let idx = self.cur_word();
        self.push_res(encode_b_cond(cond, 0i32), "a64_lower: bcond_ph");
        idx
    }

    fn patch_b_cond(&mut self, idx: usize, cond: A64CondX, target_word: usize) with Alloc {
        let rel = u32::truncate(target_word).wrapping_sub(u32::truncate(idx)).cast_signed();
        match encode_b_cond(cond, rel) {
            Result::Ok(w) => {
                self.words.update(idx, |slot| {
                    *slot = w;
                });
            }
            Result::Err(_) => self.set_err("a64_lower: b.cond offset out of range"),
        }
    }

    fn emit_cbz_ph(&mut self, w: W, is_nz: bool, rt: u32) -> usize with Alloc {
        let idx = self.cur_word();
        self.push_res(encode_cbz_cbnz(w, is_nz, rt, 0i32), "a64_lower: cbz_ph");
        idx
    }

    fn patch_cbz(&mut self, idx: usize, w: W, is_nz: bool, rt: u32, target_word: usize) with Alloc {
        let rel = u32::truncate(target_word).wrapping_sub(u32::truncate(idx)).cast_signed();
        match encode_cbz_cbnz(w, is_nz, rt, rel) {
            Result::Ok(word) => {
                self.words.update(idx, |slot| {
                    *slot = word;
                });
            }
            Result::Err(_) => self.set_err("a64_lower: cbz/cbnz offset out of range"),
        }
    }

    fn patch_fail_ph(&mut self, ph: (usize, bool), target_word: usize) with Alloc {
        if ph.1 {
            self.patch_cbz(ph.0, W::W32, true, 0u32, target_word);
        } else {
            self.patch_b(ph.0, target_word);
        }
    }

    /// Emits `cset rd, cond` (`csinc rd, xzr, xzr, inv(cond)`).
    fn emit_cset(&mut self, rd: u32, cond: A64CondX) with Alloc {
        let inv = invert_cond(cond);
        self.push_res(
            encode_cond_sel(W::W64, true, inv, rd, 31u32, 31u32),
            "a64_lower: cset",
        );
    }

    /// Emits `cmp rn, rm` (`subs xzr, rn, rm`).
    fn emit_cmp_reg(&mut self, w: W, rn: u32, rm: u32) with Alloc {
        self.push_res(
            encode_alu_reg(w, Bin::Sub, true, 31u32, rn, rm),
            "a64_lower: cmp_reg",
        );
    }

    /// Emits `cmp rn, #imm12` (`subs xzr, rn, #imm12`).
    fn emit_cmp_imm(&mut self, w: W, rn: u32, imm12: u32) with Alloc {
        self.push_res(
            encode_add_sub_imm(w, true, true, 31u32, rn, imm12, false),
            "a64_lower: cmp_imm",
        );
    }

    /// Copies `size` bytes from `[src_base + src_off]` to `[dst_base + dst_off]`.
    /// Clobbers `x0..x2`, `x15`, `x16`, `x17` (`x0..x2` only when `size > 64`).
    /// Safe when `src_base` / `dst_base` are `sp` (`31`) or any GP reg `9..14`.
    fn emit_memcpy_const(
        &mut self,
        dst_base: u32,
        dst_off: u32,
        src_base: u32,
        src_off: u32,
        size: u32,
    ) with Alloc {
        if size == 0u32 {
            return;
        }
        if dst_base == src_base && dst_off == src_off {
            return;
        }
        if size > 64u32 {
            // Avoid clobbering src_base if src_base == 0
            if src_base == 0u32 {
                self.emit_mov_reg_val(W::W64, 15u32, 0u32);
                self.emit_addr_off(0u32, dst_base, dst_off);
                self.emit_addr_off(1u32, 15u32, src_off);
            } else {
                self.emit_addr_off(0u32, dst_base, dst_off);
                self.emit_addr_off(1u32, src_base, src_off);
            }
            self.emit_mov_imm64_val(2u32, size as u64);
            self.emit_bl_ext(EXT_MEMCPY);
            return;
        }
        let mut off: u32 = 0u32;
        if (src_off & 7u32) == 0u32 && (dst_off & 7u32) == 0u32 {
            while off + 16u32 <= size
                && src_off + off <= 496u32
                && dst_off + off <= 496u32
                decreases size - off
            {
                let si = ((src_off + off) / 8u32).cast_signed();
                let di = ((dst_off + off) / 8u32).cast_signed();
                self.push_res(encode_stp_ldp(true, 0u32, 15u32, 16u32, src_base, si), "a64_lower: cpy_ldp");
                self.push_res(encode_stp_ldp(false, 0u32, 15u32, 16u32, dst_base, di), "a64_lower: cpy_stp");
                off += 16u32;
            }
        }
        while off + 8u32 <= size
            decreases size - off
        {
            self.emit_load_off(W::W64, 15u32, src_base, src_off + off);
            self.emit_store_off(W::W64, 15u32, dst_base, dst_off + off);
            off += 8u32;
        }
        if off + 4u32 <= size {
            self.emit_load_off(W::W32, 15u32, src_base, src_off + off);
            self.emit_store_off(W::W32, 15u32, dst_base, dst_off + off);
            off += 4u32;
        }
        if off + 2u32 <= size {
            self.emit_load_off(W::W16, 15u32, src_base, src_off + off);
            self.emit_store_off(W::W16, 15u32, dst_base, dst_off + off);
            off += 2u32;
        }
        if off < size {
            self.emit_load_off(W::W8, 15u32, src_base, src_off + off);
            self.emit_store_off(W::W8, 15u32, dst_base, dst_off + off);
        }
    }

    /// Finalizes a leaf/frameless function (`no` prologue/epilogue prepended) into `EmittedFun`.
    fn finalize_raw(self, fid: FunId) -> EmittedFun with Alloc {
        let mut code_bytes: Vec<u8> = Vec::with_capacity(self.words.len() * 4usize);
        for i in 0usize..self.words.len() {
            append_word_le(&mut code_bytes, self.words[i]);
        }
        let code_len_u32 = u32::truncate(code_bytes.len());
        let mut blk_offs: Radix<u32> = Radix::new();
        let _ = blk_offs.push(0u32);
        let witness = LayoutWitnessX {
            fid,
            seg_idx: 0u32,
            code_off: 0u32,
            code_len: code_len_u32,
            blk_offsets: blk_offs,
            trap_sites: Tree::new(),
        };
        let frame = FrameLayout {
            is_frameless_leaf: true,
            outgoing_arg_bytes: 0u32,
            frame_bytes: 0u32,
            needs_probe: false,
            slots: Vec::new(),
            callee_save: CalleeSaveRecordX {
                clobbered_mask: BitSet::empty(),
                saved_mask: BitSet::empty(),
                restored_mask: BitSet::empty(),
                save_slots: Vec::new(),
            },
        };
        let CodeBuf { words, relocs, err, sp_slot_hi, sp_slot_root, sp_escaped } = self;
        let _ = (words, err, sp_slot_hi, sp_slot_root, sp_escaped);
        EmittedFun {
            fid,
            code: code_bytes,
            relocs,
            witness,
            trap_table: TrapTable::new(),
            frame,
        }
    }

    /// Linear-time O(N) AArch64 basic-block optimizer run right before prologue prepending:
    /// 1. Branch folding (`b +1`, `b.cond/cbz +2; b T`) + redundant `mov wR, wR` / `mov xR, xR` deletion.
    /// 2. 3 rounds of:
    ///    (a) Forward intra-BB value & stack-slot tracking: `[sp+off]` & `[xR+off]` addressing folding,
    ///        non-adjacent stack-slot forwarding (reg + small const), `cmp`/`add`/`sub` immediate folding,
    ///        and `madd(..., #1, ...)` -> `add`.
    ///    (b) Whole-function non-escaped DSE + intra-BB backward DSE (including dead stores before epilogue).
    ///    (c) Intra-BB backward dead scratch-register (`x9..x17`) def elimination.
    /// 3. `cset x9, cond; cbz/cbnz w9, T` -> `b.!cond / b.cond T` folding.
    fn peephole_optimize(&mut self) -> u32 with Alloc {
        let n = self.words.len();
        if n < 2usize {
            return 0u32;
        }
        let mut deleted: Vec<bool> = Vec::with_capacity(n);
        let mut is_target: Vec<bool> = Vec::with_capacity(n);
        let mut has_reloc: Vec<bool> = Vec::with_capacity(n);
        for _ in 0usize..n {
            deleted.push(false);
            is_target.push(false);
            has_reloc.push(false);
        }
        for ri in 0usize..self.relocs.len() {
            let wi = (self.relocs[ri].pc_off / 4u32) as usize;
            if wi < n {
                has_reloc.update(wi, |v| { *v = true; });
            }
        }
        let has_std_epi = n >= 3usize
            && self.words[n - 3usize] == 0x9100_03bfu32
            && self.words[n - 2usize] == 0xa8c1_7bfdu32
            && self.words[n - 1usize] == 0xd65f_03c0u32;
        let mut br_target: Vec<i32> = Vec::with_capacity(n);
        let mut has_big_sp_add = false;
        for i in 0usize..n {
            let w = self.words[i];
            if (w & 0xffc0_03ffu32) == 0x9140_03f1u32 {
                has_big_sp_add = true;
            }
            let mut tgt: i32 = -1i32;
            if (w >> 26u32) == 0x05u32 {
                let raw = w & 0x03ff_ffffu32;
                let s = if (raw & 0x0200_0000u32) != 0u32 { (raw | 0xfc00_0000u32).cast_signed() } else { raw.cast_signed() };
                tgt = u32::truncate(i).cast_signed() + s;
            } else if (w & 0xff00_0010u32) == 0x5400_0000u32 {
                let raw = (w >> 5u32) & 0x7ffffu32;
                let s = if (raw & 0x40000u32) != 0u32 { (raw | 0xfff8_0000u32).cast_signed() } else { raw.cast_signed() };
                tgt = u32::truncate(i).cast_signed() + s;
            } else if (w & 0x7e00_0000u32) == 0x3400_0000u32 {
                let raw = (w >> 5u32) & 0x7ffffu32;
                let s = if (raw & 0x40000u32) != 0u32 { (raw | 0xfff8_0000u32).cast_signed() } else { raw.cast_signed() };
                tgt = u32::truncate(i).cast_signed() + s;
            }
            br_target.push(tgt);
            if tgt >= 0i32 {
                let tu = tgt.cast_unsigned() as usize;
                if tu < n {
                    is_target.update(tu, |v| { *v = true; });
                }
            }
        }

        let mut in_jtab: Vec<bool> = Vec::with_capacity(n);
        for _ in 0usize..n {
            in_jtab.push(false);
        }
        for i in 0usize..n {
            if self.words[i] == 0xd61f_0140u32 {
                // `adr x10, #12; add x10, x10, x9, lsl #2; br x10; b ...` jump table — pin from deletion!
                if i >= 2usize {
                    in_jtab.update(i - 2usize, |v| { *v = true; });
                    in_jtab.update(i - 1usize, |v| { *v = true; });
                }
                in_jtab.update(i, |v| { *v = true; });
                let mut j = i + 1usize;
                while j < n && (self.words[j] >> 26u32) == 0x05u32
                    decreases n - j
                {
                    in_jtab.update(j, |v| { *v = true; });
                    j += 1usize;
                }
            }
        }

        // Pass 0.5: Branch-to-branch threading (`b/b.cond/cbz -> L1` where `L1` is `b L2` -> target `L2` directly!)
        for i in 0usize..n {
            if deleted[i] || has_reloc[i] || in_jtab[i] {
                continue;
            }
            let t0 = br_target[i];
            if t0 < 0i32 || (t0.cast_unsigned() as usize) >= n {
                continue;
            }
            let mut t = t0;
            for _hop in 0u32..4u32 {
                let tu = t.cast_unsigned() as usize;
                if tu >= n || deleted[tu] || has_reloc[tu] || in_jtab[tu] {
                    break;
                }
                if (self.words[tu] >> 26u32) == 0x05u32 {
                    let nt = br_target[tu];
                    if nt >= 0i32 && (nt.cast_unsigned() as usize) <= n && nt != t {
                        t = nt;
                        continue;
                    }
                }
                break;
            }
            if t != t0 {
                let w = self.words[i];
                let rel = t - u32::truncate(i).cast_signed();
                let fits = if (w >> 26u32) == 0x05u32 {
                    rel >= -33000000i32 && rel <= 33000000i32
                } else {
                    rel >= -260000i32 && rel <= 260000i32
                };
                if fits {
                    let nw = if (w >> 26u32) == 0x05u32 {
                        0x1400_0000u32 | (rel.cast_unsigned() & 0x03ff_ffffu32)
                    } else {
                        (w & 0xff00_001fu32) | ((rel.cast_unsigned() & 0x7ffffu32) << 5u32)
                    };
                    self.words.update(i, |slot| { *slot = nw; });
                    br_target.update(i, |slot| { *slot = t; });
                    let tu = t.cast_unsigned() as usize;
                    if tu < n {
                        is_target.update(tu, |v| { *v = true; });
                    }
                }
            }
        }

        // Pass 1: Branch folding (`b +1`, `b.cond +2; b T`, `cbz/cbnz +2; b T`) + redundant `mov wR, wR`
        for i in 0usize..n {
            if deleted[i] || has_reloc[i] || in_jtab[i] {
                continue;
            }
            let w = self.words[i];
            if (w >> 26u32) == 0x05u32 && br_target[i] == u32::truncate(i + 1usize).cast_signed() {
                deleted.update(i, |d| { *d = true; });
                continue;
            }
            if i + 1usize < n
                && !deleted[i + 1usize]
                && !is_target[i + 1usize]
                && !has_reloc[i + 1usize]
                && br_target[i] == u32::truncate(i + 2usize).cast_signed()
                && (self.words[i + 1usize] >> 26u32) == 0x05u32
            {
                let t2 = br_target[i + 1usize];
                let rel = t2 - u32::truncate(i).cast_signed();
                if rel >= -262144i32 && rel <= 262143i32 {
                    if (w & 0xff00_0010u32) == 0x5400_0000u32 {
                        let inv_w = (w & 0xff00_001fu32) ^ 1u32;
                        self.words.update(i, |slot| { *slot = inv_w; });
                        br_target.update(i, |t| { *t = t2; });
                        deleted.update(i + 1usize, |d| { *d = true; });
                        continue;
                    }
                    if (w & 0x7e00_0000u32) == 0x3400_0000u32 {
                        let inv_w = (w & 0xff00_001fu32) ^ 0x0100_0000u32;
                        self.words.update(i, |slot| { *slot = inv_w; });
                        br_target.update(i, |t| { *t = t2; });
                        deleted.update(i + 1usize, |d| { *d = true; });
                        continue;
                    }
                }
            }
            if (w & 0xffe0_ffe0u32) == 0x2a00_03e0u32 {
                let rd = w & 31u32;
                let rm = (w >> 16u32) & 31u32;
                if rd == rm && i > 0usize && !is_target[i] {
                    let mut p = i - 1usize;
                    while p > 0usize && deleted[p]
                        decreases p
                    {
                        p -= 1usize;
                    }
                    if !deleted[p] {
                        let pw = self.words[p];
                        let prod_32 = ((pw & 0xffc0_0000u32) == 0xb940_0000u32 && (pw & 31u32) == rd)
                            || ((pw & 0xffc0_0000u32) == 0x7940_0000u32 && (pw & 31u32) == rd)
                            || ((pw & 0xffc0_0000u32) == 0x3940_0000u32 && (pw & 31u32) == rd)
                            || ((pw & 0xffff_0fe0u32) == 0x9a9f_07e0u32 && (pw & 31u32) == rd)
                            || ((pw & 0xff80_0000u32) == 0xd280_0000u32 && (pw & 31u32) == rd && ((pw >> 21u32) & 3u32) == 0u32)
                            || ((pw & 0x7f20_0000u32) == 0x0b00_0000u32 && (pw & 31u32) == rd)
                            || ((pw & 0x7f20_0000u32) == 0x4b00_0000u32 && (pw & 31u32) == rd)
                            || ((pw & 0x7f80_0000u32) == 0x1100_0000u32 && (pw & 31u32) == rd)
                            || ((pw & 0x7f80_0000u32) == 0x5100_0000u32 && (pw & 31u32) == rd)
                            || ((pw & 0x7f20_0000u32) == 0x0a00_0000u32 && (pw & 31u32) == rd)
                            || ((pw & 0x7f20_0000u32) == 0x2a00_0000u32 && (pw & 31u32) == rd)
                            || ((pw & 0x7f20_0000u32) == 0x4a00_0000u32 && (pw & 31u32) == rd);
                        if prod_32 {
                            deleted.update(i, |d| { *d = true; });
                        }
                    }
                }
            }
        }

        // Build compact branch-target list and loop-back-edge flag once after Pass 1
        let mut targets: Vec<usize> = Vec::new();
        let mut has_back_edge = false;
        for i in 0usize..n {
            if is_target[i] {
                targets.push(i);
            }
            if !deleted[i] && !has_reloc[i] && br_target[i] >= 0i32 {
                let tu = br_target[i].cast_unsigned() as usize;
                if tu <= i {
                    has_back_edge = true;
                }
            }
        }

        // Pre-size O(frame) tables (bounded to 4096 8-byte words = 32 KiB)
        let max_esc_words = self.sp_escaped.len();
        let can_dse = self.sp_slot_hi.len() > 0usize;
        let slot_cap: usize = if max_esc_words > 4096usize {
            4096usize
        } else if max_esc_words < 64usize {
            64usize
        } else {
            max_esc_words
        };
        let mut slots: Vec<PeepSlot> = Vec::with_capacity(slot_cap);
        let mut dse: Vec<PeepDse> = Vec::with_capacity(slot_cap);
        let mut ret_read: Vec<bool> = Vec::with_capacity(slot_cap);
        let empty_slot = PeepSlot::empty();
        let empty_dse = PeepDse { state: 0u8, w: 0u8, bo: 0u32 };
        for _ in 0usize..slot_cap {
            slots.push(empty_slot);
            dse.push(empty_dse);
            ret_read.push(false);
        }
        let mut live_in: Vec<u32> = Vec::with_capacity(n);
        let mut slive: Vec<PeepSlive> = Vec::with_capacity(n);
        let empty_slive = PeepSlive { lo: 0u64, hi: 0u64 };
        for _ in 0usize..n {
            live_in.push(0u32);
            slive.push(empty_slive);
        }
        let mut promoted_pairs: u32 = 0u32;
        let mut promoted_leaf_mask: u32 = 0u32;
        let mut cur_escaped: Vec<bool> = Vec::with_capacity(max_esc_words);
        for ei in 0usize..max_esc_words {
            cur_escaped.push(self.sp_escaped[ei]);
        }
        let mut dirty_slots: Vec<usize> = Vec::with_capacity(64usize);
        let mut dirty_dse: Vec<usize> = Vec::with_capacity(64usize);
        let mut dirty_ret: Vec<usize> = Vec::with_capacity(64usize);

        // Pass 2 (up to 4 rounds with early-exit convergence):
        // Forward BB prop (2a) + CFG-wide DSE (2b) + Intra-BB DSE & cset fold (2c) + Cross-BB liveness (2d) + Reg promotion (2e)
        let mut promoted_r0: usize = 0usize;
        let mut prev_changed = true;
        for round in 0usize..4usize {
            let mut round_changed = false;
            if prev_changed {
                if peephole_pass_2a(
                    &mut self.words,
                    &mut deleted,
                    is_target.as_slice(),
                    has_reloc.as_slice(),
                    &mut slots,
                    &mut dirty_slots,
                ) {
                    round_changed = true;
                }
                if can_dse && max_esc_words > 0usize {
                    peephole_recompute_escaped(
                        self.words.as_slice(),
                        deleted.as_slice(),
                        self.sp_escaped.as_slice(),
                        self.sp_slot_root.as_slice(),
                        self.sp_slot_hi.as_slice(),
                        has_big_sp_add,
                        &mut cur_escaped,
                    );
                    if peephole_pass_2b(
                        self.words.as_slice(),
                        &mut deleted,
                        is_target.as_slice(),
                        has_reloc.as_slice(),
                        br_target.as_slice(),
                        targets.as_slice(),
                        has_back_edge,
                        has_big_sp_add,
                        cur_escaped.as_slice(),
                        &mut slive,
                    ) {
                        round_changed = true;
                    }
                }
                if peephole_pass_2c(
                    &mut self.words,
                    &mut deleted,
                    is_target.as_slice(),
                    has_reloc.as_slice(),
                    &mut dse,
                    &mut dirty_dse,
                    &mut ret_read,
                    &mut dirty_ret,
                ) {
                    round_changed = true;
                }
                if peephole_pass_2d(
                    &mut self.words,
                    &mut deleted,
                    is_target.as_slice(),
                    has_reloc.as_slice(),
                    in_jtab.as_slice(),
                    br_target.as_slice(),
                    targets.as_slice(),
                    has_back_edge,
                    promoted_leaf_mask,
                    &mut live_in,
                ) {
                    round_changed = true;
                }
            }
            if (round == 0usize || round == 2usize) && can_dse && has_std_epi && max_esc_words > 0usize {
                if round == 0usize || prev_changed || promoted_r0 >= 64usize {
                    if !has_big_sp_add {
                        peephole_recompute_escaped(
                            self.words.as_slice(),
                            deleted.as_slice(),
                            self.sp_escaped.as_slice(),
                            self.sp_slot_root.as_slice(),
                            self.sp_slot_hi.as_slice(),
                            has_big_sp_add,
                            &mut cur_escaped,
                        );
                    }
                    let (e_chg, pcnt, np, nlm): (bool, usize, u32, u32) = peephole_pass_2e(
                        &mut self.words,
                        &mut deleted,
                        has_reloc.as_slice(),
                        br_target.as_slice(),
                        cur_escaped.as_slice(),
                        self.relocs.len(),
                        has_back_edge,
                        round == 2usize,
                        promoted_pairs,
                        promoted_leaf_mask,
                    );
                    promoted_pairs = np;
                    promoted_leaf_mask = nlm;
                    if round == 0usize {
                        promoted_r0 = pcnt;
                    }
                    if e_chg {
                        round_changed = true;
                    }
                }
            }
            if !round_changed && (round != 1usize || promoted_r0 < 64usize) {
                break;
            }
            prev_changed = round_changed;
        }

        // Pass 3: Fold `cset x9, cond; cbz/cbnz w9, T` -> `b.!cond / b.cond T`
        let mut prev_cset_i: usize = n;
        for i in 0usize..n {
            if is_target[i] {
                prev_cset_i = n;
            }
            if deleted[i] {
                continue;
            }
            if prev_cset_i < n && !is_target[i] && !has_reloc[i] {
                let pw = self.words[prev_cset_i];
                let cw = self.words[i];
                if (pw & 0xffff_0fe0u32) == 0x9a9f_07e0u32 && (cw & 0x7e00_0000u32) == 0x3400_0000u32 {
                    let rd = pw & 31u32;
                    let rt = cw & 31u32;
                    if rd == rt && rd == 9u32 {
                        let inv_c = (pw >> 12u32) & 0xfu32;
                        let is_cbnz = ((cw >> 24u32) & 1u32) != 0u32;
                        let b_cond_code = if is_cbnz { inv_c ^ 1u32 } else { inv_c };
                        let b_w = 0x5400_0000u32 | b_cond_code;
                        self.words.update(i, |slot| { *slot = b_w; });
                        deleted.update(prev_cset_i, |d| { *d = true; });
                        prev_cset_i = i;
                        continue;
                    }
                }
            }
            prev_cset_i = i;
        }

        // Compact surviving callee-saved registers (`x19..x28`) densely from `x19` upward & trim `promoted_pairs`
        if promoted_pairs > 0u32 {
            promoted_pairs = peephole_compact_callee_saved(
                &mut self.words,
                deleted.as_slice(),
                self.relocs.len(),
                promoted_pairs,
            );
        }

        // Pass 2f: 64-bit Constant CSE / Loop-Invariant Hoisting in frameless leaves
        let prepend_words: Vec<u32> = if promoted_pairs == 0u32 && self.relocs.len() == 0usize {
            peephole_pass_2f_hoist(
                &mut self.words,
                &mut deleted,
                is_target.as_slice(),
                has_reloc.as_slice(),
                br_target.as_slice(),
                has_back_edge,
            )
        } else {
            Vec::new()
        };

        let mut del_cnt: usize = 0usize;
        for i in 0usize..n {
            if deleted[i] {
                del_cnt += 1usize;
            }
        }
        if del_cnt == 0usize && prepend_words.len() == 0usize {
            self.optimize_loop_idioms();
            return promoted_pairs;
        }

        let mut old_to_new: Vec<u32> = Vec::with_capacity(n + 1usize);
        let mut cur_new: u32 = u32::truncate(prepend_words.len());
        for i in 0usize..n {
            old_to_new.push(cur_new);
            if !deleted[i] {
                cur_new += 1u32;
            }
        }
        old_to_new.push(cur_new);

        let mut new_words: Vec<u32> = Vec::with_capacity(cur_new as usize);
        for pi in 0usize..prepend_words.len() {
            new_words.push(prepend_words[pi]);
        }
        for i in 0usize..n {
            if deleted[i] {
                continue;
            }
            let mut w = self.words[i];
            let tgt = br_target[i];
            if tgt >= 0i32 && !has_reloc[i] {
                let tu = tgt.cast_unsigned() as usize;
                if tu <= n {
                    let new_src = old_to_new[i].cast_signed();
                    let new_tgt = old_to_new[tu].cast_signed();
                    let rel = new_tgt - new_src;
                    if (w >> 26u32) == 0x05u32 {
                        w = 0x1400_0000u32 | (rel.cast_unsigned() & 0x03ff_ffffu32);
                    } else if (w & 0xff00_0010u32) == 0x5400_0000u32 {
                        w = (w & 0xff00_001fu32) | ((rel.cast_unsigned() & 0x7ffffu32) << 5u32);
                    } else if (w & 0x7e00_0000u32) == 0x3400_0000u32 {
                        w = (w & 0xff00_001fu32) | ((rel.cast_unsigned() & 0x7ffffu32) << 5u32);
                    }
                }
            }
            new_words.push(w);
        }

        for ri in 0usize..self.relocs.len() {
            let old_wi = (self.relocs[ri].pc_off / 4u32) as usize;
            if old_wi < n {
                let new_off = old_to_new[old_wi] * 4u32;
                self.relocs.update(ri, |r| { r.pc_off = new_off; });
            }
        }
        self.words = new_words;
        self.optimize_loop_idioms();
        promoted_pairs
    }

    /// Pass 2g: 100%-general post-compaction ARM64 loop-idiom optimizer:
    ///  1. Byte-compare loop (`ldrb`/`ldrb`/`cmp`/`b.eq`/`add #1`/`b`) -> 8-byte word-compare prefix loop.
    ///  2. Byte-append loop (`ldrb [src, i]; ldr p,[dst]; ldr l,[dst,#off]; strb [p,l]; inc [dst,#off]`)
    ///     -> overlap-guarded 16-byte `ldp/stp` + 8-byte + 1-byte bulk-copy prefix (falls back to original loop on alias).
    ///  3. Checked byte-push loop (`ldr s,[src]; ldrb [s+i]; cap check; ldr p,[dst]; ldr l,[dst,#16]; strb [p,l]; inc [dst,#16]`)
    ///     -> capacity+overlap-guarded 16-byte `ldp/stp` + 8-byte + 1-byte bulk-copy prefix (falls back to original loop on miss).
    /// Uses ONLY scratch regs `x9..x14`, ZERO `bl`, ZERO relocs, and preserves exact loop semantics in all cases.
    fn optimize_loop_idioms(&mut self) with Alloc {
        let m = self.words.len();
        if m < 10usize || m > 2000usize {
            return;
        }
        let mut rel_at: Vec<bool> = Vec::with_capacity(m);
        let mut in_deg: Vec<u32> = Vec::with_capacity(m + 1usize);
        let mut br_t: Vec<i32> = Vec::with_capacity(m);
        for _ in 0usize..m {
            rel_at.push(false);
            in_deg.push(0u32);
            br_t.push(-1i32);
        }
        in_deg.push(0u32);
        for ri in 0usize..self.relocs.len() {
            let wi = (self.relocs[ri].pc_off / 4u32) as usize;
            if wi < m {
                rel_at.update(wi, |b| { *b = true; });
            }
        }
        for i in 0usize..m {
            if rel_at[i] { continue; }
            let w = self.words[i];
            let mut rel_opt: Option<i32> = Option::None;
            if (w >> 26u32) == 0x05u32 {
                let imm26 = w & 0x03ff_ffffu32;
                let s = if (imm26 & 0x0200_0000u32) != 0u32 { (imm26 | 0xfc00_0000u32).cast_signed() } else { imm26.cast_signed() };
                rel_opt = Option::Some(s);
            } else if (w & 0xff00_0010u32) == 0x5400_0000u32 || (w & 0x7e00_0000u32) == 0x3400_0000u32 {
                let imm19 = (w >> 5u32) & 0x7ffffu32;
                let s = if (imm19 & 0x40000u32) != 0u32 { (imm19 | 0xfff8_0000u32).cast_signed() } else { imm19.cast_signed() };
                rel_opt = Option::Some(s);
            }
            if let Option::Some(s) = rel_opt {
                let tgt = u32::truncate(i).cast_signed() + s;
                if tgt >= 0i32 && (tgt.cast_unsigned() as usize) <= m {
                    br_t.update(i, |t| { *t = tgt; });
                    let tu = tgt.cast_unsigned() as usize;
                    in_deg.update(tu, |d| { *d += 1u32; });
                }
            }
        }

        // Find at most ONE matching loop per function (splice prefix right before `lp`)
        let mut splice_at: usize = m;
        let mut pre: Vec<u32> = Vec::new();
        for lp in 1usize..m {
            if in_deg[lp] == 0u32 || rel_at[lp] {
                continue;
            }
            let w0 = self.words[lp];
            if (w0 & 0xffe0_fc1fu32) != 0xeb00_001fu32 {
                continue;
            }
            let r_i = (w0 >> 5u32) & 31u32;
            let r_n = (w0 >> 16u32) & 31u32;
            if r_i == r_n || r_i == 31u32 || r_n == 31u32 {
                continue;
            }
            if lp + 1usize >= m || rel_at[lp + 1usize] {
                continue;
            }
            let w1 = self.words[lp + 1usize];
            if (w1 & 0xff00_001fu32) != 0x5400_0002u32 {
                continue; // must be `b.hs exit`
            }
            let exit_t = br_t[lp + 1usize];
            if exit_t <= u32::truncate(lp + 2usize).cast_signed() {
                continue;
            }

            // ---- Idiom 4: 8-byte ASCII fast-prefix (`validate_utf8` pattern: `ldrb wB,[r_p,r_i]; (opt mov); cmp wB,#0x7f; b.hi; add r_i,#1; b lp`) ----
            if lp + 6usize < m
                && r_i != 9u32 && r_n != 9u32
                && !rel_at[lp + 2usize] && !rel_at[lp + 3usize] && !rel_at[lp + 4usize] && !rel_at[lp + 5usize]
            {
                let w2 = self.words[lp + 2usize];
                if (w2 & 0xffe0_fc00u32) == 0x3860_6800u32 && ((w2 >> 16u32) & 31u32) == r_i {
                    let rb = w2 & 31u32;
                    let rp = (w2 >> 5u32) & 31u32;
                    if rp != 9u32 && rp != 31u32 && rp != r_i && rp != r_n {
                        // Allow 0 or 1 `mov xCopy, xB` before `cmp wB, #0x7f`
                        let mut ck = lp + 3usize;
                        let mut rb2 = rb;
                        let w3 = self.words[lp + 3usize];
                        if ((w3 & 0xffe0_ffe0u32) == 0xaa00_03e0u32 || (w3 & 0xffe0_ffe0u32) == 0x2a00_03e0u32)
                            && ((w3 >> 16u32) & 31u32) == rb
                        {
                            rb2 = w3 & 31u32;
                            ck = lp + 4usize;
                        }
                        if ck + 3usize < m && !rel_at[ck] && !rel_at[ck + 1usize] && !rel_at[ck + 2usize] && !rel_at[ck + 3usize] {
                            let wc = self.words[ck];
                            let wb = self.words[ck + 1usize];
                            let wi = self.words[ck + 2usize];
                            let wj = self.words[ck + 3usize];
                            let inc_i = 0x9100_0400u32 | (r_i << 5u32) | r_i;
                            if (wc & 0xffff_fc1fu32) == 0x7101_fc1fu32
                                && (((wc >> 5u32) & 31u32) == rb || ((wc >> 5u32) & 31u32) == rb2)
                                && (wb & 0xff00_001fu32) == 0x5400_0008u32
                                && wi == inc_i
                                && (wj >> 26u32) == 0x05u32
                                && br_t[ck + 3usize] == u32::truncate(lp).cast_signed()
                            {
                                // Ensure all branches targeting `lp` are backward branches (no forward jump skipping `pre`)
                                let mut all_back = true;
                                for j in 0usize..lp {
                                    if br_t[j] == u32::truncate(lp).cast_signed() {
                                        all_back = false;
                                        break;
                                    }
                                }
                                if all_back {
                                    pre.push(0xeb00_001fu32 | (r_n << 16u32) | (r_i << 5u32)); // 0: cmp r_i, r_n
                                    pre.push(0x5400_0122u32);                                  // 1: b.hs +9 (-> lp)
                                    pre.push(0xcb00_0009u32 | (r_i << 16u32) | (r_n << 5u32)); // 2: sub x9, r_n, r_i
                                    pre.push(0xf100_213fu32);                                  // 3: cmp x9, #8
                                    pre.push(0x5400_00c3u32);                                  // 4: b.lo +6 (-> lp)
                                    pre.push(0xf860_6809u32 | (r_i << 16u32) | (rp << 5u32));  // 5: ldr x9, [rp, r_i]
                                    pre.push(0xf201_c13fu32);                                  // 6: tst x9, #0x8080808080808080
                                    pre.push(0x5400_0061u32);                                  // 7: b.ne +3 (-> lp)
                                    pre.push(0x9100_2000u32 | (r_i << 5u32) | r_i);            // 8: add r_i, r_i, #8
                                    pre.push(0x17ff_fff7u32);                                  // 9: b -9 (-> 0)
                                    splice_at = lp;
                                    break;
                                }
                            }
                        }
                    }
                }
            }

            if in_deg[lp] != 1u32 {
                continue;
            }

            // ---- Idiom 3: Byte-compare loop (`ldrb`/`ldrb`/`cmp`/`b.eq next`; `next: add r_i,#1; b lp`) ----
            if lp + 8usize < m
                && r_i != 9u32 && r_i != 10u32 && r_n != 9u32 && r_n != 10u32
                && !rel_at[lp + 2usize] && !rel_at[lp + 3usize] && !rel_at[lp + 4usize] && !rel_at[lp + 5usize]
            {
                let w2 = self.words[lp + 2usize];
                let w3 = self.words[lp + 3usize];
                let w4 = self.words[lp + 4usize];
                let w5 = self.words[lp + 5usize];
                if (w2 & 0xffe0_fc00u32) == 0x3860_6800u32
                    && (w3 & 0xffe0_fc00u32) == 0x3860_6800u32
                    && ((w2 >> 16u32) & 31u32) == r_i
                    && ((w3 >> 16u32) & 31u32) == r_i
                    && (w4 & 0xffe0_fc1fu32) == 0x6b00_001fu32
                    && (w5 & 0xff00_001fu32) == 0x5400_0000u32
                {
                    let ra = w2 & 31u32;
                    let rb = w3 & 31u32;
                    let rp1 = (w2 >> 5u32) & 31u32;
                    let rp2 = (w3 >> 5u32) & 31u32;
                    let c_rn = (w4 >> 5u32) & 31u32;
                    let c_rm = (w4 >> 16u32) & 31u32;
                    let nxt_i = br_t[lp + 5usize];
                    if ((c_rn == ra && c_rm == rb) || (c_rn == rb && c_rm == ra))
                        && rp1 != 9u32 && rp1 != 10u32 && rp1 != 31u32 && rp1 != r_i && rp1 != r_n
                        && rp2 != 9u32 && rp2 != 10u32 && rp2 != 31u32 && rp2 != r_i && rp2 != r_n
                        && nxt_i > u32::truncate(lp + 5usize).cast_signed()
                        && (nxt_i.cast_unsigned() as usize) + 1usize < m
                    {
                        let nu = nxt_i.cast_unsigned() as usize;
                        let inc_w = 0x9100_0400u32 | (r_i << 5u32) | r_i;
                        if !rel_at[nu] && !rel_at[nu + 1usize]
                            && self.words[nu] == inc_w
                            && (self.words[nu + 1usize] >> 26u32) == 0x05u32
                            && br_t[nu + 1usize] == u32::truncate(lp).cast_signed()
                        {
                            // 8-byte loop + 4-byte fast step before 1-byte tail loop!
                            pre.push(0xeb00_001fu32 | (r_n << 16u32) | (r_i << 5u32)); // 0: cmp r_i, r_n
                            pre.push(0x5400_0242u32);                                  // 1: b.hs +18 (-> 19 = lp)
                            pre.push(0xcb00_0009u32 | (r_i << 16u32) | (r_n << 5u32)); // 2: sub x9, r_n, r_i
                            pre.push(0xf100_213fu32);                                  // 3: cmp x9, #8
                            pre.push(0x5400_00e3u32);                                  // 4: b.lo +7 (-> 11 = L4)
                            pre.push(0xf860_6809u32 | (r_i << 16u32) | (rp1 << 5u32)); // 5: ldr x9, [rp1, r_i]
                            pre.push(0xf860_680au32 | (r_i << 16u32) | (rp2 << 5u32)); // 6: ldr x10, [rp2, r_i]
                            pre.push(0xeb0a_013fu32);                                  // 7: cmp x9, x10
                            pre.push(0x5400_0161u32);                                  // 8: b.ne +11 (-> 19 = lp)
                            pre.push(0x9100_2000u32 | (r_i << 5u32) | r_i);            // 9: add r_i, r_i, #8
                            pre.push(0x17ff_fff6u32);                                  // 10: b -10 (-> 0 = L8)
                            // L4 (11): 4-byte check (handles 4..7-byte identifiers in 1 compare!)
                            pre.push(0xf100_113fu32);                                  // 11: cmp x9, #4
                            pre.push(0x5400_00e3u32);                                  // 12: b.lo +7 (-> 19 = lp)
                            pre.push(0xb860_6809u32 | (r_i << 16u32) | (rp1 << 5u32)); // 13: ldr w9, [rp1, r_i]
                            pre.push(0xb860_680au32 | (r_i << 16u32) | (rp2 << 5u32)); // 14: ldr w10, [rp2, r_i]
                            pre.push(0x6b0a_013fu32);                                  // 15: cmp w9, w10
                            pre.push(0x5400_0061u32);                                  // 16: b.ne +3 (-> 19 = lp)
                            pre.push(0x9100_1000u32 | (r_i << 5u32) | r_i);            // 17: add r_i, r_i, #4
                            pre.push(0xd503_201fu32);                                  // 18: nop (falls through to 19 = lp!)
                            splice_at = lp;
                            break;
                        }
                    }
                }
            }

            // ---- Idiom 1: Byte-append loop (`extend_from_slice` pattern, 11 contiguous insns) ----
            if lp + 10usize < m
                && (r_i < 9u32 || r_i > 14u32) && (r_n < 9u32 || r_n > 14u32)
            {
                let mut any_rel = false;
                for k in (lp + 2usize)..=(lp + 10usize) {
                    if rel_at[k] { any_rel = true; break; }
                }
                if !any_rel {
                    let w2 = self.words[lp + 2usize];
                    let w3 = self.words[lp + 3usize];
                    let w4 = self.words[lp + 4usize];
                    let w5 = self.words[lp + 5usize];
                    let w6 = self.words[lp + 6usize];
                    let w7 = self.words[lp + 7usize];
                    let w8 = self.words[lp + 8usize];
                    let w9 = self.words[lp + 9usize];
                    let w10 = self.words[lp + 10usize];
                    let inc_i = 0x9100_0400u32 | (r_i << 5u32) | r_i;
                    if (w2 & 0xffe0_fc00u32) == 0x3860_6800u32
                        && ((w2 >> 16u32) & 31u32) == r_i
                        && (w3 & 0xffff_fc00u32) == 0xf940_0000u32
                        && (w4 & 0xffc0_0000u32) == 0xf940_0000u32
                        && (w5 & 0xffe0_fc00u32) == 0x3820_6800u32
                        && (w6 & 0xffc0_0000u32) == 0xf940_0000u32
                        && (w8 & 0xffc0_0000u32) == 0xf900_0000u32
                        && w9 == inc_i
                        && (w10 >> 26u32) == 0x05u32
                        && br_t[lp + 10usize] == u32::truncate(lp).cast_signed()
                    {
                        let r_v = w2 & 31u32;
                        let r_src = (w2 >> 5u32) & 31u32;
                        let r_p = w3 & 31u32;
                        let r_dst = (w3 >> 5u32) & 31u32;
                        let r_l = w4 & 31u32;
                        let off_w = (w4 >> 10u32) & 0xfffu32;
                        let r_l2 = w6 & 31u32;
                        let inc_l2 = 0x9100_0400u32 | (r_l2 << 5u32) | r_l2;
                        if ((w4 >> 5u32) & 31u32) == r_dst
                            && off_w > 0u32 && off_w < 64u32
                            && (w5 & 31u32) == r_v
                            && ((w5 >> 5u32) & 31u32) == r_p
                            && ((w5 >> 16u32) & 31u32) == r_l
                            && ((w6 >> 5u32) & 31u32) == r_dst
                            && ((w6 >> 10u32) & 0xfffu32) == off_w
                            && w7 == inc_l2
                            && (w8 & 31u32) == r_l2
                            && ((w8 >> 5u32) & 31u32) == r_dst
                            && ((w8 >> 10u32) & 0xfffu32) == off_w
                            && r_src < 31u32 && (r_src < 9u32 || r_src > 14u32)
                            && r_dst < 31u32 && (r_dst < 9u32 || r_dst > 14u32)
                            && r_src != r_i && r_src != r_n && r_dst != r_i && r_dst != r_n
                        {
                            let mut fails: Vec<usize> = Vec::new();
                            let mut fail_conds: Vec<u32> = Vec::new();
                            // Guard: r_i < r_n
                            pre.push(0xeb00_001fu32 | (r_n << 16u32) | (r_i << 5u32));
                            fails.push(pre.len()); fail_conds.push(2u32); pre.push(0u32); // b.hs -> lp
                            pre.push(0xcb00_000bu32 | (r_i << 16u32) | (r_n << 5u32));   // sub x11, r_n, r_i
                            pre.push(0xf940_000du32 | (r_dst << 5u32));                  // ldr x13, [r_dst]
                            pre.push(0xf940_000eu32 | (off_w << 10u32) | (r_dst << 5u32)); // ldr x14, [r_dst, #off]
                            pre.push(0x8b0e_01adu32);                                    // add x13, x13, x14 (dst_ptr)
                            pre.push(0x8b00_000cu32 | (r_i << 16u32) | (r_src << 5u32)); // add x12, r_src, r_i (src_ptr)
                            // Wrap guards
                            pre.push(0x8b0b_01a9u32);                                    // add x9, x13, x11 (dst_end)
                            pre.push(0xeb0d_013fu32);                                    // cmp x9, x13
                            fails.push(pre.len()); fail_conds.push(3u32); pre.push(0u32); // b.lo -> lp
                            pre.push(0x8b0b_018au32);                                    // add x10, x12, x11 (src_end)
                            pre.push(0xeb0c_015fu32);                                    // cmp x10, x12
                            fails.push(pre.len()); fail_conds.push(3u32); pre.push(0u32); // b.lo -> lp
                            // Overlap guard #1: [dst_ptr, dst_end) vs [src_ptr, src_end)
                            pre.push(0xeb0c_013fu32);                                    // cmp x9, x12
                            pre.push(0x5400_0069u32);                                    // b.ls +3 (skip cmp+b.hi)
                            pre.push(0xeb0d_015fu32);                                    // cmp x10, x13
                            fails.push(pre.len()); fail_conds.push(8u32); pre.push(0u32); // b.hi -> lp
                            // Overlap guard #2: [dst_ptr, dst_end) vs [r_dst, r_dst + (off_w+1)*8)
                            let dbytes = (off_w + 1u32) * 8u32;
                            pre.push(0x9100_000au32 | (dbytes << 10u32) | (r_dst << 5u32)); // add x10, r_dst, #dbytes
                            pre.push(0xeb00_013fu32 | (r_dst << 16u32));                 // cmp x9, r_dst
                            pre.push(0x5400_0069u32);                                    // b.ls +3
                            pre.push(0xeb0d_015fu32);                                    // cmp x10, x13
                            fails.push(pre.len()); fail_conds.push(8u32); pre.push(0u32); // b.hi -> lp
                            // Commit len & r_i, then bulk copy 16B/8B/1B
                            pre.push(0x8b0b_01ceu32);                                    // add x14, x14, x11
                            pre.push(0xf900_000eu32 | (off_w << 10u32) | (r_dst << 5u32)); // str x14, [r_dst, #off]
                            pre.push(0xaa00_03e0u32 | (r_n << 16u32) | r_i);             // mov r_i, r_n
                            // 16B ldp/stp + 8B + 1B tail (16 insns)
                            pre.push(0xf100_417fu32); // cmp x11, #16
                            pre.push(0x5400_00a3u32); // b.lo +5 (-> L8)
                            pre.push(0xa8c1_2989u32); // ldp x9, x10, [x12], #16
                            pre.push(0xa881_29a9u32); // stp x9, x10, [x13], #16
                            pre.push(0xd100_416bu32); // sub x11, x11, #16
                            pre.push(0x17ff_fffbu32); // b -5 (-> L16)
                            pre.push(0xf100_217fu32); // cmp x11, #8
                            pre.push(0x5400_0083u32); // b.lo +4 (-> L1)
                            pre.push(0xf840_8589u32); // ldr x9, [x12], #8
                            pre.push(0xf800_85a9u32); // str x9, [x13], #8
                            pre.push(0xd100_216bu32); // sub x11, x11, #8
                            pre.push(0xb400_00abu32); // cbz x11, +5 (-> lp)
                            pre.push(0x3840_1589u32); // ldrb w9, [x12], #1
                            pre.push(0x3800_15a9u32); // strb w9, [x13], #1
                            pre.push(0xd100_056bu32); // sub x11, x11, #1
                            pre.push(0x17ff_fffcu32); // b -4 (-> L1)
                            let end_pre = pre.len();
                            for fi in 0usize..fails.len() {
                                let fp = fails[fi];
                                let rel = u32::truncate(end_pre - fp);
                                pre.update(fp, |slot| { *slot = 0x5400_0000u32 | ((rel & 0x7ffffu32) << 5u32) | fail_conds[fi]; });
                            }
                            splice_at = lp;
                            break;
                        }
                    }
                }
            }

            // ---- Idiom 2: Checked byte-push loop (`Vec<u8>::clone` pattern) ----
            if lp + 18usize < m
                && (r_i < 9u32 || r_i > 14u32) && (r_n < 9u32 || r_n > 14u32)
            {
                let w2 = self.words[lp + 2usize];
                if !rel_at[lp + 2usize] && (w2 & 0xffff_fc00u32) == 0xf940_0000u32 {
                    let r_src_s = (w2 >> 5u32) & 31u32;
                    let r_sp0 = w2 & 31u32;
                    if r_src_s < 31u32 && (r_src_s < 9u32 || r_src_s > 14u32) && r_src_s != r_i && r_src_s != r_n {
                        // Match either `add r_sp0, r_sp0, r_i; ldrb r_v, [r_sp0]` (2 insns) OR `ldrb r_v, [r_sp0, r_i]` (1 insn)
                        let mut k_after_load: usize = 0usize;
                        let mut r_v: u32 = 31u32;
                        let w3 = self.words[lp + 3usize];
                        let w4 = self.words[lp + 4usize];
                        if !rel_at[lp + 3usize]
                            && (w3 & 0xffe0_fc00u32) == 0x3860_6800u32
                            && ((w3 >> 5u32) & 31u32) == r_sp0
                            && ((w3 >> 16u32) & 31u32) == r_i
                        {
                            r_v = w3 & 31u32;
                            k_after_load = lp + 4usize;
                        } else if !rel_at[lp + 3usize] && !rel_at[lp + 4usize]
                            && (w3 & 0xffe0_fc00u32) == 0x8b00_0000u32
                            && ((w3 >> 5u32) & 31u32) == r_sp0
                            && ((w3 >> 16u32) & 31u32) == r_i
                            && (w4 & 0xffff_fc00u32) == 0x3940_0000u32
                            && ((w4 >> 5u32) & 31u32) == (w3 & 31u32)
                        {
                            r_v = w4 & 31u32;
                            k_after_load = lp + 5usize;
                        }
                        if k_after_load > 0usize && k_after_load + 14usize < m {
                            let ka = k_after_load;
                            let wa = self.words[ka];     // add r_dst, sp, #S
                            let wb = self.words[ka + 1usize]; // ldr r_c, [sp, #S+8]
                            let wc = self.words[ka + 2usize]; // ldr r_l, [sp, #S+16]
                            let wd = self.words[ka + 3usize]; // cmp r_l, r_c
                            let we = self.words[ka + 4usize]; // b.ne fast
                            if !rel_at[ka] && !rel_at[ka + 1usize] && !rel_at[ka + 2usize] && !rel_at[ka + 3usize] && !rel_at[ka + 4usize]
                                && (wa & 0xffc0_03e0u32) == 0x9100_03e0u32
                                && (wb & 0xffc0_03e0u32) == 0xf940_03e0u32
                                && (wc & 0xffc0_03e0u32) == 0xf940_03e0u32
                                && (wd & 0xffe0_fc1fu32) == 0xeb00_001fu32
                                && (we & 0xff00_001fu32) == 0x5400_0001u32
                            {
                                let r_dst = wa & 31u32;
                                let s_off = (wa >> 10u32) & 0xfffu32;
                                let cap_w = (wb >> 10u32) & 0xfffu32;
                                let len_w = (wc >> 10u32) & 0xfffu32;
                                let r_c = wb & 31u32;
                                let r_l0 = wc & 31u32;
                                let fast_i = br_t[ka + 4usize];
                                if (s_off % 8u32) == 0u32
                                    && s_off < 4000u32
                                    && cap_w == (s_off / 8u32) + 1u32
                                    && len_w == (s_off / 8u32) + 2u32
                                    && ((wd >> 5u32) & 31u32) == r_l0
                                    && ((wd >> 16u32) & 31u32) == r_c
                                    && fast_i > u32::truncate(ka + 4usize).cast_signed()
                                    && (fast_i.cast_unsigned() as usize) + 7usize < m
                                {
                                    let fu = fast_i.cast_unsigned() as usize;
                                    let mut f_ok = true;
                                    for fk in fu..=(fu + 7usize) {
                                        if rel_at[fk] { f_ok = false; break; }
                                    }
                                    if f_ok {
                                        let f0 = self.words[fu];          // ldr r_p, [r_dst]
                                        let f1 = self.words[fu + 1usize]; // ldr r_l, [r_dst, #16]
                                        let f2 = self.words[fu + 2usize]; // strb r_v, [r_p, r_l]
                                        let f3 = self.words[fu + 3usize]; // ldr r_l2, [r_dst, #16]
                                        let f4 = self.words[fu + 4usize]; // add r_l2, r_l2, #1
                                        let f5 = self.words[fu + 5usize]; // str r_l2, [r_dst, #16]
                                        let f6 = self.words[fu + 6usize]; // add r_i, r_i, #1
                                        let f7 = self.words[fu + 7usize]; // b lp
                                        let r_p = f0 & 31u32;
                                        let r_l = f1 & 31u32;
                                        let r_l2 = f3 & 31u32;
                                        let inc_l2 = 0x9100_0400u32 | (r_l2 << 5u32) | r_l2;
                                        let inc_i = 0x9100_0400u32 | (r_i << 5u32) | r_i;
                                        if (f0 & 0xffff_fc00u32) == 0xf940_0000u32
                                            && ((f0 >> 5u32) & 31u32) == r_dst
                                            && (f1 & 0xffc0_0000u32) == 0xf940_0000u32
                                            && ((f1 >> 5u32) & 31u32) == r_dst
                                            && ((f1 >> 10u32) & 0xfffu32) == 2u32
                                            && (f2 & 0xffe0_fc00u32) == 0x3820_6800u32
                                            && (f2 & 31u32) == r_v
                                            && ((f2 >> 5u32) & 31u32) == r_p
                                            && ((f2 >> 16u32) & 31u32) == r_l
                                            && (f3 & 0xffc0_0000u32) == 0xf940_0000u32
                                            && ((f3 >> 5u32) & 31u32) == r_dst
                                            && ((f3 >> 10u32) & 0xfffu32) == 2u32
                                            && f4 == inc_l2
                                            && (f5 & 0xffc0_0000u32) == 0xf900_0000u32
                                            && (f5 & 31u32) == r_l2
                                            && ((f5 >> 5u32) & 31u32) == r_dst
                                            && ((f5 >> 10u32) & 0xfffu32) == 2u32
                                            && f6 == inc_i
                                            && (f7 >> 26u32) == 0x05u32
                                            && br_t[fu + 7usize] == u32::truncate(lp).cast_signed()
                                        {
                                            let ptr_w = s_off / 8u32;
                                            let mut fails: Vec<usize> = Vec::new();
                                            let mut fail_conds: Vec<u32> = Vec::new();
                                            // Guard 1: r_i < r_n
                                            pre.push(0xeb00_001fu32 | (r_n << 16u32) | (r_i << 5u32));
                                            fails.push(pre.len()); fail_conds.push(2u32); pre.push(0u32); // b.hs -> lp
                                            pre.push(0xcb00_000bu32 | (r_i << 16u32) | (r_n << 5u32));   // sub x11, r_n, r_i
                                            // Guard 2: cap >= len && (cap - len) >= rem
                                            pre.push(0xf940_03e9u32 | (cap_w << 10u32));                 // ldr x9, [sp, #S+8]
                                            pre.push(0xf940_03eeu32 | (len_w << 10u32));                 // ldr x14, [sp, #S+16]
                                            pre.push(0xeb0e_013fu32);                                    // cmp x9, x14
                                            fails.push(pre.len()); fail_conds.push(3u32); pre.push(0u32); // b.lo -> lp
                                            pre.push(0xcb0e_0129u32);                                    // sub x9, x9, x14
                                            pre.push(0xeb0b_013fu32);                                    // cmp x9, x11
                                            fails.push(pre.len()); fail_conds.push(3u32); pre.push(0u32); // b.lo -> lp
                                            // Compute dst_ptr = [sp,#S] + len, src_ptr = [r_src_s] + r_i
                                            pre.push(0xf940_03edu32 | (ptr_w << 10u32));                 // ldr x13, [sp, #S]
                                            pre.push(0x8b0e_01adu32);                                    // add x13, x13, x14
                                            pre.push(0xf940_000cu32 | (r_src_s << 5u32));                // ldr x12, [r_src_s]
                                            pre.push(0x8b00_018cu32 | (r_i << 16u32));                   // add x12, x12, r_i
                                            // Wrap guards
                                            pre.push(0x8b0b_01a9u32);                                    // add x9, x13, x11
                                            pre.push(0xeb0d_013fu32);                                    // cmp x9, x13
                                            fails.push(pre.len()); fail_conds.push(3u32); pre.push(0u32); // b.lo -> lp
                                            pre.push(0x8b0b_018au32);                                    // add x10, x12, x11
                                            pre.push(0xeb0c_015fu32);                                    // cmp x10, x12
                                            fails.push(pre.len()); fail_conds.push(3u32); pre.push(0u32); // b.lo -> lp
                                            // Overlap guard #1: dst vs src
                                            pre.push(0xeb0c_013fu32);                                    // cmp x9, x12
                                            pre.push(0x5400_0069u32);                                    // b.ls +3
                                            pre.push(0xeb0d_015fu32);                                    // cmp x10, x13
                                            fails.push(pre.len()); fail_conds.push(8u32); pre.push(0u32); // b.hi -> lp
                                            // Overlap guard #2: dst vs [sp+#S, sp+#S+24)
                                            pre.push(0x9100_03eau32 | (s_off << 10u32));                 // add x10, sp, #S
                                            pre.push(0xeb0a_013fu32);                                    // cmp x9, x10
                                            pre.push(0x5400_0089u32);                                    // b.ls +4 (skip add+cmp+b.hi)
                                            pre.push(0x9100_614au32);                                    // add x10, x10, #24
                                            pre.push(0xeb0d_015fu32);                                    // cmp x10, x13
                                            fails.push(pre.len()); fail_conds.push(8u32); pre.push(0u32); // b.hi -> lp
                                            // Overlap guard #3: dst vs [r_src_s, r_src_s+8)
                                            pre.push(0x9100_200au32 | (r_src_s << 5u32));                // add x10, r_src_s, #8
                                            pre.push(0xeb00_013fu32 | (r_src_s << 16u32));               // cmp x9, r_src_s
                                            pre.push(0x5400_0069u32);                                    // b.ls +3
                                            pre.push(0xeb0d_015fu32);                                    // cmp x10, x13
                                            fails.push(pre.len()); fail_conds.push(8u32); pre.push(0u32); // b.hi -> lp
                                            // Commit len & r_i, then bulk copy 16B/8B/1B
                                            pre.push(0x8b0b_01ceu32);                                    // add x14, x14, x11
                                            pre.push(0xf900_03eeu32 | (len_w << 10u32));                 // str x14, [sp, #S+16]
                                            pre.push(0xaa00_03e0u32 | (r_n << 16u32) | r_i);             // mov r_i, r_n
                                            pre.push(0xf100_417fu32); // cmp x11, #16
                                            pre.push(0x5400_00a3u32); // b.lo +5 (-> L8)
                                            pre.push(0xa8c1_2989u32); // ldp x9, x10, [x12], #16
                                            pre.push(0xa881_29a9u32); // stp x9, x10, [x13], #16
                                            pre.push(0xd100_416bu32); // sub x11, x11, #16
                                            pre.push(0x17ff_fffbu32); // b -5 (-> L16)
                                            pre.push(0xf100_217fu32); // cmp x11, #8
                                            pre.push(0x5400_0083u32); // b.lo +4 (-> L1)
                                            pre.push(0xf840_8589u32); // ldr x9, [x12], #8
                                            pre.push(0xf800_85a9u32); // str x9, [x13], #8
                                            pre.push(0xd100_216bu32); // sub x11, x11, #8
                                            pre.push(0xb400_00abu32); // cbz x11, +5 (-> lp)
                                            pre.push(0x3840_1589u32); // ldrb w9, [x12], #1
                                            pre.push(0x3800_15a9u32); // strb w9, [x13], #1
                                            pre.push(0xd100_056bu32); // sub x11, x11, #1
                                            pre.push(0x17ff_fffcu32); // b -4 (-> L1)
                                            let end_pre = pre.len();
                                            for fi in 0usize..fails.len() {
                                                let fp = fails[fi];
                                                let rel = u32::truncate(end_pre - fp);
                                                pre.update(fp, |slot| { *slot = 0x5400_0000u32 | ((rel & 0x7ffffu32) << 5u32) | fail_conds[fi]; });
                                            }
                                            splice_at = lp;
                                            break;
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }

        if splice_at >= m || pre.len() == 0usize {
            return;
        }
        let plen = u32::truncate(pre.len());
        let mut old_to_new: Vec<u32> = Vec::with_capacity(m + 1usize);
        for i in 0usize..=m {
            if i < splice_at {
                old_to_new.push(u32::truncate(i));
            } else {
                old_to_new.push(u32::truncate(i) + plen);
            }
        }
        let mut out_w: Vec<u32> = Vec::with_capacity(m + pre.len());
        for i in 0usize..m {
            if i == splice_at {
                for pi in 0usize..pre.len() {
                    out_w.push(pre[pi]);
                }
            }
            let mut w = self.words[i];
            let tgt = br_t[i];
            if tgt >= 0i32 && !rel_at[i] {
                let tu = tgt.cast_unsigned() as usize;
                if tu <= m {
                    let new_src = old_to_new[i].cast_signed();
                    let new_tgt = old_to_new[tu].cast_signed();
                    let rel = new_tgt - new_src;
                    if (w >> 26u32) == 0x05u32 {
                        w = 0x1400_0000u32 | (rel.cast_unsigned() & 0x03ff_ffffu32);
                    } else if (w & 0xff00_0010u32) == 0x5400_0000u32 {
                        w = (w & 0xff00_001fu32) | ((rel.cast_unsigned() & 0x7ffffu32) << 5u32);
                    } else if (w & 0x7e00_0000u32) == 0x3400_0000u32 {
                        w = (w & 0xff00_001fu32) | ((rel.cast_unsigned() & 0x7ffffu32) << 5u32);
                    }
                }
            }
            out_w.push(w);
        }
        for ri in 0usize..self.relocs.len() {
            let old_wi = (self.relocs[ri].pc_off / 4u32) as usize;
            if old_wi < m {
                let new_off = old_to_new[old_wi] * 4u32;
                self.relocs.update(ri, |r| { r.pc_off = new_off; });
            }
        }
        self.words = out_w;
    }

    /// Prepends the AAPCS64 prologue (with 4 KiB stack-probe loop when `frame_bytes >= 4096`, plus
    /// callee-saved `x19..x28` saves/restores when promoted) and shifts relocation offsets.
    /// Elides prologue/epilogue completely for pure frameless leaf functions (0 relocs, 0 `sp`/`x29` uses).
    fn finalize_with_prologue(mut self, fid: FunId, frame_bytes: u32) -> EmittedFun with Alloc {
        let saved_pairs = self.peephole_optimize();
        let wn = self.words.len();
        if saved_pairs == 0u32 && self.relocs.len() == 0usize && wn >= 3usize {
            // Check standard epilogue: `mov sp, x29` (0x910003bf), `ldp x29, x30, [sp], #16` (0xa8c17bfd), `ret` (0xd65f03c0)
            if self.words[wn - 3usize] == 0x9100_03bfu32
                && self.words[wn - 2usize] == 0xa8c1_7bfdu32
                && self.words[wn - 1usize] == 0xd65f_03c0u32
            {
                let mut uses_frame = false;
                let body_n = wn - 3usize;
                for i in 0usize..body_n {
                    let w = self.words[i];
                    // Any `blr` (`0xd63f_0000` mask `0xffff_fc1f`) needs lr saved
                    if (w & 0xffff_fc1fu32) == 0xd63f_0000u32 {
                        uses_frame = true;
                        break;
                    }
                    // Any `ldr`/`str` with `rn == 31` (`sp`) or `rn == 29` (`x29`)
                    let rn = (w >> 5u32) & 31u32;
                    let is_ldst_or_add = (w & 0x3b00_0000u32) == 0x3900_0000u32
                        || (w & 0x3a00_0000u32) == 0x2800_0000u32
                        || (w & 0x1f00_0000u32) == 0x1100_0000u32;
                    if is_ldst_or_add && (rn == 31u32 || rn == 29u32) {
                        uses_frame = true;
                        break;
                    }
                    if (w >> 26u32) == 0x25u32 {
                        uses_frame = true;
                        break;
                    }
                }
                if !uses_frame {
                    // Replacing `[wn-3..wn)` (`mov sp, x29; ldp x29, x30, [sp], #16; ret`) with `ret` at `wn-3`
                    // keeps every internal branch targeting `wn-3` landing directly on `ret`!
                    let _ = self.words.pop();
                    let _ = self.words.pop();
                    let _ = self.words.pop();
                    self.words.push(encode_ret());
                    return self.finalize_raw(fid);
                }
            }
        }
        if saved_pairs > 0u32 && wn >= 3usize {
            let _ = self.words.pop();
            let _ = self.words.pop();
            let _ = self.words.pop();
            for p in 0u32..saved_pairs {
                let r1 = 19u32 + p * 2u32;
                let r2 = 20u32 + p * 2u32;
                let off_w = -2i32 * (p.cast_signed() + 1i32);
                if let Result::Ok(w) = encode_stp_ldp(true, 0u32, r1, r2, 29u32, off_w) {
                    self.words.push(w);
                }
            }
            self.words.push(0x9100_03bfu32);
            self.words.push(0xa8c1_7bfdu32);
            self.words.push(0xd65f_03c0u32);
        }
        let aligned = mono_align_up(frame_bytes + saved_pairs * 16u32, 16u32);
        let mut pro: Vec<u32> = Vec::with_capacity(24usize);
        // stp x29, x30, [sp, #-16]!
        if let Result::Ok(w) = encode_stp_ldp(false, 2u32, 29u32, 30u32, 31u32, -2i32) {
            pro.push(w);
        }
        // mov x29, sp (add x29, sp, #0)
        if let Result::Ok(w) = encode_add_sub_imm(W::W64, false, false, 29u32, 31u32, 0u32, false) {
            pro.push(w);
        }
        if aligned > 0u32 && aligned < 4096u32 {
            if let Result::Ok(w) = encode_add_sub_imm(W::W64, true, false, 31u32, 31u32, aligned, false) {
                pro.push(w);
            }
        } else if aligned >= 4096u32 {
            // 4 KiB macOS guard-page stack probe loop (preserves x0..x8; uses x9)
            let _ = emit_mov_imm64(&mut pro, 9u32, aligned as u64);
            let loop_idx = pro.len();
            // sub sp, sp, #1, lsl #12
            if let Result::Ok(w) = encode_add_sub_imm(W::W64, true, false, 31u32, 31u32, 1u32, true) {
                pro.push(w);
            }
            // str xzr, [sp]
            if let Result::Ok(w) = encode_ldst_uoff(W::W64, false, 31u32, 31u32, 0u32) {
                pro.push(w);
            }
            // sub x9, x9, #1, lsl #12
            if let Result::Ok(w) = encode_add_sub_imm(W::W64, true, false, 9u32, 9u32, 1u32, true) {
                pro.push(w);
            }
            // subs xzr, x9, #1, lsl #12  (cmp x9, #4096)
            if let Result::Ok(w) = encode_add_sub_imm(W::W64, true, true, 31u32, 9u32, 1u32, true) {
                pro.push(w);
            }
            // b.cs loop_idx
            let rel = u32::truncate(loop_idx).wrapping_sub(u32::truncate(pro.len())).cast_signed();
            if let Result::Ok(w) = encode_b_cond(A64CondX::Cs, rel) {
                pro.push(w);
            }
            let rem = aligned & 4095u32;
            if rem > 0u32 {
                if let Result::Ok(w) = encode_add_sub_imm(W::W64, true, false, 31u32, 31u32, rem, false) {
                    pro.push(w);
                }
                if let Result::Ok(w) = encode_ldst_uoff(W::W64, false, 31u32, 31u32, 0u32) {
                    pro.push(w);
                }
            }
        }
        // Save promoted callee-saved pairs `[x29, #-16*(p+1)]` (above locals `[sp, #0..frame_bytes)`)
        for p in 0u32..saved_pairs {
            let r1 = 19u32 + p * 2u32;
            let r2 = 20u32 + p * 2u32;
            let off_w = -2i32 * (p.cast_signed() + 1i32);
            if let Result::Ok(w) = encode_stp_ldp(false, 0u32, r1, r2, 29u32, off_w) {
                pro.push(w);
            }
        }

        let pro_bytes = u32::truncate(pro.len()) * 4u32;
        let mut code_bytes: Vec<u8> = Vec::with_capacity((pro.len() + self.words.len()) * 4usize);
        for i in 0usize..pro.len() {
            append_word_le(&mut code_bytes, pro[i]);
        }
        for i in 0usize..self.words.len() {
            append_word_le(&mut code_bytes, self.words[i]);
        }

        let CodeBuf { words, mut relocs, err, sp_slot_hi, sp_slot_root, sp_escaped } = self;
        let _ = (words, err, sp_slot_hi, sp_slot_root, sp_escaped);
        for ri in 0usize..relocs.len() {
            relocs.update(ri, |r| {
                r.pc_off = r.pc_off.wrapping_add(pro_bytes);
            });
        }

        let code_len_u32 = u32::truncate(code_bytes.len());
        let mut blk_offs: Radix<u32> = Radix::new();
        let _ = blk_offs.push(0u32);
        let witness = LayoutWitnessX {
            fid,
            seg_idx: 0u32,
            code_off: 0u32,
            code_len: code_len_u32,
            blk_offsets: blk_offs,
            trap_sites: Tree::new(),
        };
        let frame = FrameLayout {
            is_frameless_leaf: false,
            outgoing_arg_bytes: OUT_AREA,
            frame_bytes: aligned.wrapping_add(16u32),
            needs_probe: aligned >= 4096u32,
            slots: Vec::new(),
            callee_save: CalleeSaveRecordX {
                clobbered_mask: BitSet::empty(),
                saved_mask: BitSet::empty(),
                restored_mask: BitSet::empty(),
                save_slots: Vec::new(),
            },
        };
        EmittedFun {
            fid,
            code: code_bytes,
            relocs,
            witness,
            trap_table: TrapTable::new(),
            frame,
        }
    }

    /// Finalizes a function with an un-elided AAPCS64 frame prologue (skipping instruction-deleting
    /// peephole passes so every recorded call-site `bl` word index and `[sp + slot]` offset remains
    /// bit-exact) and returns both `EmittedFun` and its generic `FunFrameLayout`.
    fn finalize_with_prologue_and_layout(
        self,
        fid: FunId,
        frame_bytes: u32,
        sym_name: String,
        fn_path: String,
        raw_call_sites: Vec<RawCallSite>,
    ) -> (EmittedFun, FunFrameLayout) with Alloc {
        let aligned = mono_align_up(frame_bytes, 16u32);
        let mut pro: Vec<u32> = Vec::with_capacity(24usize);
        // stp x29, x30, [sp, #-16]!
        if let Result::Ok(w) = encode_stp_ldp(false, 2u32, 29u32, 30u32, 31u32, -2i32) {
            pro.push(w);
        }
        // mov x29, sp (add x29, sp, #0)
        if let Result::Ok(w) = encode_add_sub_imm(W::W64, false, false, 29u32, 31u32, 0u32, false) {
            pro.push(w);
        }
        if aligned > 0u32 && aligned < 4096u32 {
            if let Result::Ok(w) = encode_add_sub_imm(W::W64, true, false, 31u32, 31u32, aligned, false) {
                pro.push(w);
            }
        } else if aligned >= 4096u32 {
            // 4 KiB macOS guard-page stack probe loop (preserves x0..x8; uses x9)
            let _ = emit_mov_imm64(&mut pro, 9u32, aligned as u64);
            let loop_idx = pro.len();
            if let Result::Ok(w) = encode_add_sub_imm(W::W64, true, false, 31u32, 31u32, 1u32, true) {
                pro.push(w);
            }
            if let Result::Ok(w) = encode_ldst_uoff(W::W64, false, 31u32, 31u32, 0u32) {
                pro.push(w);
            }
            if let Result::Ok(w) = encode_add_sub_imm(W::W64, true, false, 9u32, 9u32, 1u32, true) {
                pro.push(w);
            }
            if let Result::Ok(w) = encode_add_sub_imm(W::W64, true, true, 31u32, 9u32, 1u32, true) {
                pro.push(w);
            }
            let rel = u32::truncate(loop_idx).wrapping_sub(u32::truncate(pro.len())).cast_signed();
            if let Result::Ok(w) = encode_b_cond(A64CondX::Cs, rel) {
                pro.push(w);
            }
            let rem = aligned & 4095u32;
            if rem > 0u32 {
                if let Result::Ok(w) = encode_add_sub_imm(W::W64, true, false, 31u32, 31u32, rem, false) {
                    pro.push(w);
                }
                if let Result::Ok(w) = encode_ldst_uoff(W::W64, false, 31u32, 31u32, 0u32) {
                    pro.push(w);
                }
            }
        }

        let pro_bytes = u32::truncate(pro.len()) * 4u32;
        let mut code_bytes: Vec<u8> = Vec::with_capacity((pro.len() + self.words.len()) * 4usize);
        for i in 0usize..pro.len() {
            append_word_le(&mut code_bytes, pro[i]);
        }
        for i in 0usize..self.words.len() {
            append_word_le(&mut code_bytes, self.words[i]);
        }

        let CodeBuf { words, mut relocs, err, sp_slot_hi, sp_slot_root, sp_escaped } = self;
        let _ = (words, err, sp_slot_hi, sp_slot_root, sp_escaped);
        for ri in 0usize..relocs.len() {
            relocs.update(ri, |r| {
                r.pc_off = r.pc_off.wrapping_add(pro_bytes);
            });
        }

        let code_len_u32 = u32::truncate(code_bytes.len());
        let total_frame_bytes = aligned.wrapping_add(16u32);
        let mut call_sites: Vec<CallSiteFrameInfo> = Vec::with_capacity(raw_call_sites.len());
        for ci in 0usize..raw_call_sites.len() {
            let rcs = &raw_call_sites[ci];
            let ret_pc_off = pro_bytes.wrapping_add(
                u32::truncate(rcs.bl_word_idx).wrapping_add(1u32).wrapping_mul(4u32),
            );
            let mut live_slots: Vec<LiveSlotInfo> = Vec::with_capacity(rcs.slots.len());
            for si in 0usize..rcs.slots.len() {
                let rs = &rcs.slots[si];
                let fp_offset = rs.slot.cast_signed().wrapping_sub(aligned.cast_signed());
                live_slots.push(LiveSlotInfo {
                    fp_offset,
                    size_bytes: rs.size,
                    type_path: rs.type_path.clone(),
                });
            }
            call_sites.push(CallSiteFrameInfo {
                ret_pc_off,
                frame_bytes: total_frame_bytes,
                saved_fp_lr_off: 0i32,
                callee_save_offs: Vec::new(),
                live_slots,
            });
        }
        let fun_layout = FunFrameLayout {
            sym_name,
            fn_path,
            code_bytes: code_len_u32,
            frame_bytes: total_frame_bytes,
            call_sites,
        };

        let mut blk_offs: Radix<u32> = Radix::new();
        let _ = blk_offs.push(0u32);
        let witness = LayoutWitnessX {
            fid,
            seg_idx: 0u32,
            code_off: 0u32,
            code_len: code_len_u32,
            blk_offsets: blk_offs,
            trap_sites: Tree::new(),
        };
        let frame = FrameLayout {
            is_frameless_leaf: false,
            outgoing_arg_bytes: OUT_AREA,
            frame_bytes: total_frame_bytes,
            needs_probe: aligned >= 4096u32,
            slots: Vec::new(),
            callee_save: CalleeSaveRecordX {
                clobbered_mask: BitSet::empty(),
                saved_mask: BitSet::empty(),
                restored_mask: BitSet::empty(),
                save_slots: Vec::new(),
            },
        };
        let ef = EmittedFun {
            fid,
            code: code_bytes,
            relocs,
            witness,
            trap_table: TrapTable::new(),
            frame,
        };
        (ef, fun_layout)
    }
}

fn invert_cond(c: A64CondX) -> A64CondX {
    match c {
        A64CondX::Eq => A64CondX::Ne,
        A64CondX::Ne => A64CondX::Eq,
        A64CondX::Cs => A64CondX::Cc,
        A64CondX::Cc => A64CondX::Cs,
        A64CondX::Mi => A64CondX::Pl,
        A64CondX::Pl => A64CondX::Mi,
        A64CondX::Vs => A64CondX::Vc,
        A64CondX::Vc => A64CondX::Vs,
        A64CondX::Hi => A64CondX::Ls,
        A64CondX::Ls => A64CondX::Hi,
        A64CondX::Ge => A64CondX::Lt,
        A64CondX::Lt => A64CondX::Ge,
        A64CondX::Gt => A64CondX::Le,
        A64CondX::Le => A64CondX::Gt,
        A64CondX::Al => A64CondX::Al,
    }
}

fn scalar_w_for_size(sz: u32) -> W {
    if sz <= 1u32 {
        W::W8
    } else if sz <= 2u32 {
        W::W16
    } else if sz <= 4u32 {
        W::W32
    } else {
        W::W64
    }
}

fn alu_w_for_ty(tys: &MonoTyArena, ty_id: u32) -> W {
    let bits = tys.int_bits(ty_id);
    if bits <= 32u32 { W::W32 } else { W::W64 }
}

// ---- Module-Wide Lowering State (`LowerModule`) -----------------------------------------------------

/// Holds the monomorphization worklist, deduplicated rodata, extern table, and emitted functions.
pub struct LowerModule {
    pub wl: MonoWorklist,
    pub rodata: Vec<u8>,
    pub rodata_map: HashMap<String, u32>,
    pub ext_names: Vec<String>,
    pub ext_map: HashMap<String, u64>,
    pub emitted_funs: Vec<EmittedFun>,
    pub emitted_syms: Vec<String>,
    pub eff_tags: HashMap<String, u64>,
    pub closure_ty: u32,
    pub next_helper_seq: u64,
    pub first_err: String,
    pub record_layouts: bool,
    pub frame_layouts: Vec<FunFrameLayout>,
}

impl Drop for LowerModule {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let LowerModule {
            wl,
            rodata,
            rodata_map,
            ext_names,
            ext_map,
            emitted_funs,
            emitted_syms,
            eff_tags,
            closure_ty: _,
            next_helper_seq: _,
            first_err,
            record_layouts: _,
            frame_layouts,
        } = self;
        let _ = (
            wl,
            rodata,
            rodata_map,
            ext_names,
            ext_map,
            emitted_funs,
            emitted_syms,
            eff_tags,
            first_err,
            frame_layouts,
        );
    }
}

impl LowerModule {
    fn new() -> LowerModule with Alloc {
        let mut wl = MonoWorklist::new();
        let mut cl_elems: Vec<u32> = Vec::with_capacity(2usize);
        cl_elems.push(TY_U64);
        cl_elems.push(TY_U64);
        let closure_ty = wl.tys.intern(MonoTy::Tuple(cl_elems));

        let mut rodata: Vec<u8> = Vec::with_capacity(4096usize);
        // Reserve 16 zero bytes at offset 0 so empty string literals point to valid NUL-terminated memory
        for _ in 0usize..16usize {
            rodata.push(0u8);
        }
        let mut rodata_map: HashMap<String, u32> = HashMap::with_capacity(256usize);
        let _ = rodata_map.insert(String::new(), 0u32);

        let mut ext_names: Vec<String> = Vec::with_capacity(48usize);
        let mut ext_map: HashMap<String, u64> = HashMap::with_capacity(64usize);
        let fixed_exts = [
            "__tl_rodata",
            "memcpy",
            "memmove",
            "memset",
            "memcmp",
            "tl_a64_fail_is_active",
            "tl_a64_alloc_bytes",
            "tl_a64_try_alloc_bytes",
            "tl_a64_dealloc_bytes",
            "tl_a64_realloc_bytes",
            "tl_a64_trap",
            "tl_a64_eff_push",
            "tl_a64_eff_pop",
            "tl_a64_eff_dispatch",
            "tl_a64_fail_push",
            "tl_a64_fail_pop",
            "tl_a64_fail_throw",
            "tl_a64_sys_write",
            "tl_a64_sys_read",
            "tl_a64_sys_close",
            "tl_a64_sys_openat",
            "tl_a64_sys_open",
            "tl_a64_sys_fstat",
            "tl_a64_rt_mkdirat",
            "tl_a64_rt_unlinkat",
            "tl_a64_rt_renameat",
            "tl_a64_rt_readdir",
            "tl_a64_rt_getcwd",
            "tl_a64_rt_current_exe",
            "tl_a64_sys_clock_gettime",
            "tl_a64_sys_getrlimit",
            "tl_a64_sys_getrandom",
            "tl_a64_sys_mmap",
            "tl_a64_sys_munmap",
            "tl_a64_sys_exit",
            "tl_a64_rt_argv",
            "tl_a64_rt_envp",
            "tl_a64_rt_exec",
            "tl_a64_fail_take_caught",
        ];
        for i in 0usize..fixed_exts.len() {
            let s = String::from_str(fixed_exts[i]);
            let _ = ext_map.insert(s.clone(), i as u64);
            ext_names.push(s);
        }

        LowerModule {
            wl,
            rodata,
            rodata_map,
            ext_names,
            ext_map,
            emitted_funs: Vec::with_capacity(256usize),
            emitted_syms: Vec::with_capacity(256usize),
            eff_tags: HashMap::with_capacity(32usize),
            closure_ty,
            next_helper_seq: 0u64,
            first_err: String::new(),
            record_layouts: false,
            frame_layouts: Vec::new(),
        }
    }

    fn record_err(&mut self, msg: &str) with Alloc {
        if self.first_err.is_empty() {
            self.first_err = String::from_str(msg);
        }
    }

    fn intern_extern(&mut self, name: &str) -> u64 with Alloc {
        let key = String::from_str(name);
        if let Option::Some(id) = self.ext_map.get(&key) {
            return *id;
        }
        let id = self.ext_names.len() as u64;
        self.ext_names.push(key.clone());
        let _ = self.ext_map.insert(key, id);
        id
    }

    fn intern_rodata(&mut self, bytes: Vec<u8>) -> u32 with Alloc {
        let mut key = String::with_capacity(bytes.len() * 2usize);
        let hex = b"0123456789abcdef";
        for i in 0usize..bytes.len() {
            let b = bytes[i];
            key.push(hex[(b >> 4u32) as usize] as char);
            key.push(hex[(b & 0xfu8) as usize] as char);
        }
        if let Option::Some(off) = self.rodata_map.get(&key) {
            return *off;
        }
        // Align to 8 bytes
        while (self.rodata.len() % 8usize) != 0usize
            decreases 8usize - (self.rodata.len() % 8usize)
        {
            self.rodata.push(0u8);
        }
        let off = u32::truncate(self.rodata.len());
        self.rodata.extend_from_slice(bytes.as_slice());
        self.rodata.push(0u8);
        let _ = self.rodata_map.insert(key, off);
        off
    }

    fn eff_op_tag(&mut self, key: &str) -> u64 with Alloc {
        let k = String::from_str(key);
        if let Option::Some(t) = self.eff_tags.get(&k) {
            return *t;
        }
        let h = fnv1a_64(key);
        let _ = self.eff_tags.insert(k, h);
        h
    }

    fn alloc_helper_fid(&mut self, prefix: &str) -> (FunId, String) with Alloc {
        let fid = FunId::from_raw(self.wl.next_fid);
        self.wl.next_fid += 1u64;
        let seq = self.next_helper_seq;
        self.next_helper_seq += 1u64;
        let mut sym = String::from_str(prefix);
        mono_push_u64_dec(&mut sym, seq);
        (fid, sym)
    }

    fn push_emitted(&mut self, ef: EmittedFun, sym: String) with Alloc {
        self.emitted_funs.push(ef);
        self.emitted_syms.push(sym);
    }
}

// ---- Scalar ALU, Extension, Cast & Compare Helpers --------------------------------------------------

fn emit_norm_scalar(cb: &mut CodeBuf, tys: &MonoTyArena, ty_id: u32, rd: u32) with Alloc {
    if ty_id == TY_BOOL {
        cb.push_res(encode_bitfield(W::W32, false, rd, rd, 0u32, 7u32), "a64_lower: norm_bool");
    } else if ty_id == TY_U8 {
        cb.push_res(encode_extend(W::W8, false, rd, rd), "a64_lower: uxtb");
    } else if ty_id == TY_U16 {
        cb.push_res(encode_extend(W::W16, false, rd, rd), "a64_lower: uxth");
    } else if ty_id == TY_U32 || ty_id == TY_CHAR {
        cb.push_res(encode_extend(W::W32, false, rd, rd), "a64_lower: uxtw");
    } else if ty_id == TY_I8 {
        cb.push_res(encode_extend(W::W8, true, rd, rd), "a64_lower: sxtb");
    } else if ty_id == TY_I16 {
        cb.push_res(encode_extend(W::W16, true, rd, rd), "a64_lower: sxth");
    } else if ty_id == TY_I32 {
        cb.push_res(encode_extend(W::W32, true, rd, rd), "a64_lower: sxtw");
    }
    let _ = tys;
}

/// Emits scalar binary op: `rd = rn <op> rm` for concrete integer/bool/char type `ty_id`.
/// May clobber `x11, x12`.
fn emit_scalar_binop(
    cb: &mut CodeBuf,
    tys: &MonoTyArena,
    ty_id: u32,
    op: BinOp,
    rd: u32,
    rn: u32,
    rm: u32,
) with Alloc {
    let signed = tys.is_signed(ty_id);
    let bits = tys.int_bits(ty_id);
    let w = if bits <= 32u32 { W::W32 } else { W::W64 };
    let is_cmp = match op {
        BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => true,
        _ => false,
    };
    if is_cmp {
        if bits < 32u32 {
            emit_norm_scalar(cb, tys, ty_id, rn);
            emit_norm_scalar(cb, tys, ty_id, rm);
        }
        let cw = if bits == 32u32 || (bits < 32u32 && !signed) { W::W32 } else { W::W64 };
        cb.emit_cmp_reg(cw, rn, rm);
        let cond = match op {
            BinOp::Eq => A64CondX::Eq,
            BinOp::Ne => A64CondX::Ne,
            BinOp::Lt => if signed { A64CondX::Lt } else { A64CondX::Cc },
            BinOp::Le => if signed { A64CondX::Le } else { A64CondX::Ls },
            BinOp::Gt => if signed { A64CondX::Gt } else { A64CondX::Hi },
            BinOp::Ge => if signed { A64CondX::Ge } else { A64CondX::Cs },
            _ => A64CondX::Eq,
        };
        cb.emit_cset(rd, cond);
        return;
    }

    let need_norm_after_w = bits < 32u32 || (bits == 32u32 && signed);
    match op {
        BinOp::Add => {
            cb.push_res(encode_alu_reg(w, Bin::Add, false, rd, rn, rm), "a64_lower: add");
            if need_norm_after_w { emit_norm_scalar(cb, tys, ty_id, rd); }
        }
        BinOp::Sub => {
            cb.push_res(encode_alu_reg(w, Bin::Sub, false, rd, rn, rm), "a64_lower: sub");
            if need_norm_after_w { emit_norm_scalar(cb, tys, ty_id, rd); }
        }
        BinOp::Mul => {
            cb.push_res(encode_alu_reg(w, Bin::Mul, false, rd, rn, rm), "a64_lower: mul");
            if need_norm_after_w { emit_norm_scalar(cb, tys, ty_id, rd); }
        }
        BinOp::Div => {
            if bits < 32u32 {
                emit_norm_scalar(cb, tys, ty_id, rn);
                emit_norm_scalar(cb, tys, ty_id, rm);
            }
            cb.push_res(encode_alu_reg_signed(w, Bin::Div, signed, false, rd, rn, rm), "a64_lower: div");
            if need_norm_after_w { emit_norm_scalar(cb, tys, ty_id, rd); }
        }
        BinOp::Rem => {
            if bits < 32u32 {
                emit_norm_scalar(cb, tys, ty_id, rn);
                emit_norm_scalar(cb, tys, ty_id, rm);
            }
            cb.push_res(encode_alu_reg_signed(w, Bin::Div, signed, false, 11u32, rn, rm), "a64_lower: rem_div");
            cb.push_res(encode_madd_msub(w, true, rd, 11u32, rm, rn), "a64_lower: rem_msub");
            if need_norm_after_w { emit_norm_scalar(cb, tys, ty_id, rd); }
        }
        BinOp::BitAnd => {
            cb.push_res(encode_alu_reg(w, Bin::And, false, rd, rn, rm), "a64_lower: and");
            if need_norm_after_w { emit_norm_scalar(cb, tys, ty_id, rd); }
        }
        BinOp::BitOr => {
            cb.push_res(encode_alu_reg(w, Bin::Or, false, rd, rn, rm), "a64_lower: orr");
            if need_norm_after_w { emit_norm_scalar(cb, tys, ty_id, rd); }
        }
        BinOp::BitXor => {
            cb.push_res(encode_alu_reg(w, Bin::Xor, false, rd, rn, rm), "a64_lower: eor");
            if need_norm_after_w { emit_norm_scalar(cb, tys, ty_id, rd); }
        }
        BinOp::Shl => {
            if bits < 32u32 {
                cb.emit_mov_imm64_val(11u32, (bits - 1u32) as u64);
                cb.push_res(encode_alu_reg(W::W32, Bin::And, false, 11u32, rm, 11u32), "a64_lower: shl_mask");
                cb.push_res(encode_alu_reg(W::W32, Bin::Shl, false, rd, rn, 11u32), "a64_lower: shl_sub");
            } else {
                cb.push_res(encode_alu_reg(w, Bin::Shl, false, rd, rn, rm), "a64_lower: shl");
            }
            if need_norm_after_w { emit_norm_scalar(cb, tys, ty_id, rd); }
        }
        BinOp::Shr => {
            if bits < 32u32 {
                emit_norm_scalar(cb, tys, ty_id, rn);
                cb.emit_mov_imm64_val(11u32, (bits - 1u32) as u64);
                cb.push_res(encode_alu_reg(W::W32, Bin::And, false, 11u32, rm, 11u32), "a64_lower: shr_mask");
                cb.push_res(
                    encode_alu_reg_signed(W::W32, Bin::Shr, signed, false, rd, rn, 11u32),
                    "a64_lower: shr_sub",
                );
            } else {
                cb.push_res(
                    encode_alu_reg_signed(w, Bin::Shr, signed, false, rd, rn, rm),
                    "a64_lower: shr",
                );
            }
            if need_norm_after_w { emit_norm_scalar(cb, tys, ty_id, rd); }
        }
        _ => {
            cb.emit_mov_imm64_val(rd, 0u64);
        }
    }
}

fn emit_scalar_cast(
    cb: &mut CodeBuf,
    tys: &MonoTyArena,
    from_ty: u32,
    to_ty: u32,
    rd: u32,
) with Alloc {
    if from_ty == to_ty {
        return;
    }
    if tys.is_signed(from_ty) {
        emit_norm_scalar(cb, tys, from_ty, rd);
    } else if from_ty == TY_U8 || from_ty == TY_U16 || from_ty == TY_U32 || from_ty == TY_BOOL || from_ty == TY_CHAR {
        emit_norm_scalar(cb, tys, from_ty, rd);
    }
    emit_norm_scalar(cb, tys, to_ty, rd);
}

// ---- Specialized Lowering for Primitives, Syscalls, FFI, ExtOps & Derives ---------------------------

fn parse_prim_split(tag: &str) -> (String, String) with Alloc {
    let bs = tag.as_bytes();
    for i in 0usize..bs.len() {
        if bs[i] == b'.' {
            let mut a = String::with_capacity(i);
            for j in 0usize..i {
                a.push(bs[j] as char);
            }
            let mut b = String::with_capacity(bs.len() - i - 1usize);
            for j in (i + 1usize)..bs.len() {
                b.push(bs[j] as char);
            }
            return (a, b);
        }
    }
    (String::from_str(tag), String::new())
}

/// The primitive an `as` target names itself, by any path or `use` name. An alias is not read
/// through: the cast is refused rather than skipped.
fn a64_cast_target(prog: &MonoProgram, file_idx: usize, target: &Vec<PathSegKind>) -> Option<u32> with Alloc {
    let src = prog.file_src(file_idx);
    let mut segs: Vec<String> = Vec::with_capacity(target.len());
    for i in 0usize..target.len() {
        segs.push(mono_path_seg_str(src, target[i]));
    }
    let to = named_prim(prog, file_idx, &segs);
    if to == TY_UNIT { Option::None } else { Option::Some(to) }
}

fn prim_prefix_to_ty(prefix: &str) -> Option<u32> {
    if prefix == "u8" {
        Option::Some(TY_U8)
    } else if prefix == "u16" {
        Option::Some(TY_U16)
    } else if prefix == "u32" {
        Option::Some(TY_U32)
    } else if prefix == "u64" {
        Option::Some(TY_U64)
    } else if prefix == "usize" {
        Option::Some(TY_USIZE)
    } else if prefix == "i8" {
        Option::Some(TY_I8)
    } else if prefix == "i16" {
        Option::Some(TY_I16)
    } else if prefix == "i32" {
        Option::Some(TY_I32)
    } else if prefix == "i64" {
        Option::Some(TY_I64)
    } else if prefix == "isize" {
        Option::Some(TY_ISIZE)
    } else if prefix == "bool" {
        Option::Some(TY_BOOL)
    } else if prefix == "char" {
        Option::Some(TY_CHAR)
    } else {
        Option::None
    }
}

fn lookup_ty_subst(sub: &Vec<(String, u32)>, name: &str) -> Option<u32> {
    for i in 0usize..sub.len() {
        if sub[i].0.as_str() == name {
            return Option::Some(sub[i].1);
        }
    }
    Option::None
}

fn lookup_const_subst(sub: &Vec<(String, u64)>, name: &str) -> Option<u64> {
    for i in 0usize..sub.len() {
        if sub[i].0.as_str() == name {
            return Option::Some(sub[i].1);
        }
    }
    Option::None
}

/// Emits a tiny thunk that forwards a call to an external symbol `ext_id`.
fn emit_tail_ext_thunk(fid: FunId, ext_id: u64) -> EmittedFun with Alloc {
    let mut cb = CodeBuf::new();
    cb.push_res(encode_stp_ldp(false, 2u32, 29u32, 30u32, 31u32, -2i32), "thunk: stp");
    cb.push_res(encode_add_sub_imm(W::W64, false, false, 29u32, 31u32, 0u32, false), "thunk: fp");
    cb.emit_bl_ext(ext_id);
    cb.push_res(encode_stp_ldp(true, 1u32, 29u32, 30u32, 31u32, 2i32), "thunk: ldp");
    cb.push(encode_ret());
    cb.finalize_raw(fid)
}

fn emit_scalar_prim_fn(
    tys: &MonoTyArena,
    fid: FunId,
    ty_id: u32,
    op: &str,
    src_ty_opt: Option<u32>,
    ret_ty: u32,
) -> EmittedFun with Alloc {
    let mut cb = CodeBuf::new();
    if op == "eq" {
        emit_scalar_binop(&mut cb, tys, ty_id, BinOp::Eq, 0u32, 0u32, 1u32);
    } else if op == "ne" {
        emit_scalar_binop(&mut cb, tys, ty_id, BinOp::Ne, 0u32, 0u32, 1u32);
    } else if op == "lt" {
        emit_scalar_binop(&mut cb, tys, ty_id, BinOp::Lt, 0u32, 0u32, 1u32);
    } else if op == "le" {
        emit_scalar_binop(&mut cb, tys, ty_id, BinOp::Le, 0u32, 0u32, 1u32);
    } else if op == "not" {
        cb.emit_cmp_imm(W::W32, 0u32, 0u32);
        cb.emit_cset(0u32, A64CondX::Eq);
    } else if op == "bitnot" {
        let w = alu_w_for_ty(tys, ty_id);
        cb.push_res(encode_movn(w, 10u32, 0u16, 0u32), "bitnot: movn");
        cb.push_res(encode_alu_reg(w, Bin::Xor, false, 0u32, 0u32, 10u32), "bitnot: eor");
        emit_norm_scalar(&mut cb, tys, ty_id, 0u32);
    } else if op == "bitand" {
        emit_scalar_binop(&mut cb, tys, ty_id, BinOp::BitAnd, 0u32, 0u32, 1u32);
    } else if op == "bitor" {
        emit_scalar_binop(&mut cb, tys, ty_id, BinOp::BitOr, 0u32, 0u32, 1u32);
    } else if op == "bitxor" {
        emit_scalar_binop(&mut cb, tys, ty_id, BinOp::BitXor, 0u32, 0u32, 1u32);
    } else if op == "add_chk" || op == "wrapping_add" {
        emit_scalar_binop(&mut cb, tys, ty_id, BinOp::Add, 0u32, 0u32, 1u32);
    } else if op == "sub_chk" || op == "wrapping_sub" {
        emit_scalar_binop(&mut cb, tys, ty_id, BinOp::Sub, 0u32, 0u32, 1u32);
    } else if op == "mul_chk" || op == "wrapping_mul" {
        emit_scalar_binop(&mut cb, tys, ty_id, BinOp::Mul, 0u32, 0u32, 1u32);
    } else if op == "div_chk" || op == "wrapping_div" {
        emit_scalar_binop(&mut cb, tys, ty_id, BinOp::Div, 0u32, 0u32, 1u32);
    } else if op == "rem_chk" || op == "wrapping_rem" {
        emit_scalar_binop(&mut cb, tys, ty_id, BinOp::Rem, 0u32, 0u32, 1u32);
    } else if op == "neg_chk" || op == "wrapping_neg" {
        let w = alu_w_for_ty(tys, ty_id);
        cb.push_res(encode_alu_reg(w, Bin::Sub, false, 0u32, 31u32, 0u32), "neg: sub");
        emit_norm_scalar(&mut cb, tys, ty_id, 0u32);
    } else if op == "shl_chk" || op == "wrapping_shl" {
        emit_scalar_binop(&mut cb, tys, ty_id, BinOp::Shl, 0u32, 0u32, 1u32);
    } else if op == "shr_chk" || op == "wrapping_shr" {
        emit_scalar_binop(&mut cb, tys, ty_id, BinOp::Shr, 0u32, 0u32, 1u32);
    } else if op == "widen"
        || op == "narrow"
        || op == "truncate"
        || op == "cast_signed"
        || op == "cast_unsigned"
        || op == "wrap_to_u8"
        || op == "wrap_to_u32"
        || op == "wrap_to_u64"
    {
        let src_ty = match src_ty_opt {
            Option::Some(t) => t,
            Option::None => ty_id,
        };
        emit_scalar_cast(&mut cb, tys, src_ty, ret_ty, 0u32);
    } else {
        cb.emit_mov_imm64_val(0u32, 1u64);
        cb.emit_bl_ext(EXT_TRAP);
    }
    cb.push(encode_ret());
    cb.finalize_raw(fid)
}

/// Emits a `ptr.load` / `ptr.store` / `mem::replace` / `mem::swap` primitive cleanly for ANY type size.
fn emit_ptr_load_fn(fid: FunId, sz: u32) -> EmittedFun with Alloc {
    let mut cb = CodeBuf::new();
    if sz == 0u32 {
        cb.push(encode_ret());
        return cb.finalize_raw(fid);
    }
    if sz == 1u32 || sz == 2u32 || sz == 4u32 || sz == 8u32 {
        cb.emit_load_off(scalar_w_for_size(sz), 0u32, 0u32, 0u32);
        cb.push(encode_ret());
        return cb.finalize_raw(fid);
    }
    if sz == 16u32 {
        cb.emit_load_off(W::W64, 1u32, 0u32, 8u32);
        cb.emit_load_off(W::W64, 0u32, 0u32, 0u32);
        cb.push(encode_ret());
        return cb.finalize_raw(fid);
    }
    // General frame for odd 3/5/6/7, 9..15, or >16 bytes
    if sz <= 16u32 {
        cb.emit_mov_reg_val(W::W64, 9u32, 0u32);
        cb.emit_store_off(W::W64, 31u32, 31u32, 0u32);
        cb.emit_store_off(W::W64, 31u32, 31u32, 8u32);
        cb.emit_memcpy_const(31u32, 0u32, 9u32, 0u32, sz);
        cb.emit_load_off(W::W64, 0u32, 31u32, 0u32);
        if sz > 8u32 {
            cb.emit_load_off(W::W64, 1u32, 31u32, 8u32);
        }
        cb.push_res(encode_add_sub_imm(W::W64, false, false, 31u32, 29u32, 0u32, false), "load: epi_sp");
        cb.push_res(encode_stp_ldp(true, 1u32, 29u32, 30u32, 31u32, 2i32), "load: ldp");
        cb.push(encode_ret());
        return cb.finalize_with_prologue(fid, 32u32);
    }
    // sz > 16: copy from [x0] into [x8]
    cb.emit_mov_reg_val(W::W64, 9u32, 0u32);
    cb.emit_mov_reg_val(W::W64, 10u32, 8u32);
    cb.emit_memcpy_const(10u32, 0u32, 9u32, 0u32, sz);
    cb.push_res(encode_add_sub_imm(W::W64, false, false, 31u32, 29u32, 0u32, false), "load_big: sp");
    cb.push_res(encode_stp_ldp(true, 1u32, 29u32, 30u32, 31u32, 2i32), "load_big: ldp");
    cb.push(encode_ret());
    cb.finalize_with_prologue(fid, 16u32)
}

fn emit_ptr_store_fn(fid: FunId, sz: u32) -> EmittedFun with Alloc {
    let mut cb = CodeBuf::new();
    if sz == 0u32 {
        cb.push(encode_ret());
        return cb.finalize_raw(fid);
    }
    if sz == 1u32 || sz == 2u32 || sz == 4u32 || sz == 8u32 {
        cb.emit_store_off(scalar_w_for_size(sz), 1u32, 0u32, 0u32);
        cb.push(encode_ret());
        return cb.finalize_raw(fid);
    }
    if sz == 16u32 {
        cb.emit_store_off(W::W64, 1u32, 0u32, 0u32);
        cb.emit_store_off(W::W64, 2u32, 0u32, 8u32);
        cb.push(encode_ret());
        return cb.finalize_raw(fid);
    }
    if sz <= 16u32 {
        cb.emit_mov_reg_val(W::W64, 9u32, 0u32);
        cb.emit_store_off(W::W64, 1u32, 31u32, 0u32);
        if sz > 8u32 {
            cb.emit_store_off(W::W64, 2u32, 31u32, 8u32);
        }
        cb.emit_memcpy_const(9u32, 0u32, 31u32, 0u32, sz);
        cb.push_res(encode_add_sub_imm(W::W64, false, false, 31u32, 29u32, 0u32, false), "store: sp");
        cb.push_res(encode_stp_ldp(true, 1u32, 29u32, 30u32, 31u32, 2i32), "store: ldp");
        cb.push(encode_ret());
        return cb.finalize_with_prologue(fid, 32u32);
    }
    // sz > 16: x0 = dst, x1 = src_ptr
    cb.emit_mov_reg_val(W::W64, 9u32, 0u32);
    cb.emit_mov_reg_val(W::W64, 10u32, 1u32);
    cb.emit_memcpy_const(9u32, 0u32, 10u32, 0u32, sz);
    cb.push_res(encode_add_sub_imm(W::W64, false, false, 31u32, 29u32, 0u32, false), "store_big: sp");
    cb.push_res(encode_stp_ldp(true, 1u32, 29u32, 30u32, 31u32, 2i32), "store_big: ldp");
    cb.push(encode_ret());
    cb.finalize_with_prologue(fid, 16u32)
}

fn emit_mem_replace_fn(fid: FunId, sz: u32) -> EmittedFun with Alloc {
    let mut cb = CodeBuf::new();
    if sz == 0u32 {
        cb.push(encode_ret());
        return cb.finalize_raw(fid);
    }
    // Frameless fast paths (ZERO stack frame!) for scalar 1/2/4/8B, 16B, and 17..=64B composites!
    if sz == 1u32 || sz == 2u32 || sz == 4u32 || sz == 8u32 {
        let sw = scalar_w_for_size(sz);
        cb.emit_load_off(sw, 9u32, 0u32, 0u32);
        cb.emit_store_off(sw, 1u32, 0u32, 0u32);
        cb.emit_mov_reg_val(W::W64, 0u32, 9u32);
        cb.push(encode_ret());
        return cb.finalize_raw(fid);
    }
    if sz == 16u32 {
        cb.push_res(encode_stp_ldp(true, 0u32, 9u32, 10u32, 0u32, 0i32), "rep16: ldp");
        cb.push_res(encode_stp_ldp(false, 0u32, 1u32, 2u32, 0u32, 0i32), "rep16: stp");
        cb.emit_mov_reg_val(W::W64, 0u32, 9u32);
        cb.emit_mov_reg_val(W::W64, 1u32, 10u32);
        cb.push(encode_ret());
        return cb.finalize_raw(fid);
    }
    if sz > 16u32 && sz <= 64u32 {
        // Copy *dest (x0) -> *ret_ptr (x8), then *src (x1) -> *dest (x0) using only x15/x16!
        cb.emit_memcpy_const(8u32, 0u32, 0u32, 0u32, sz);
        cb.emit_memcpy_const(0u32, 0u32, 1u32, 0u32, sz);
        cb.push(encode_ret());
        return cb.finalize_raw(fid);
    }
    // Save x0 (dest), x1/x2 (src), x8 (ret_ptr if sz > 16) on stack so _memcpy never clobbers them
    let tmp_off: u32 = 32u32;
    let frame_sz = mono_align_up(tmp_off.wrapping_add(sz).wrapping_add(16u32), 16u32);
    cb.emit_store_off(W::W64, 0u32, 31u32, 0u32);
    cb.emit_store_off(W::W64, 1u32, 31u32, 8u32);
    cb.emit_store_off(W::W64, 2u32, 31u32, 16u32);
    cb.emit_store_off(W::W64, 8u32, 31u32, 24u32);
    if sz <= 8u32 {
        // Save old value into tmp_off (zeroed 8B)
        cb.emit_store_off(W::W64, 31u32, 31u32, tmp_off);
        cb.emit_load_off(W::W64, 9u32, 31u32, 0u32);
        cb.emit_memcpy_const(31u32, tmp_off, 9u32, 0u32, sz);
        // Copy new value from [sp + 8] into *dest
        cb.emit_load_off(W::W64, 9u32, 31u32, 0u32);
        cb.emit_memcpy_const(9u32, 0u32, 31u32, 8u32, sz);
        cb.emit_load_off(W::W64, 0u32, 31u32, tmp_off);
    } else if sz <= 16u32 {
        cb.emit_store_off(W::W64, 31u32, 31u32, tmp_off);
        cb.emit_store_off(W::W64, 31u32, 31u32, tmp_off + 8u32);
        cb.emit_load_off(W::W64, 9u32, 31u32, 0u32);
        cb.emit_memcpy_const(31u32, tmp_off, 9u32, 0u32, sz);
        cb.emit_load_off(W::W64, 9u32, 31u32, 0u32);
        cb.emit_memcpy_const(9u32, 0u32, 31u32, 8u32, sz);
        cb.emit_load_off(W::W64, 0u32, 31u32, tmp_off);
        cb.emit_load_off(W::W64, 1u32, 31u32, tmp_off + 8u32);
    } else {
        // Copy *dest -> *ret_ptr, then *src_ptr -> *dest
        cb.emit_load_off(W::W64, 9u32, 31u32, 0u32);
        cb.emit_load_off(W::W64, 10u32, 31u32, 24u32);
        cb.emit_memcpy_const(10u32, 0u32, 9u32, 0u32, sz);
        cb.emit_load_off(W::W64, 9u32, 31u32, 0u32);
        cb.emit_load_off(W::W64, 10u32, 31u32, 8u32);
        cb.emit_memcpy_const(9u32, 0u32, 10u32, 0u32, sz);
    }
    cb.push_res(encode_add_sub_imm(W::W64, false, false, 31u32, 29u32, 0u32, false), "replace: sp");
    cb.push_res(encode_stp_ldp(true, 1u32, 29u32, 30u32, 31u32, 2i32), "replace: ldp");
    cb.push(encode_ret());
    cb.finalize_with_prologue(fid, frame_sz)
}

fn emit_mem_swap_fn(fid: FunId, sz: u32) -> EmittedFun with Alloc {
    let mut cb = CodeBuf::new();
    if sz == 0u32 {
        cb.push(encode_ret());
        return cb.finalize_raw(fid);
    }
    let tmp_off: u32 = 16u32;
    let frame_sz = mono_align_up(tmp_off.wrapping_add(sz).wrapping_add(16u32), 16u32);
    cb.emit_store_off(W::W64, 0u32, 31u32, 0u32);
    cb.emit_store_off(W::W64, 1u32, 31u32, 8u32);
    cb.emit_load_off(W::W64, 9u32, 31u32, 0u32);
    cb.emit_memcpy_const(31u32, tmp_off, 9u32, 0u32, sz);
    cb.emit_load_off(W::W64, 9u32, 31u32, 0u32);
    cb.emit_load_off(W::W64, 10u32, 31u32, 8u32);
    cb.emit_memcpy_const(9u32, 0u32, 10u32, 0u32, sz);
    cb.emit_load_off(W::W64, 10u32, 31u32, 8u32);
    cb.emit_memcpy_const(10u32, 0u32, 31u32, tmp_off, sz);
    cb.push_res(encode_add_sub_imm(W::W64, false, false, 31u32, 29u32, 0u32, false), "swap: sp");
    cb.push_res(encode_stp_ldp(true, 1u32, 29u32, 30u32, 31u32, 2i32), "swap: ldp");
    cb.push(encode_ret());
    cb.finalize_with_prologue(fid, frame_sz)
}

fn emit_array_splat_fn(fid: FunId, esz: u32, count: u64, total_sz: u32) -> EmittedFun with Alloc {
    let mut cb = CodeBuf::new();
    if total_sz == 0u32 || count == 0u64 || esz == 0u32 {
        cb.push(encode_ret());
        return cb.finalize_raw(fid);
    }
    // Fast path 1: byte splat `[b; N]` with `total_sz > 16` -> NEON `_memset(x8, x0 & 0xff, count)`!
    if esz == 1u32 && total_sz > 16u32 {
        cb.push_res(encode_stp_ldp(false, 2u32, 29u32, 30u32, 31u32, -2i32), "splat: stp");
        cb.push_res(encode_add_sub_imm(W::W64, false, false, 29u32, 31u32, 0u32, false), "splat: fp");
        cb.push(0x5300_1c01u32); // uxtb w1, w0
        cb.emit_mov_reg_val(W::W64, 0u32, 8u32);
        cb.emit_mov_imm64_val(2u32, count);
        cb.emit_bl_ext(EXT_MEMSET);
        cb.push_res(encode_stp_ldp(true, 1u32, 29u32, 30u32, 31u32, 2i32), "splat: ldp");
        cb.push(encode_ret());
        return cb.finalize_raw(fid);
    }
    // Fast path 2: scalar 2/4/8-byte splat with `total_sz > 16` -> frameless 4-insn register loop!
    if (esz == 2u32 || esz == 4u32 || esz == 8u32) && total_sz > 16u32 {
        let sw = scalar_w_for_size(esz);
        cb.emit_mov_reg_val(W::W64, 9u32, 8u32);
        cb.emit_mov_imm64_val(10u32, count);
        let lp = cb.cur_word();
        cb.emit_store_off(sw, 0u32, 9u32, 0u32);
        cb.push_res(encode_add_sub_imm(W::W64, false, false, 9u32, 9u32, esz, false), "splat: step");
        cb.push_res(encode_add_sub_imm(W::W64, true, true, 10u32, 10u32, 1u32, false), "splat: dec");
        let back_ph = cb.emit_b_cond_ph(A64CondX::Ne);
        cb.patch_b_cond(back_ph, A64CondX::Ne, lp);
        cb.push(encode_ret());
        return cb.finalize_raw(fid);
    }
    // Frame layout: [0..8) = saved ret_ptr (if total_sz > 16), [8..24) = saved val (if esz <= 16) or val_ptr,
    // [24..32) = loop idx, [32..32+total_sz) = local buf (if total_sz <= 16)
    let buf_off: u32 = 32u32;
    let frame_sz = mono_align_up(buf_off.wrapping_add(if total_sz <= 16u32 { 16u32 } else { 16u32 }), 16u32);
    if total_sz > 16u32 {
        cb.emit_store_off(W::W64, 8u32, 31u32, 0u32);
    } else {
        cb.emit_addr_off(9u32, 31u32, buf_off);
        cb.emit_store_off(W::W64, 9u32, 31u32, 0u32);
        cb.emit_store_off(W::W64, 31u32, 31u32, buf_off);
        cb.emit_store_off(W::W64, 31u32, 31u32, buf_off + 8u32);
    }
    cb.emit_store_off(W::W64, 0u32, 31u32, 8u32);
    if esz > 8u32 && esz <= 16u32 {
        cb.emit_store_off(W::W64, 1u32, 31u32, 16u32);
    }
    cb.emit_store_off(W::W64, 31u32, 31u32, 24u32);

    let loop_head = cb.cur_word();
    cb.emit_load_off(W::W64, 9u32, 31u32, 24u32);
    cb.emit_mov_imm64_val(10u32, count);
    cb.emit_cmp_reg(W::W64, 9u32, 10u32);
    let exit_ph = cb.emit_b_cond_ph(A64CondX::Cs);

    // dst_elem = dst_base + idx * esz
    cb.emit_load_off(W::W64, 11u32, 31u32, 0u32);
    cb.emit_mov_imm64_val(12u32, esz as u64);
    cb.push_res(encode_madd_msub(W::W64, false, 11u32, 9u32, 12u32, 11u32), "splat: madd");
    if esz <= 16u32 {
        cb.emit_memcpy_const(11u32, 0u32, 31u32, 8u32, esz);
    } else {
        cb.emit_load_off(W::W64, 12u32, 31u32, 8u32);
        cb.emit_memcpy_const(11u32, 0u32, 12u32, 0u32, esz);
    }

    // idx += 1
    cb.emit_load_off(W::W64, 9u32, 31u32, 24u32);
    cb.push_res(encode_add_sub_imm(W::W64, false, false, 9u32, 9u32, 1u32, false), "splat: inc");
    cb.emit_store_off(W::W64, 9u32, 31u32, 24u32);
    let back_ph = cb.emit_b_ph();
    cb.patch_b(back_ph, loop_head);

    let done_w = cb.cur_word();
    cb.patch_b_cond(exit_ph, A64CondX::Cs, done_w);
    if total_sz <= 16u32 {
        cb.emit_load_off(W::W64, 0u32, 31u32, buf_off);
        if total_sz > 8u32 {
            cb.emit_load_off(W::W64, 1u32, 31u32, buf_off + 8u32);
        }
    }
    cb.push_res(encode_add_sub_imm(W::W64, false, false, 31u32, 29u32, 0u32, false), "splat: sp");
    cb.push_res(encode_stp_ldp(true, 1u32, 29u32, 30u32, 31u32, 2i32), "splat: ldp");
    cb.push(encode_ret());
    cb.finalize_with_prologue(fid, frame_sz)
}

fn emit_option_take_or_replace_fn(
    prog: &MonoProgram,
    tys: &mut MonoTyArena,
    fid: FunId,
    opt_ty: u32,
    is_replace: bool,
) -> EmittedFun with Alloc + div {
    tys.ensure_layout(prog, opt_ty);
    let sz = tys.layouts[opt_ty as usize].size;
    let mut none_discr: u64 = 0u64;
    let mut some_discr: u64 = 1u64;
    let mut some_payload_off: u32 = 4u32;
    let mut some_elem_sz: u32 = 0u32;
    for vi in 0usize..tys.layouts[opt_ty as usize].variants.len() {
        let vl = &tys.layouts[opt_ty as usize].variants[vi];
        if vl.name.as_str() == "None" {
            none_discr = vl.discr;
        } else if vl.name.as_str() == "Some" {
            some_discr = vl.discr;
            some_payload_off = vl.payload_off;
            if vl.fields.len() > 0usize {
                some_payload_off = vl.fields[0usize].offset;
                some_elem_sz = vl.fields[0usize].size;
            }
        }
    }
    let mut cb = CodeBuf::new();
    let tmp_off: u32 = 32u32;
    let frame_sz = mono_align_up(tmp_off.wrapping_add(sz).wrapping_add(16u32), 16u32);
    // Save x0 (self: &mut Option<T>), x1/x2 (val if replace), x8 (ret_ptr if sz > 16)
    cb.emit_store_off(W::W64, 0u32, 31u32, 0u32);
    cb.emit_store_off(W::W64, 1u32, 31u32, 8u32);
    cb.emit_store_off(W::W64, 2u32, 31u32, 16u32);
    cb.emit_store_off(W::W64, 8u32, 31u32, 24u32);

    // Copy *self -> old_slot (or directly to *x8 if sz > 16)
    cb.emit_load_off(W::W64, 9u32, 31u32, 0u32);
    if sz <= 16u32 {
        cb.emit_store_off(W::W64, 31u32, 31u32, tmp_off);
        cb.emit_store_off(W::W64, 31u32, 31u32, tmp_off + 8u32);
        cb.emit_memcpy_const(31u32, tmp_off, 9u32, 0u32, sz);
    } else {
        cb.emit_load_off(W::W64, 10u32, 31u32, 24u32);
        cb.emit_memcpy_const(10u32, 0u32, 9u32, 0u32, sz);
    }

    // Write new Option value into *self
    cb.emit_load_off(W::W64, 9u32, 31u32, 0u32);
    if !is_replace {
        cb.emit_mov_imm64_val(10u32, none_discr);
        cb.emit_store_off(W::W32, 10u32, 9u32, 0u32);
    } else {
        cb.emit_mov_imm64_val(10u32, some_discr);
        cb.emit_store_off(W::W32, 10u32, 9u32, 0u32);
        if some_elem_sz > 0u32 {
            if some_elem_sz <= 16u32 {
                cb.emit_memcpy_const(9u32, some_payload_off, 31u32, 8u32, some_elem_sz);
            } else {
                cb.emit_load_off(W::W64, 10u32, 31u32, 8u32);
                cb.emit_memcpy_const(9u32, some_payload_off, 10u32, 0u32, some_elem_sz);
            }
        }
    }

    if sz <= 16u32 {
        cb.emit_load_off(W::W64, 0u32, 31u32, tmp_off);
        if sz > 8u32 {
            cb.emit_load_off(W::W64, 1u32, 31u32, tmp_off + 8u32);
        }
    }
    cb.push_res(encode_add_sub_imm(W::W64, false, false, 31u32, 29u32, 0u32, false), "opttake: sp");
    cb.push_res(encode_stp_ldp(true, 1u32, 29u32, 30u32, 31u32, 2i32), "opttake: ldp");
    cb.push(encode_ret());
    cb.finalize_with_prologue(fid, frame_sz)
}

/// Emits synthesized `#[derive(Eq)]` for struct or enum `ty_id` (`fn(&T, &T) -> bool`).
fn emit_derived_eq_fn(
    mod_st: &mut LowerModule,
    prog: &MonoProgram,
    fid: FunId,
    ty_id: u32,
) -> EmittedFun with Alloc + div {
    mod_st.wl.tys.ensure_layout(prog, ty_id);
    let tag_size = mod_st.wl.tys.layouts[ty_id as usize].tag_size;
    let n_fields = mod_st.wl.tys.layouts[ty_id as usize].fields.len();
    let n_vars = mod_st.wl.tys.layouts[ty_id as usize].variants.len();

    let mut cb = CodeBuf::new();
    // Save x0 (self_ptr) at [sp + 0], x1 (other_ptr) at [sp + 8]
    cb.emit_store_off(W::W64, 0u32, 31u32, 0u32);
    cb.emit_store_off(W::W64, 1u32, 31u32, 8u32);
    let mut fail_patches: Vec<usize> = Vec::new();

    if tag_size == 0u32 {
        // Struct / Tuple: compare every non-ghost field
        for fi in 0usize..n_fields {
            let is_g = mod_st.wl.tys.layouts[ty_id as usize].fields[fi].is_ghost;
            let fty = mod_st.wl.tys.layouts[ty_id as usize].fields[fi].ty;
            let foff = mod_st.wl.tys.layouts[ty_id as usize].fields[fi].offset;
            let fsz = mod_st.wl.tys.layouts[ty_id as usize].fields[fi].size;
            if is_g || fsz == 0u32 {
                continue;
            }
            emit_field_eq_check(mod_st, prog, &mut cb, 0u32, 8u32, fty, foff, fsz, &mut fail_patches);
        }
    } else {
        // Check if any variant actually has non-zero-sized non-ghost fields
        let mut any_payload_var = false;
        let mut max_payload_discr: u64 = 0u64;
        for vi in 0usize..n_vars {
            let vflen = mod_st.wl.tys.layouts[ty_id as usize].variants[vi].fields.len();
            let mut has_rt_field = false;
            for fi in 0usize..vflen {
                let is_g = mod_st.wl.tys.layouts[ty_id as usize].variants[vi].fields[fi].is_ghost;
                let fsz = mod_st.wl.tys.layouts[ty_id as usize].variants[vi].fields[fi].size;
                if !is_g && fsz > 0u32 {
                    has_rt_field = true;
                    break;
                }
            }
            if has_rt_field {
                any_payload_var = true;
                let vd = mod_st.wl.tys.layouts[ty_id as usize].variants[vi].discr;
                if vd > max_payload_discr {
                    max_payload_discr = vd;
                }
            }
        }
        if !any_payload_var {
            // Pure fieldless enum: 5-instruction frameless leaf!
            let mut fast_cb = CodeBuf::new();
            fast_cb.emit_load_off(W::W32, 11u32, 0u32, 0u32);
            fast_cb.emit_load_off(W::W32, 12u32, 1u32, 0u32);
            fast_cb.emit_cmp_reg(W::W32, 11u32, 12u32);
            fast_cb.emit_cset(0u32, A64CondX::Eq);
            fast_cb.push(encode_ret());
            return fast_cb.finalize_raw(fid);
        }

        // Shrink-wrapped enum with payload variants:
        // Fast path (0 stack frame, 0 stp/ldp): compare tags -> return false if unequal,
        // or return true immediately if tag > max_payload_discr!
        // Only enter stack frame when both tags match AND belong to a payload variant.
        let mut fast_cb = CodeBuf::new();
        fast_cb.emit_load_off(W::W32, 11u32, 0u32, 0u32);
        fast_cb.emit_load_off(W::W32, 12u32, 1u32, 0u32);
        fast_cb.emit_cmp_reg(W::W32, 11u32, 12u32);
        let same_tag_ph = fast_cb.emit_b_cond_ph(A64CondX::Eq);
        fast_cb.emit_mov_imm64_val(0u32, 0u64);
        fast_cb.push(encode_ret());
        let same_tag_w = fast_cb.cur_word();
        fast_cb.patch_b_cond(same_tag_ph, A64CondX::Eq, same_tag_w);
        if max_payload_discr < 4096u64 {
            fast_cb.emit_cmp_imm(W::W32, 11u32, u32::truncate(max_payload_discr));
            let slow_ph = fast_cb.emit_b_cond_ph(A64CondX::Ls);
            fast_cb.emit_mov_imm64_val(0u32, 1u64);
            fast_cb.push(encode_ret());
            let slow_w = fast_cb.cur_word();
            fast_cb.patch_b_cond(slow_ph, A64CondX::Ls, slow_w);
        }
        // Slow path: standard 32-byte frame for payload field comparisons / recursive calls
        fast_cb.push_res(encode_stp_ldp(false, 2u32, 29u32, 30u32, 31u32, -2i32), "deq: stp");
        fast_cb.push_res(encode_add_sub_imm(W::W64, false, false, 29u32, 31u32, 0u32, false), "deq: fp");
        fast_cb.push_res(encode_add_sub_imm(W::W64, true, false, 31u32, 31u32, 32u32, false), "deq: sub");
        fast_cb.emit_store_off(W::W64, 0u32, 31u32, 0u32);
        fast_cb.emit_store_off(W::W64, 1u32, 31u32, 8u32);

        let mut slow_fail: Vec<usize> = Vec::new();
        let mut slow_ok: Vec<usize> = Vec::new();
        for vi in 0usize..n_vars {
            let vdiscr = mod_st.wl.tys.layouts[ty_id as usize].variants[vi].discr;
            let vflen = mod_st.wl.tys.layouts[ty_id as usize].variants[vi].fields.len();
            let mut has_rt_field = false;
            for fi in 0usize..vflen {
                let is_g = mod_st.wl.tys.layouts[ty_id as usize].variants[vi].fields[fi].is_ghost;
                let fsz = mod_st.wl.tys.layouts[ty_id as usize].variants[vi].fields[fi].size;
                if !is_g && fsz > 0u32 {
                    has_rt_field = true;
                    break;
                }
            }
            if !has_rt_field {
                continue;
            }
            if vdiscr < 4096u64 {
                fast_cb.emit_cmp_imm(W::W32, 11u32, u32::truncate(vdiscr));
            } else {
                fast_cb.emit_mov_imm64_val(12u32, vdiscr);
                fast_cb.emit_cmp_reg(W::W32, 11u32, 12u32);
            }
            let skip_ph = fast_cb.emit_b_cond_ph(A64CondX::Ne);
            for fi in 0usize..vflen {
                let is_g = mod_st.wl.tys.layouts[ty_id as usize].variants[vi].fields[fi].is_ghost;
                let fty = mod_st.wl.tys.layouts[ty_id as usize].variants[vi].fields[fi].ty;
                let foff = mod_st.wl.tys.layouts[ty_id as usize].variants[vi].fields[fi].offset;
                let fsz = mod_st.wl.tys.layouts[ty_id as usize].variants[vi].fields[fi].size;
                if is_g || fsz == 0u32 {
                    continue;
                }
                emit_field_eq_check(mod_st, prog, &mut fast_cb, 0u32, 8u32, fty, foff, fsz, &mut slow_fail);
            }
            slow_ok.push(fast_cb.emit_b_ph());
            let next_w = fast_cb.cur_word();
            fast_cb.patch_b_cond(skip_ph, A64CondX::Ne, next_w);
        }
        let ok_w = fast_cb.cur_word();
        for oi in 0usize..slow_ok.len() {
            fast_cb.patch_b(slow_ok[oi], ok_w);
        }
        fast_cb.emit_mov_imm64_val(0u32, 1u64);
        let end_ph = fast_cb.emit_b_ph();
        let fail_w = fast_cb.cur_word();
        for pi in 0usize..slow_fail.len() {
            fast_cb.patch_b_cond(slow_fail[pi], A64CondX::Ne, fail_w);
        }
        fast_cb.emit_mov_imm64_val(0u32, 0u64);
        let epi_w = fast_cb.cur_word();
        fast_cb.patch_b(end_ph, epi_w);
        fast_cb.push_res(encode_add_sub_imm(W::W64, false, false, 31u32, 29u32, 0u32, false), "deq: sp");
        fast_cb.push_res(encode_stp_ldp(true, 1u32, 29u32, 30u32, 31u32, 2i32), "deq: ldp");
        fast_cb.push(encode_ret());
        return fast_cb.finalize_raw(fid);
    }

    // Return true
    cb.emit_mov_imm64_val(0u32, 1u64);
    let end_ph = cb.emit_b_ph();

    // Return false
    let fail_w = cb.cur_word();
    for pi in 0usize..fail_patches.len() {
        // Patch either b.ne or cbz: we emit cbz for method calls and b.ne for scalar compares
        // Note: all fail_patches are emitted as `cbz w0` or `b.ne` via unified `emit_field_eq_check` using `b.ne`!
        cb.patch_b_cond(fail_patches[pi], A64CondX::Ne, fail_w);
    }
    cb.emit_mov_imm64_val(0u32, 0u64);

    let epi_w = cb.cur_word();
    cb.patch_b(end_ph, epi_w);
    cb.push_res(encode_add_sub_imm(W::W64, false, false, 31u32, 29u32, 0u32, false), "deq: sp");
    cb.push_res(encode_stp_ldp(true, 1u32, 29u32, 30u32, 31u32, 2i32), "deq: ldp");
    cb.push(encode_ret());
    cb.finalize_with_prologue(fid, 32u32)
}

fn emit_field_eq_check(
    mod_st: &mut LowerModule,
    prog: &MonoProgram,
    cb: &mut CodeBuf,
    ptr_a_slot: u32,
    ptr_b_slot: u32,
    fty: u32,
    foff: u32,
    fsz: u32,
    fail_patches: &mut Vec<usize>,
) with Alloc + div {
    let is_scalar = mod_st.wl.tys.is_int(fty)
        || fty == TY_BOOL
        || fty == TY_CHAR
        || mod_st.wl.tys.is_ref_or_ptr(fty);
    if is_scalar && (fsz == 1u32 || fsz == 2u32 || fsz == 4u32 || fsz == 8u32) {
        let w = scalar_w_for_size(fsz);
        cb.emit_load_off(W::W64, 9u32, 31u32, ptr_a_slot);
        cb.emit_load_off(W::W64, 10u32, 31u32, ptr_b_slot);
        cb.emit_load_off(w, 11u32, 9u32, foff);
        cb.emit_load_off(w, 12u32, 10u32, foff);
        cb.emit_cmp_reg(if fsz <= 4u32 { W::W32 } else { W::W64 }, 11u32, 12u32);
        fail_patches.push(cb.emit_b_cond_ph(A64CondX::Ne));
        return;
    }
    if fty == TY_STR {
        // Compare len then memcmp
        cb.emit_load_off(W::W64, 9u32, 31u32, ptr_a_slot);
        cb.emit_load_off(W::W64, 10u32, 31u32, ptr_b_slot);
        cb.emit_load_off(W::W64, 11u32, 9u32, foff + 8u32);
        cb.emit_load_off(W::W64, 12u32, 10u32, foff + 8u32);
        cb.emit_cmp_reg(W::W64, 11u32, 12u32);
        fail_patches.push(cb.emit_b_cond_ph(A64CondX::Ne));
        cb.emit_load_off(W::W64, 0u32, 9u32, foff);
        cb.emit_load_off(W::W64, 1u32, 10u32, foff);
        cb.emit_mov_reg_val(W::W64, 2u32, 11u32);
        cb.emit_bl_ext(EXT_MEMCMP);
        cb.emit_cmp_imm(W::W32, 0u32, 0u32);
        fail_patches.push(cb.emit_b_cond_ph(A64CondX::Ne));
        return;
    }
    // Check if field type has Eq::eq (explicit or derived)
    let empty_t: Vec<(String, u32)> = Vec::new();
    let empty_c: Vec<(String, u64)> = Vec::new();
    let ref_fty = mod_st.wl.tys.intern(MonoTy::Ref(fty));
    let mut eq_args: Vec<u32> = Vec::with_capacity(1usize);
    eq_args.push(ref_fty);
    if let Option::Some(rm) = mod_st.wl.resolve_method_call(
        prog,
        0usize,
        fty,
        "eq",
        &Option::None,
        Option::None,
        &empty_t,
        &empty_c,
        &eq_args,
    ) {
        let cfid = mod_st.wl.insts[rm.inst_idx].fid;
        cb.emit_load_off(W::W64, 9u32, 31u32, ptr_a_slot);
        cb.emit_load_off(W::W64, 10u32, 31u32, ptr_b_slot);
        cb.emit_addr_off(0u32, 9u32, foff);
        cb.emit_addr_off(1u32, 10u32, foff);
        cb.emit_bl_target(Callee::Direct(cfid));
        cb.emit_cmp_imm(W::W32, 0u32, 1u32);
        fail_patches.push(cb.emit_b_cond_ph(A64CondX::Ne));
        return;
    }
    // Fallback: bytewise memcmp
    cb.emit_load_off(W::W64, 9u32, 31u32, ptr_a_slot);
    cb.emit_load_off(W::W64, 10u32, 31u32, ptr_b_slot);
    cb.emit_addr_off(0u32, 9u32, foff);
    cb.emit_addr_off(1u32, 10u32, foff);
    cb.emit_mov_imm64_val(2u32, fsz as u64);
    cb.emit_bl_ext(EXT_MEMCMP);
    cb.emit_cmp_imm(W::W32, 0u32, 0u32);
    fail_patches.push(cb.emit_b_cond_ph(A64CondX::Ne));
}

/// Emits synthesized `#[derive(Copy)]` or `#[derive(Clone)]` (`fn(&T) -> T`).
fn emit_derived_clone_fn(
    mod_st: &mut LowerModule,
    prog: &MonoProgram,
    fid: FunId,
    ty_id: u32,
    is_copy: bool,
) -> EmittedFun with Alloc + div {
    mod_st.wl.tys.ensure_layout(prog, ty_id);
    let sz = mod_st.wl.tys.layouts[ty_id as usize].size;
    if is_copy || sz == 0u32 {
        return emit_ptr_load_fn(fid, sz);
    }
    let has_drop = mod_st.wl.tys.layouts[ty_id as usize].has_drop;
    if !has_drop {
        return emit_ptr_load_fn(fid, sz);
    }
    // Struct/Enum with non-Copy fields: copy whole value first, then recursively clone any non-Copy fields
    let tag_size = mod_st.wl.tys.layouts[ty_id as usize].tag_size;
    let n_fields = mod_st.wl.tys.layouts[ty_id as usize].fields.len();
    let n_vars = mod_st.wl.tys.layouts[ty_id as usize].variants.len();

    let mut cb = CodeBuf::new();
    // [0..8) = src_ptr, [8..16) = dst_ptr, [16..16+sz) = local dst if sz <= 16
    let dst_buf_off: u32 = 16u32;
    let frame_sz = mono_align_up(dst_buf_off.wrapping_add(if sz <= 16u32 { 16u32 } else { 16u32 }), 16u32);
    cb.emit_store_off(W::W64, 0u32, 31u32, 0u32);
    if sz > 16u32 {
        cb.emit_store_off(W::W64, 8u32, 31u32, 8u32);
    } else {
        cb.emit_addr_off(9u32, 31u32, dst_buf_off);
        cb.emit_store_off(W::W64, 9u32, 31u32, 8u32);
        cb.emit_store_off(W::W64, 31u32, 31u32, dst_buf_off);
        cb.emit_store_off(W::W64, 31u32, 31u32, dst_buf_off + 8u32);
    }
    // Shallow copy first
    cb.emit_load_off(W::W64, 9u32, 31u32, 0u32);
    cb.emit_load_off(W::W64, 10u32, 31u32, 8u32);
    cb.emit_memcpy_const(10u32, 0u32, 9u32, 0u32, sz);

    if tag_size == 0u32 {
        for fi in 0usize..n_fields {
            let is_g = mod_st.wl.tys.layouts[ty_id as usize].fields[fi].is_ghost;
            let fty = mod_st.wl.tys.layouts[ty_id as usize].fields[fi].ty;
            let foff = mod_st.wl.tys.layouts[ty_id as usize].fields[fi].offset;
            let fsz = mod_st.wl.tys.layouts[ty_id as usize].fields[fi].size;
            if is_g || fsz == 0u32 {
                continue;
            }
            emit_field_clone_step(mod_st, prog, &mut cb, 0u32, 8u32, fty, foff, fsz);
        }
    } else {
        let mut done_patches: Vec<usize> = Vec::new();
        for vi in 0usize..n_vars {
            let vdiscr = mod_st.wl.tys.layouts[ty_id as usize].variants[vi].discr;
            let vflen = mod_st.wl.tys.layouts[ty_id as usize].variants[vi].fields.len();
            if vflen == 0usize {
                continue;
            }
            cb.emit_load_off(W::W64, 9u32, 31u32, 0u32);
            cb.emit_load_off(W::W32, 11u32, 9u32, 0u32);
            cb.emit_mov_imm64_val(12u32, vdiscr);
            cb.emit_cmp_reg(W::W32, 11u32, 12u32);
            let skip_ph = cb.emit_b_cond_ph(A64CondX::Ne);
            for fi in 0usize..vflen {
                let is_g = mod_st.wl.tys.layouts[ty_id as usize].variants[vi].fields[fi].is_ghost;
                let fty = mod_st.wl.tys.layouts[ty_id as usize].variants[vi].fields[fi].ty;
                let foff = mod_st.wl.tys.layouts[ty_id as usize].variants[vi].fields[fi].offset;
                let fsz = mod_st.wl.tys.layouts[ty_id as usize].variants[vi].fields[fi].size;
                if is_g || fsz == 0u32 {
                    continue;
                }
                emit_field_clone_step(mod_st, prog, &mut cb, 0u32, 8u32, fty, foff, fsz);
            }
            done_patches.push(cb.emit_b_ph());
            let next_w = cb.cur_word();
            cb.patch_b_cond(skip_ph, A64CondX::Ne, next_w);
        }
        let end_w = cb.cur_word();
        for di in 0usize..done_patches.len() {
            cb.patch_b(done_patches[di], end_w);
        }
    }

    if sz <= 16u32 {
        cb.emit_load_off(W::W64, 0u32, 31u32, dst_buf_off);
        if sz > 8u32 {
            cb.emit_load_off(W::W64, 1u32, 31u32, dst_buf_off + 8u32);
        }
    }
    cb.push_res(encode_add_sub_imm(W::W64, false, false, 31u32, 29u32, 0u32, false), "dcl: sp");
    cb.push_res(encode_stp_ldp(true, 1u32, 29u32, 30u32, 31u32, 2i32), "dcl: ldp");
    cb.push(encode_ret());
    cb.finalize_with_prologue(fid, frame_sz)
}

fn emit_field_clone_step(
    mod_st: &mut LowerModule,
    prog: &MonoProgram,
    cb: &mut CodeBuf,
    src_ptr_slot: u32,
    dst_ptr_slot: u32,
    fty: u32,
    foff: u32,
    fsz: u32,
) with Alloc + div {
    mod_st.wl.tys.ensure_layout(prog, fty);
    if !mod_st.wl.tys.layouts[fty as usize].has_drop {
        return;
    }
    let empty_t: Vec<(String, u32)> = Vec::new();
    let empty_c: Vec<(String, u64)> = Vec::new();
    let empty_a: Vec<u32> = Vec::new();
    if let Option::Some(rm) = mod_st.wl.resolve_method_call(
        prog,
        0usize,
        fty,
        "clone",
        &Option::None,
        Option::None,
        &empty_t,
        &empty_c,
        &empty_a,
    ) {
        let cfid = mod_st.wl.insts[rm.inst_idx].fid;
        cb.emit_load_off(W::W64, 9u32, 31u32, src_ptr_slot);
        cb.emit_addr_off(0u32, 9u32, foff);
        if fsz > 16u32 {
            cb.emit_load_off(W::W64, 10u32, 31u32, dst_ptr_slot);
            cb.emit_addr_off(8u32, 10u32, foff);
            cb.emit_bl_target(Callee::Direct(cfid));
        } else {
            cb.emit_bl_target(Callee::Direct(cfid));
            cb.emit_load_off(W::W64, 10u32, 31u32, dst_ptr_slot);
            if fsz == 1u32 || fsz == 2u32 || fsz == 4u32 || fsz == 8u32 {
                cb.emit_store_off(scalar_w_for_size(fsz), 0u32, 10u32, foff);
            } else if fsz == 16u32 {
                cb.emit_store_off(W::W64, 0u32, 10u32, foff);
                cb.emit_store_off(W::W64, 1u32, 10u32, foff + 8u32);
            }
        }
    }
}

/// Emits synthesized `#[derive(Hash)]` (`fn(&T) -> u64`) via FNV-1a over tag and scalar bytes.
fn emit_derived_hash_fn(
    mod_st: &mut LowerModule,
    prog: &MonoProgram,
    fid: FunId,
    ty_id: u32,
) -> EmittedFun with Alloc + div {
    mod_st.wl.tys.ensure_layout(prog, ty_id);
    let sz = mod_st.wl.tys.layouts[ty_id as usize].size;
    let mut cb = CodeBuf::new();
    // FNV-1a over `sz` bytes at `[x0..x0+sz)` seeded from `x1` (`FxHasher.state`)
    cb.emit_mov_reg_val(W::W64, 9u32, 0u32);
    cb.emit_mov_imm64_val(0u32, 0xcbf2_9ce4_8422_2325u64);
    cb.push_res(encode_alu_reg(W::W64, Bin::Xor, false, 0u32, 0u32, 1u32), "dhash: seed");
    if sz > 0u32 {
        cb.emit_mov_imm64_val(10u32, 0u64);
        cb.emit_mov_imm64_val(11u32, sz as u64);
        cb.emit_mov_imm64_val(12u32, 0x0100_0000_01b3u64);
        let lp = cb.cur_word();
        cb.emit_cmp_reg(W::W64, 10u32, 11u32);
        let done_ph = cb.emit_b_cond_ph(A64CondX::Cs);
        cb.push_res(encode_ldst_reg(W::W8, true, 13u32, 9u32, 10u32, false), "dhash: ldrb");
        cb.push_res(encode_alu_reg(W::W64, Bin::Xor, false, 0u32, 0u32, 13u32), "dhash: eor");
        cb.push_res(encode_alu_reg(W::W64, Bin::Mul, false, 0u32, 0u32, 12u32), "dhash: mul");
        cb.push_res(encode_add_sub_imm(W::W64, false, false, 10u32, 10u32, 1u32, false), "dhash: inc");
        let b_ph = cb.emit_b_ph();
        cb.patch_b(b_ph, lp);
        let end_w = cb.cur_word();
        cb.patch_b_cond(done_ph, A64CondX::Cs, end_w);
    }
    cb.push(encode_ret());
    cb.finalize_raw(fid)
}

/// Emits synthesized `#[derive(Ord)]` for struct, tuple, or enum `ty_id` (`fn(&T, &T) -> lang::ordering::Ordering`).
/// `Ordering::Less = 0`, `Ordering::Equal = 1`, `Ordering::Greater = 2`.
fn emit_derived_ord_fn(
    mod_st: &mut LowerModule,
    prog: &MonoProgram,
    fid: FunId,
    ty_id: u32,
) -> EmittedFun with Alloc + div {
    mod_st.wl.tys.ensure_layout(prog, ty_id);
    let tag_size = mod_st.wl.tys.layouts[ty_id as usize].tag_size;
    let n_fields = mod_st.wl.tys.layouts[ty_id as usize].fields.len();
    let n_vars = mod_st.wl.tys.layouts[ty_id as usize].variants.len();

    if tag_size > 0u32 {
        let mut any_payload_var = false;
        for vi in 0usize..n_vars {
            let vflen = mod_st.wl.tys.layouts[ty_id as usize].variants[vi].fields.len();
            for fi in 0usize..vflen {
                let is_g = mod_st.wl.tys.layouts[ty_id as usize].variants[vi].fields[fi].is_ghost;
                let fsz = mod_st.wl.tys.layouts[ty_id as usize].variants[vi].fields[fi].size;
                if !is_g && fsz > 0u32 {
                    any_payload_var = true;
                    break;
                }
            }
            if any_payload_var {
                break;
            }
        }
        let tw = if tag_size == 1u32 { W::W8 } else if tag_size == 2u32 { W::W16 } else { W::W32 };
        if !any_payload_var {
            // Pure fieldless enum: frameless leaf comparing discriminants!
            let mut fast_cb = CodeBuf::new();
            fast_cb.emit_load_off(tw, 11u32, 0u32, 0u32);
            fast_cb.emit_load_off(tw, 12u32, 1u32, 0u32);
            fast_cb.emit_cmp_reg(W::W32, 11u32, 12u32);
            let lt_ph = fast_cb.emit_b_cond_ph(A64CondX::Cc);
            let gt_ph = fast_cb.emit_b_cond_ph(A64CondX::Hi);
            fast_cb.emit_mov_imm64_val(0u32, 1u64);
            fast_cb.push(encode_ret());
            let lt_w = fast_cb.cur_word();
            fast_cb.patch_b_cond(lt_ph, A64CondX::Cc, lt_w);
            fast_cb.emit_mov_imm64_val(0u32, 0u64);
            fast_cb.push(encode_ret());
            let gt_w = fast_cb.cur_word();
            fast_cb.patch_b_cond(gt_ph, A64CondX::Hi, gt_w);
            fast_cb.emit_mov_imm64_val(0u32, 2u64);
            fast_cb.push(encode_ret());
            return fast_cb.finalize_raw(fid);
        }
        // Payload enum: compare tags first, then compare active variant's fields lexicographically
        let mut cb = CodeBuf::new();
        cb.emit_store_off(W::W64, 0u32, 31u32, 0u32);
        cb.emit_store_off(W::W64, 1u32, 31u32, 8u32);
        cb.emit_load_off(tw, 11u32, 0u32, 0u32);
        cb.emit_load_off(tw, 12u32, 1u32, 0u32);
        cb.emit_cmp_reg(W::W32, 11u32, 12u32);
        let eq_tag_ph = cb.emit_b_cond_ph(A64CondX::Eq);
        let lt_tag_ph = cb.emit_b_cond_ph(A64CondX::Cc);
        cb.emit_mov_imm64_val(0u32, 2u64);
        let gt_done = cb.emit_b_ph();
        let lt_tag_w = cb.cur_word();
        cb.patch_b_cond(lt_tag_ph, A64CondX::Cc, lt_tag_w);
        cb.emit_mov_imm64_val(0u32, 0u64);
        let lt_done = cb.emit_b_ph();

        let eq_tag_w = cb.cur_word();
        cb.patch_b_cond(eq_tag_ph, A64CondX::Eq, eq_tag_w);
        let mut done_patches: Vec<usize> = Vec::new();
        done_patches.push(gt_done);
        done_patches.push(lt_done);
        let mut eq_done: Vec<usize> = Vec::new();
        for vi in 0usize..n_vars {
            let vdiscr = mod_st.wl.tys.layouts[ty_id as usize].variants[vi].discr;
            let vflen = mod_st.wl.tys.layouts[ty_id as usize].variants[vi].fields.len();
            let mut has_rt = false;
            for fi in 0usize..vflen {
                let is_g = mod_st.wl.tys.layouts[ty_id as usize].variants[vi].fields[fi].is_ghost;
                let fsz = mod_st.wl.tys.layouts[ty_id as usize].variants[vi].fields[fi].size;
                if !is_g && fsz > 0u32 {
                    has_rt = true;
                    break;
                }
            }
            if !has_rt {
                continue;
            }
            cb.emit_load_off(W::W64, 9u32, 31u32, 0u32);
            cb.emit_load_off(tw, 11u32, 9u32, 0u32);
            if vdiscr < 4096u64 {
                cb.emit_cmp_imm(W::W32, 11u32, u32::truncate(vdiscr));
            } else {
                cb.emit_mov_imm64_val(12u32, vdiscr);
                cb.emit_cmp_reg(W::W32, 11u32, 12u32);
            }
            let skip_ph = cb.emit_b_cond_ph(A64CondX::Ne);
            for fi in 0usize..vflen {
                let is_g = mod_st.wl.tys.layouts[ty_id as usize].variants[vi].fields[fi].is_ghost;
                let fty = mod_st.wl.tys.layouts[ty_id as usize].variants[vi].fields[fi].ty;
                let foff = mod_st.wl.tys.layouts[ty_id as usize].variants[vi].fields[fi].offset;
                let fsz = mod_st.wl.tys.layouts[ty_id as usize].variants[vi].fields[fi].size;
                if is_g || fsz == 0u32 {
                    continue;
                }
                emit_field_cmp_check(mod_st, prog, &mut cb, 0u32, 8u32, fty, foff, fsz, &mut done_patches);
            }
            eq_done.push(cb.emit_b_ph());
            let next_w = cb.cur_word();
            cb.patch_b_cond(skip_ph, A64CondX::Ne, next_w);
        }
        let eq_w = cb.cur_word();
        for oi in 0usize..eq_done.len() {
            cb.patch_b(eq_done[oi], eq_w);
        }
        cb.emit_mov_imm64_val(0u32, 1u64);
        let epi_w = cb.cur_word();
        for di in 0usize..done_patches.len() {
            cb.patch_b(done_patches[di], epi_w);
        }
        cb.push_res(encode_add_sub_imm(W::W64, false, false, 31u32, 29u32, 0u32, false), "dord: sp");
        cb.push_res(encode_stp_ldp(true, 1u32, 29u32, 30u32, 31u32, 2i32), "dord: ldp");
        cb.push(encode_ret());
        return cb.finalize_with_prologue(fid, 32u32);
    }

    // Struct / Tuple: compare every non-ghost field lexicographically
    let mut cb = CodeBuf::new();
    cb.emit_store_off(W::W64, 0u32, 31u32, 0u32);
    cb.emit_store_off(W::W64, 1u32, 31u32, 8u32);
    let mut done_patches: Vec<usize> = Vec::new();
    for fi in 0usize..n_fields {
        let is_g = mod_st.wl.tys.layouts[ty_id as usize].fields[fi].is_ghost;
        let fty = mod_st.wl.tys.layouts[ty_id as usize].fields[fi].ty;
        let foff = mod_st.wl.tys.layouts[ty_id as usize].fields[fi].offset;
        let fsz = mod_st.wl.tys.layouts[ty_id as usize].fields[fi].size;
        if is_g || fsz == 0u32 {
            continue;
        }
        emit_field_cmp_check(mod_st, prog, &mut cb, 0u32, 8u32, fty, foff, fsz, &mut done_patches);
    }
    cb.emit_mov_imm64_val(0u32, 1u64);
    let epi_w = cb.cur_word();
    for di in 0usize..done_patches.len() {
        cb.patch_b(done_patches[di], epi_w);
    }
    cb.push_res(encode_add_sub_imm(W::W64, false, false, 31u32, 29u32, 0u32, false), "dord: sp");
    cb.push_res(encode_stp_ldp(true, 1u32, 29u32, 30u32, 31u32, 2i32), "dord: ldp");
    cb.push(encode_ret());
    cb.finalize_with_prologue(fid, 32u32)
}

/// Compares field `(fty, foff, fsz)` at `[ptr_a_slot]` vs `[ptr_b_slot]`.
/// If unequal, sets `x0` to `0` (`Less`) or `2` (`Greater`) and emits an unconditional branch into `done_patches`.
fn emit_field_cmp_check(
    mod_st: &mut LowerModule,
    prog: &MonoProgram,
    cb: &mut CodeBuf,
    ptr_a_slot: u32,
    ptr_b_slot: u32,
    fty: u32,
    foff: u32,
    fsz: u32,
    done_patches: &mut Vec<usize>,
) with Alloc + div {
    let is_scalar = mod_st.wl.tys.is_int(fty)
        || fty == TY_BOOL
        || fty == TY_CHAR
        || mod_st.wl.tys.is_ref_or_ptr(fty)
        || is_fieldless_enum(mod_st, prog, fty);
    if is_scalar && (fsz == 1u32 || fsz == 2u32 || fsz == 4u32 || fsz == 8u32) {
        let w = scalar_w_for_size(fsz);
        let signed = mod_st.wl.tys.is_signed(fty);
        let cw = if fsz <= 4u32 { W::W32 } else { W::W64 };
        cb.emit_load_off(W::W64, 9u32, 31u32, ptr_a_slot);
        cb.emit_load_off(W::W64, 10u32, 31u32, ptr_b_slot);
        cb.emit_load_off(w, 11u32, 9u32, foff);
        cb.emit_load_off(w, 12u32, 10u32, foff);
        if signed && fsz == 1u32 {
            cb.push(0x1300_1c00u32 | (11u32 << 5u32) | 11u32); // sxtb w11, w11
            cb.push(0x1300_1c00u32 | (12u32 << 5u32) | 12u32); // sxtb w12, w12
        } else if signed && fsz == 2u32 {
            cb.push(0x1300_3c00u32 | (11u32 << 5u32) | 11u32); // sxth w11, w11
            cb.push(0x1300_3c00u32 | (12u32 << 5u32) | 12u32); // sxth w12, w12
        }
        cb.emit_cmp_reg(cw, 11u32, 12u32);
        let eq_ph = cb.emit_b_cond_ph(A64CondX::Eq);
        let lt_cond = if signed { A64CondX::Lt } else { A64CondX::Cc };
        let lt_ph = cb.emit_b_cond_ph(lt_cond);
        cb.emit_mov_imm64_val(0u32, 2u64);
        done_patches.push(cb.emit_b_ph());
        let lt_w = cb.cur_word();
        cb.patch_b_cond(lt_ph, lt_cond, lt_w);
        cb.emit_mov_imm64_val(0u32, 0u64);
        done_patches.push(cb.emit_b_ph());
        let eq_w = cb.cur_word();
        cb.patch_b_cond(eq_ph, A64CondX::Eq, eq_w);
        return;
    }
    if fty == TY_STR {
        // Lexicographic byte comparison: compare `min(la, lb)` via `memcmp`, then lengths
        cb.emit_load_off(W::W64, 9u32, 31u32, ptr_a_slot);
        cb.emit_load_off(W::W64, 10u32, 31u32, ptr_b_slot);
        cb.emit_load_off(W::W64, 11u32, 9u32, foff + 8u32); // la
        cb.emit_load_off(W::W64, 12u32, 10u32, foff + 8u32); // lb
        cb.emit_cmp_reg(W::W64, 11u32, 12u32);
        cb.push_res(encode_cond_sel(W::W64, false, A64CondX::Cc, 2u32, 11u32, 12u32), "dord: minlen");
        let z_ph = cb.emit_cbz_ph(W::W64, false, 2u32);
        cb.emit_load_off(W::W64, 0u32, 9u32, foff);
        cb.emit_load_off(W::W64, 1u32, 10u32, foff);
        cb.emit_bl_ext(EXT_MEMCMP);
        cb.emit_cmp_imm(W::W32, 0u32, 0u32);
        let eq_b_ph = cb.emit_b_cond_ph(A64CondX::Eq);
        let lt_b_ph = cb.emit_b_cond_ph(A64CondX::Lt);
        cb.emit_mov_imm64_val(0u32, 2u64);
        done_patches.push(cb.emit_b_ph());
        let lt_b_w = cb.cur_word();
        cb.patch_b_cond(lt_b_ph, A64CondX::Lt, lt_b_w);
        cb.emit_mov_imm64_val(0u32, 0u64);
        done_patches.push(cb.emit_b_ph());
        let len_cmp_w = cb.cur_word();
        cb.patch_cbz(z_ph, W::W64, false, 2u32, len_cmp_w);
        cb.patch_b_cond(eq_b_ph, A64CondX::Eq, len_cmp_w);
        cb.emit_load_off(W::W64, 9u32, 31u32, ptr_a_slot);
        cb.emit_load_off(W::W64, 10u32, 31u32, ptr_b_slot);
        cb.emit_load_off(W::W64, 11u32, 9u32, foff + 8u32);
        cb.emit_load_off(W::W64, 12u32, 10u32, foff + 8u32);
        cb.emit_cmp_reg(W::W64, 11u32, 12u32);
        let eq_l_ph = cb.emit_b_cond_ph(A64CondX::Eq);
        let lt_l_ph = cb.emit_b_cond_ph(A64CondX::Cc);
        cb.emit_mov_imm64_val(0u32, 2u64);
        done_patches.push(cb.emit_b_ph());
        let lt_l_w = cb.cur_word();
        cb.patch_b_cond(lt_l_ph, A64CondX::Cc, lt_l_w);
        cb.emit_mov_imm64_val(0u32, 0u64);
        done_patches.push(cb.emit_b_ph());
        let eq_l_w = cb.cur_word();
        cb.patch_b_cond(eq_l_ph, A64CondX::Eq, eq_l_w);
        return;
    }
    let empty_t: Vec<(String, u32)> = Vec::new();
    let empty_c: Vec<(String, u64)> = Vec::new();
    let ref_fty = mod_st.wl.tys.intern(MonoTy::Ref(fty));
    let mut cmp_args: Vec<u32> = Vec::with_capacity(1usize);
    cmp_args.push(ref_fty);
    if let Option::Some(rm) = mod_st.wl.resolve_method_call(
        prog,
        0usize,
        fty,
        "cmp",
        &Option::None,
        Option::None,
        &empty_t,
        &empty_c,
        &cmp_args,
    ) {
        let cfid = mod_st.wl.insts[rm.inst_idx].fid;
        cb.emit_load_off(W::W64, 9u32, 31u32, ptr_a_slot);
        cb.emit_load_off(W::W64, 10u32, 31u32, ptr_b_slot);
        cb.emit_addr_off(0u32, 9u32, foff);
        cb.emit_addr_off(1u32, 10u32, foff);
        cb.emit_bl_target(Callee::Direct(cfid));
        cb.emit_cmp_imm(W::W32, 0u32, 1u32);
        let eq_ph = cb.emit_b_cond_ph(A64CondX::Eq);
        done_patches.push(cb.emit_b_ph());
        let eq_w = cb.cur_word();
        cb.patch_b_cond(eq_ph, A64CondX::Eq, eq_w);
        return;
    }
    // Fallback: bytewise memcmp
    cb.emit_load_off(W::W64, 9u32, 31u32, ptr_a_slot);
    cb.emit_load_off(W::W64, 10u32, 31u32, ptr_b_slot);
    cb.emit_addr_off(0u32, 9u32, foff);
    cb.emit_addr_off(1u32, 10u32, foff);
    cb.emit_mov_imm64_val(2u32, fsz as u64);
    cb.emit_bl_ext(EXT_MEMCMP);
    cb.emit_cmp_imm(W::W32, 0u32, 0u32);
    let eq_ph = cb.emit_b_cond_ph(A64CondX::Eq);
    let lt_ph = cb.emit_b_cond_ph(A64CondX::Lt);
    cb.emit_mov_imm64_val(0u32, 2u64);
    done_patches.push(cb.emit_b_ph());
    let lt_w = cb.cur_word();
    cb.patch_b_cond(lt_ph, A64CondX::Lt, lt_w);
    cb.emit_mov_imm64_val(0u32, 0u64);
    done_patches.push(cb.emit_b_ph());
    let eq_w = cb.cur_word();
    cb.patch_b_cond(eq_ph, A64CondX::Eq, eq_w);
}

/// Emits synthesized `#[derive(Default)]` for struct or tuple `ty_id` (`fn() -> T`).
fn emit_derived_default_fn(
    mod_st: &mut LowerModule,
    prog: &MonoProgram,
    fid: FunId,
    ty_id: u32,
) -> EmittedFun with Alloc + div {
    mod_st.wl.tys.ensure_layout(prog, ty_id);
    let sz = mod_st.wl.tys.layouts[ty_id as usize].size;
    let n_fields = mod_st.wl.tys.layouts[ty_id as usize].fields.len();
    if sz == 0u32 {
        let mut cb = CodeBuf::new();
        cb.push(encode_ret());
        return cb.finalize_raw(fid);
    }
    let mut cb = CodeBuf::new();
    // [0..8) = dst_ptr (either x8 if sz > 16, or sp + 16 if sz <= 16)
    let buf_off: u32 = 16u32;
    let frame_sz = mono_align_up(buf_off.wrapping_add(if sz <= 16u32 { 16u32 } else { 0u32 }).wrapping_add(16u32), 16u32);
    if sz > 16u32 {
        cb.emit_store_off(W::W64, 8u32, 31u32, 0u32);
        cb.emit_mov_reg_val(W::W64, 0u32, 8u32);
        cb.emit_mov_imm64_val(1u32, 0u64);
        cb.emit_mov_imm64_val(2u32, sz as u64);
        cb.emit_bl_ext(EXT_MEMSET);
    } else {
        cb.emit_addr_off(9u32, 31u32, buf_off);
        cb.emit_store_off(W::W64, 9u32, 31u32, 0u32);
        cb.emit_store_off(W::W64, 31u32, 31u32, buf_off);
        cb.emit_store_off(W::W64, 31u32, 31u32, buf_off + 8u32);
    }
    let empty_t: Vec<(String, u32)> = Vec::new();
    let empty_c: Vec<(String, u64)> = Vec::new();
    let empty_args: Vec<u32> = Vec::new();
    for fi in 0usize..n_fields {
        let is_g = mod_st.wl.tys.layouts[ty_id as usize].fields[fi].is_ghost;
        let fty = mod_st.wl.tys.layouts[ty_id as usize].fields[fi].ty;
        let foff = mod_st.wl.tys.layouts[ty_id as usize].fields[fi].offset;
        let fsz = mod_st.wl.tys.layouts[ty_id as usize].fields[fi].size;
        if is_g || fsz == 0u32 {
            continue;
        }
        let is_zero_prim = mod_st.wl.tys.is_int(fty) || fty == TY_BOOL || fty == TY_CHAR || fty == TY_STR;
        if is_zero_prim {
            continue;
        }
        if let Option::Some(def_idx) = mod_st.wl.resolve_assoc_fn(
            prog,
            0usize,
            fty,
            "default",
            &Option::None,
            Option::None,
            &empty_t,
            &empty_c,
            &empty_args,
        ) {
            let cfid = mod_st.wl.insts[def_idx].fid;
            if fsz > 16u32 {
                cb.emit_load_off(W::W64, 9u32, 31u32, 0u32);
                cb.emit_addr_off(8u32, 9u32, foff);
                cb.emit_bl_target(Callee::Direct(cfid));
            } else {
                cb.emit_bl_target(Callee::Direct(cfid));
                cb.emit_load_off(W::W64, 9u32, 31u32, 0u32);
                if fsz == 1u32 {
                    cb.emit_store_off(W::W8, 0u32, 9u32, foff);
                } else if fsz == 2u32 {
                    cb.emit_store_off(W::W16, 0u32, 9u32, foff);
                } else if fsz == 4u32 {
                    cb.emit_store_off(W::W32, 0u32, 9u32, foff);
                } else if fsz <= 8u32 {
                    cb.emit_store_off(W::W64, 0u32, 9u32, foff);
                } else {
                    cb.emit_store_off(W::W64, 0u32, 9u32, foff);
                    cb.emit_store_off(W::W64, 1u32, 9u32, foff + 8u32);
                }
            }
        }
    }
    if sz <= 16u32 {
        cb.emit_load_off(W::W64, 0u32, 31u32, buf_off);
        if sz > 8u32 {
            cb.emit_load_off(W::W64, 1u32, 31u32, buf_off + 8u32);
        }
    }
    cb.push_res(encode_add_sub_imm(W::W64, false, false, 31u32, 29u32, 0u32, false), "ddef: sp");
    cb.push_res(encode_stp_ldp(true, 1u32, 29u32, 30u32, 31u32, 2i32), "ddef: ldp");
    cb.push(encode_ret());
    cb.finalize_with_prologue(fid, frame_sz)
}

/// Attempts to lower a `MonoFnInst` as a derived method, syscall, FFI, `#[ext_op]`, `#[prim]`,
/// or `lang/*` intrinsic. Returns `Option::None` for normal user/stdlib Tactile functions.
fn try_lower_special_fn(
    mod_st: &mut LowerModule,
    prog: &MonoProgram,
    inst_idx: usize,
) -> Option<EmittedFun> with Alloc + div {
    let fid = mod_st.wl.insts[inst_idx].fid;
    let file_idx = mod_st.wl.insts[inst_idx].file_idx;
    let item_id = mod_st.wl.insts[inst_idx].item_id;
    let impl_mem = mod_st.wl.insts[inst_idx].impl_member_idx;
    let self_ty_opt = mod_st.wl.insts[inst_idx].self_ty;
    let ret_ty = mod_st.wl.insts[inst_idx].ret_ty;
    let prim_tag = mod_st.wl.insts[inst_idx].prim_tag.clone();
    let ffi_tag = mod_st.wl.insts[inst_idx].ffi_tag.clone();
    let is_d_eq = mod_st.wl.insts[inst_idx].is_derived_eq;
    let is_d_clone = mod_st.wl.insts[inst_idx].is_derived_clone;
    let is_d_copy = mod_st.wl.insts[inst_idx].is_derived_copy;
    let is_d_hash = mod_st.wl.insts[inst_idx].is_derived_hash;
    let is_d_ord = mod_st.wl.insts[inst_idx].is_derived_ord;
    let is_d_default = mod_st.wl.insts[inst_idx].is_derived_default;

    // 0. Synthesized `#[derive(...)]`
    if is_d_eq {
        let st = match self_ty_opt { Option::Some(t) => t, Option::None => TY_UNIT };
        return Option::Some(emit_derived_eq_fn(mod_st, prog, fid, st));
    }
    if is_d_copy || is_d_clone {
        let st = match self_ty_opt { Option::Some(t) => t, Option::None => TY_UNIT };
        return Option::Some(emit_derived_clone_fn(mod_st, prog, fid, st, is_d_copy));
    }
    if is_d_hash {
        let st = match self_ty_opt { Option::Some(t) => t, Option::None => TY_UNIT };
        return Option::Some(emit_derived_hash_fn(mod_st, prog, fid, st));
    }
    if is_d_ord {
        let st = match self_ty_opt { Option::Some(t) => t, Option::None => TY_UNIT };
        return Option::Some(emit_derived_ord_fn(mod_st, prog, fid, st));
    }
    if is_d_default {
        let st = match self_ty_opt { Option::Some(t) => t, Option::None => TY_UNIT };
        return Option::Some(emit_derived_default_fn(mod_st, prog, fid, st));
    }

    // Extract fn name, body presence, and extra attrs (`#[ext_op]`, `#[syscall]`)
    let mut fn_name = String::new();
    let mut has_body = false;
    let mut extra_attrs = ExtraFnAttrs { ext_op: String::new(), syscall: String::new() };
    let mod_path = String::from_str(prog.file_mod_path(file_idx));
    let src = prog.file_src(file_idx);
    let arena = prog.file_arena(file_idx);
    if let Option::Some(it) = arena.items.get(item_id) {
        match impl_mem {
            Option::None => {
                extra_attrs = parse_extra_fn_attrs(src, arena, it.meta.attrs);
                if let ItemKind::Fn(f) = &it.kind {
                    fn_name = mono_decl_ident(src, f.name);
                    has_body = f.body.is_some();
                } else if let ItemKind::AsmFn(af) = &it.kind {
                    fn_name = mono_decl_ident(src, af.name);
                    has_body = af.templates.len() > 0usize;
                }
            }
            Option::Some(mi) => {
                if let ItemKind::Impl(imp) = &it.kind {
                    if mi < imp.members.len() {
                        extra_attrs = parse_extra_fn_attrs(src, arena, imp.members[mi].meta.attrs);
                        if let ImplMemberKind::Fn(f) = &imp.members[mi].kind {
                            fn_name = mono_decl_ident(src, f.name);
                            has_body = f.body.is_some();
                        }
                    }
                }
            }
        }
    }

    // 1. `#[syscall("...")]`
    if !extra_attrs.syscall.is_empty() {
        let sc = extra_attrs.syscall.as_str();
        let ext_opt: Option<u64> = if sc == "write" {
            Option::Some(EXT_SYS_WRITE)
        } else if sc == "read" {
            Option::Some(EXT_SYS_READ)
        } else if sc == "close" {
            Option::Some(EXT_SYS_CLOSE)
        } else if sc == "openat" {
            Option::Some(EXT_SYS_OPENAT)
        } else if sc == "open" {
            Option::Some(EXT_SYS_OPEN)
        } else if sc == "fstat" {
            Option::Some(EXT_SYS_FSTAT)
        } else if sc == "clock_gettime" {
            Option::Some(EXT_SYS_CLOCK_GETTIME)
        } else if sc == "getrlimit" {
            Option::Some(EXT_SYS_GETRLIMIT)
        } else if sc == "getrandom" {
            Option::Some(EXT_SYS_GETRANDOM)
        } else if sc == "mmap" {
            Option::Some(EXT_SYS_MMAP)
        } else if sc == "munmap" {
            Option::Some(EXT_SYS_MUNMAP)
        } else if sc == "exit" || sc == "exit_group" {
            Option::Some(EXT_SYS_EXIT)
        } else {
            Option::None
        };
        if let Option::Some(eid) = ext_opt {
            return Option::Some(emit_tail_ext_thunk(fid, eid));
        }
    }

    // 2. `#[ffi("...")]` (bodiless foreign functions)
    if !ffi_tag.is_empty() && !has_body {
        let ff = ffi_tag.as_str();
        let eid = if ff == "__tl_rt_mkdirat" {
            EXT_RT_MKDIRAT
        } else if ff == "__tl_rt_unlinkat" {
            EXT_RT_UNLINKAT
        } else if ff == "__tl_rt_renameat" {
            EXT_RT_RENAMEAT
        } else if ff == "__tl_rt_readdir" {
            EXT_RT_READDIR
        } else if ff == "__tl_rt_getcwd" {
            EXT_RT_GETCWD
        } else if ff == "__tl_rt_current_exe" {
            EXT_RT_CURRENT_EXE
        } else if ff == "__tl_rt_argv" {
            EXT_RT_ARGV
        } else if ff == "__tl_rt_envp" {
            EXT_RT_ENVP
        } else if ff == "__tl_rt_exec" {
            EXT_RT_EXEC
        } else {
            mod_st.intern_extern(ff)
        };
        return Option::Some(emit_tail_ext_thunk(fid, eid));
    }

    // 3. `#[ext_op(...)]`
    if !extra_attrs.ext_op.is_empty() {
        let eo = extra_attrs.ext_op.as_str();
        let t_arg = lookup_ty_subst(&mod_st.wl.insts[inst_idx].ty_subst, "T");
        let n_arg = lookup_const_subst(&mod_st.wl.insts[inst_idx].const_subst, "N");
        if eo == "size_of_def" {
            let t = match t_arg { Option::Some(x) => x, Option::None => TY_UNIT };
            let sz = mod_st.wl.tys.size_of(prog, t);
            let mut cb = CodeBuf::new();
            cb.emit_mov_imm64_val(0u32, sz as u64);
            cb.push(encode_ret());
            return Option::Some(cb.finalize_raw(fid));
        }
        if eo == "align_of_def" {
            let t = match t_arg { Option::Some(x) => x, Option::None => TY_UNIT };
            let al = mod_st.wl.tys.align_of(prog, t);
            let mut cb = CodeBuf::new();
            cb.emit_mov_imm64_val(0u32, al as u64);
            cb.push(encode_ret());
            return Option::Some(cb.finalize_raw(fid));
        }
        if eo == "needs_drop_def" {
            let mut cb = CodeBuf::new();
            cb.emit_mov_imm64_val(0u32, 0u64);
            cb.push(encode_ret());
            return Option::Some(cb.finalize_raw(fid));
        }
        if eo == "mem_swap_def" {
            let t = match t_arg { Option::Some(x) => x, Option::None => TY_UNIT };
            let sz = mod_st.wl.tys.size_of(prog, t);
            return Option::Some(emit_mem_swap_fn(fid, sz));
        }
        if eo == "mem_replace_def" {
            let t = match t_arg { Option::Some(x) => x, Option::None => TY_UNIT };
            let sz = mod_st.wl.tys.size_of(prog, t);
            return Option::Some(emit_mem_replace_fn(fid, sz));
        }
        if eo == "ptr_as_ref_at_def" {
            let t = match t_arg { Option::Some(x) => x, Option::None => TY_U8 };
            let esz = mod_st.wl.tys.size_of(prog, t);
            let mut cb = CodeBuf::new();
            if esz > 0u32 {
                cb.emit_mov_imm64_val(9u32, esz as u64);
                cb.push_res(encode_madd_msub(W::W64, false, 0u32, 1u32, 9u32, 0u32), "as_ref_at: madd");
            }
            cb.push(encode_ret());
            return Option::Some(cb.finalize_raw(fid));
        }
        if eo == "ptr_sub_def" {
            let t = match t_arg { Option::Some(x) => x, Option::None => TY_U8 };
            let esz = mod_st.wl.tys.size_of(prog, t);
            let mut cb = CodeBuf::new();
            if esz > 0u32 {
                cb.emit_mov_imm64_val(9u32, esz as u64);
                cb.push_res(encode_madd_msub(W::W64, true, 0u32, 1u32, 9u32, 0u32), "ptr_sub: msub");
            }
            cb.push(encode_ret());
            return Option::Some(cb.finalize_raw(fid));
        }
        if eo == "str_as_ptr_def" || eo == "from_utf8_proved_def" || eo == "array_from_ref_def" {
            let mut cb = CodeBuf::new();
            cb.push(encode_ret());
            return Option::Some(cb.finalize_raw(fid));
        }
        if eo == "clz64_def" {
            let mut cb = CodeBuf::new();
            cb.push_res(encode_bit_data1(W::W64, true, 0u32, 0u32), "clz64");
            cb.push(encode_ret());
            return Option::Some(cb.finalize_raw(fid));
        }
        if eo == "rbit64_def" {
            let mut cb = CodeBuf::new();
            cb.push_res(encode_bit_data1(W::W64, false, 0u32, 0u32), "rbit64");
            cb.push(encode_ret());
            return Option::Some(cb.finalize_raw(fid));
        }
        if eo == "popcnt64_def" {
            let mut cb = CodeBuf::new();
            cb.emit_mov_reg_val(W::W64, 9u32, 0u32);
            cb.emit_mov_imm64_val(0u32, 0u64);
            let lp = cb.cur_word();
            let done_ph = cb.emit_cbz_ph(W::W64, false, 9u32);
            cb.push_res(encode_add_sub_imm(W::W64, true, false, 10u32, 9u32, 1u32, false), "pop: sub1");
            cb.push_res(encode_alu_reg(W::W64, Bin::And, false, 9u32, 9u32, 10u32), "pop: and");
            cb.push_res(encode_add_sub_imm(W::W64, false, false, 0u32, 0u32, 1u32, false), "pop: inc");
            let b_ph = cb.emit_b_ph();
            cb.patch_b(b_ph, lp);
            let dw = cb.cur_word();
            cb.patch_cbz(done_ph, W::W64, false, 9u32, dw);
            cb.push(encode_ret());
            return Option::Some(cb.finalize_raw(fid));
        }
        if eo == "slice_split_at_mut_def" {
            // (xs: &mut [T] in x0,x1; mid: usize in x2; f: (fn,env) in x3,x4) -> R (x8 preserved)
            let t = match t_arg { Option::Some(x) => x, Option::None => TY_U8 };
            let esz = mod_st.wl.tys.size_of(prog, t);
            let mut cb = CodeBuf::new();
            cb.push_res(encode_stp_ldp(false, 2u32, 29u32, 30u32, 31u32, -2i32), "split: stp");
            cb.push_res(encode_add_sub_imm(W::W64, false, false, 29u32, 31u32, 0u32, false), "split: fp");
            cb.emit_mov_reg_val(W::W64, 16u32, 3u32); // fn_ptr
            cb.emit_mov_reg_val(W::W64, 9u32, 0u32);  // ptr
            cb.emit_mov_reg_val(W::W64, 10u32, 1u32); // len
            cb.emit_mov_reg_val(W::W64, 11u32, 2u32); // mid
            cb.emit_mov_reg_val(W::W64, 0u32, 4u32);  // env_ptr
            cb.emit_mov_reg_val(W::W64, 1u32, 9u32);  // left.ptr
            cb.emit_mov_reg_val(W::W64, 2u32, 11u32); // left.len = mid
            cb.emit_mov_imm64_val(12u32, esz as u64);
            cb.push_res(encode_madd_msub(W::W64, false, 3u32, 11u32, 12u32, 9u32), "split: hi_ptr");
            cb.push_res(encode_alu_reg(W::W64, Bin::Sub, false, 4u32, 10u32, 11u32), "split: hi_len");
            cb.push_res(encode_blr(16u32), "split: blr");
            cb.push_res(encode_stp_ldp(true, 1u32, 29u32, 30u32, 31u32, 2i32), "split: ldp");
            cb.push(encode_ret());
            return Option::Some(cb.finalize_raw(fid));
        }
        if eo == "array_update_slice_def" {
            // (xs: &mut [T; N] in x0; f: (fn, env) in x1, x2) -> R
            let n = match n_arg { Option::Some(v) => v, Option::None => 0u64 };
            let mut cb = CodeBuf::new();
            cb.push_res(encode_stp_ldp(false, 2u32, 29u32, 30u32, 31u32, -2i32), "aus: stp");
            cb.push_res(encode_add_sub_imm(W::W64, false, false, 29u32, 31u32, 0u32, false), "aus: fp");
            cb.emit_mov_reg_val(W::W64, 16u32, 1u32); // fn_ptr
            cb.emit_mov_reg_val(W::W64, 9u32, 0u32);  // arr_ptr
            cb.emit_mov_reg_val(W::W64, 0u32, 2u32);  // env_ptr
            cb.emit_mov_reg_val(W::W64, 1u32, 9u32);  // slice.ptr
            cb.emit_mov_imm64_val(2u32, n);           // slice.len
            cb.push_res(encode_blr(16u32), "aus: blr");
            cb.push_res(encode_stp_ldp(true, 1u32, 29u32, 30u32, 31u32, 2i32), "aus: ldp");
            cb.push(encode_ret());
            return Option::Some(cb.finalize_raw(fid));
        }
    }

    // 4. `#[prim("...")]`
    if !prim_tag.is_empty() {
        let p = prim_tag.as_str();
        if p == "trap" || p == "unreachable" {
            let mut cb = CodeBuf::new();
            cb.emit_mov_imm64_val(0u32, 0u64);
            cb.emit_bl_ext(EXT_TRAP);
            return Option::Some(cb.finalize_raw(fid));
        }
        if p == "select" {
            // select(cond: bool in x0, a, b)
            let sz = mod_st.wl.tys.size_of(prog, ret_ty);
            let mut cb = CodeBuf::new();
            if sz == 0u32 {
                cb.push(encode_ret());
                return Option::Some(cb.finalize_raw(fid));
            }
            if sz <= 8u32 {
                cb.emit_cmp_imm(W::W32, 0u32, 0u32);
                cb.push_res(encode_cond_sel(W::W64, false, A64CondX::Ne, 0u32, 1u32, 2u32), "sel8");
                cb.push(encode_ret());
                return Option::Some(cb.finalize_raw(fid));
            }
            if sz <= 16u32 {
                cb.emit_cmp_imm(W::W32, 0u32, 0u32);
                cb.push_res(encode_cond_sel(W::W64, false, A64CondX::Ne, 0u32, 1u32, 3u32), "sel16a");
                cb.push_res(encode_cond_sel(W::W64, false, A64CondX::Ne, 1u32, 2u32, 4u32), "sel16b");
                cb.push(encode_ret());
                return Option::Some(cb.finalize_raw(fid));
            }
            cb.emit_cmp_imm(W::W32, 0u32, 0u32);
            cb.push_res(encode_cond_sel(W::W64, false, A64CondX::Ne, 9u32, 1u32, 2u32), "selbig");
            cb.emit_mov_reg_val(W::W64, 10u32, 8u32);
            cb.emit_memcpy_const(10u32, 0u32, 9u32, 0u32, sz);
            cb.push_res(encode_add_sub_imm(W::W64, false, false, 31u32, 29u32, 0u32, false), "selbig: sp");
            cb.push_res(encode_stp_ldp(true, 1u32, 29u32, 30u32, 31u32, 2i32), "selbig: ldp");
            cb.push(encode_ret());
            return Option::Some(cb.finalize_with_prologue(fid, 16u32));
        }

        let (ty_p, op) = parse_prim_split(p);
        if let Option::Some(sty) = prim_prefix_to_ty(ty_p.as_str()) {
            let p0_opt: Option<u32> = if mod_st.wl.insts[inst_idx].param_tys.len() > 0usize {
                Option::Some(mod_st.wl.insts[inst_idx].param_tys[0usize])
            } else {
                Option::None
            };
            return Option::Some(emit_scalar_prim_fn(
                &mod_st.wl.tys,
                fid,
                sty,
                op.as_str(),
                p0_opt,
                ret_ty,
            ));
        }
        if ty_p.as_str() == "ptr" {
            let elem_ty = match self_ty_opt {
                Option::Some(st) => match mod_st.wl.tys.deref_inner(st) {
                    Option::Some(e) => e,
                    Option::None => match lookup_ty_subst(&mod_st.wl.insts[inst_idx].ty_subst, "T") {
                        Option::Some(e) => e,
                        Option::None => TY_U8,
                    },
                },
                Option::None => match lookup_ty_subst(&mod_st.wl.insts[inst_idx].ty_subst, "T") {
                    Option::Some(e) => e,
                    Option::None => TY_U8,
                },
            };
            let esz = mod_st.wl.tys.size_of(prog, elem_ty);
            if op.as_str() == "addr" {
                let mut cb = CodeBuf::new();
                cb.push(encode_ret());
                return Option::Some(cb.finalize_raw(fid));
            }
            if op.as_str() == "add" {
                let mut cb = CodeBuf::new();
                if esz > 0u32 {
                    cb.emit_mov_imm64_val(9u32, esz as u64);
                    cb.push_res(encode_madd_msub(W::W64, false, 0u32, 1u32, 9u32, 0u32), "ptr.add: madd");
                }
                cb.push(encode_ret());
                return Option::Some(cb.finalize_raw(fid));
            }
            if op.as_str() == "load" {
                return Option::Some(emit_ptr_load_fn(fid, esz));
            }
            if op.as_str() == "store" {
                return Option::Some(emit_ptr_store_fn(fid, esz));
            }
        }
        if ty_p.as_str() == "slice" {
            let elem_ty = match self_ty_opt {
                Option::Some(st) => match mod_st.wl.tys.get(st) {
                    MonoTy::Slice(e) | MonoTy::MutSlice(e) => *e,
                    _ => match lookup_ty_subst(&mod_st.wl.insts[inst_idx].ty_subst, "T") {
                        Option::Some(e) => e,
                        Option::None => TY_U8,
                    },
                },
                Option::None => match lookup_ty_subst(&mod_st.wl.insts[inst_idx].ty_subst, "T") {
                    Option::Some(e) => e,
                    Option::None => TY_U8,
                },
            };
            let esz = mod_st.wl.tys.size_of(prog, elem_ty);
            let mut cb = CodeBuf::new();
            if op.as_str() == "len" {
                cb.emit_mov_reg_val(W::W64, 0u32, 1u32);
                cb.push(encode_ret());
                return Option::Some(cb.finalize_raw(fid));
            }
            if op.as_str() == "index_chk" || op.as_str() == "get_unchecked" {
                // x0 = ptr, x1 = len, x2 = idx -> returns &T = ptr + idx * esz
                if esz > 0u32 {
                    cb.emit_mov_imm64_val(9u32, esz as u64);
                    cb.push_res(encode_madd_msub(W::W64, false, 0u32, 2u32, 9u32, 0u32), "sl_idx");
                }
                cb.push(encode_ret());
                return Option::Some(cb.finalize_raw(fid));
            }
            if op.as_str() == "update_chk" || op.as_str() == "update_unchecked" {
                // x0 = ptr, x1 = len, x2 = idx, val in x3(/x4) or ptr in x3
                if esz > 0u32 {
                    cb.emit_mov_imm64_val(9u32, esz as u64);
                    cb.push_res(encode_madd_msub(W::W64, false, 9u32, 2u32, 9u32, 0u32), "sl_upd");
                    if esz == 1u32 || esz == 2u32 || esz == 4u32 || esz == 8u32 {
                        cb.emit_store_off(scalar_w_for_size(esz), 3u32, 9u32, 0u32);
                        cb.push(encode_ret());
                        return Option::Some(cb.finalize_raw(fid));
                    }
                    if esz == 16u32 {
                        cb.emit_store_off(W::W64, 3u32, 9u32, 0u32);
                        cb.emit_store_off(W::W64, 4u32, 9u32, 8u32);
                        cb.push(encode_ret());
                        return Option::Some(cb.finalize_raw(fid));
                    }
                    // General
                    cb.emit_store_off(W::W64, 9u32, 31u32, 0u32);
                    cb.emit_store_off(W::W64, 3u32, 31u32, 8u32);
                    cb.emit_store_off(W::W64, 4u32, 31u32, 16u32);
                    cb.emit_load_off(W::W64, 9u32, 31u32, 0u32);
                    if esz <= 16u32 {
                        cb.emit_memcpy_const(9u32, 0u32, 31u32, 8u32, esz);
                    } else {
                        cb.emit_load_off(W::W64, 10u32, 31u32, 8u32);
                        cb.emit_memcpy_const(9u32, 0u32, 10u32, 0u32, esz);
                    }
                    cb.push_res(encode_add_sub_imm(W::W64, false, false, 31u32, 29u32, 0u32, false), "slu: sp");
                    cb.push_res(encode_stp_ldp(true, 1u32, 29u32, 30u32, 31u32, 2i32), "slu: ldp");
                    cb.push(encode_ret());
                    return Option::Some(cb.finalize_with_prologue(fid, 32u32));
                }
                cb.push(encode_ret());
                return Option::Some(cb.finalize_raw(fid));
            }
            if op.as_str() == "sub_slice_chk" || op.as_str() == "sub_slice_unchecked" {
                // x0 = ptr, x1 = len, x2 = lo, x3 = hi -> returns { ptr + lo*esz, hi - lo }
                if esz > 0u32 {
                    cb.emit_mov_imm64_val(9u32, esz as u64);
                    cb.push_res(encode_madd_msub(W::W64, false, 0u32, 2u32, 9u32, 0u32), "sl_sub: ptr");
                }
                cb.push_res(encode_alu_reg(W::W64, Bin::Sub, false, 1u32, 3u32, 2u32), "sl_sub: len");
                cb.push(encode_ret());
                return Option::Some(cb.finalize_raw(fid));
            }
        }
        if ty_p.as_str() == "str" {
            let mut cb = CodeBuf::new();
            if op.as_str() == "len" {
                cb.emit_mov_reg_val(W::W64, 0u32, 1u32);
                cb.push(encode_ret());
                return Option::Some(cb.finalize_raw(fid));
            }
            if op.as_str() == "as_bytes" {
                cb.push(encode_ret());
                return Option::Some(cb.finalize_raw(fid));
            }
            if op.as_str() == "sub_slice_chk" {
                // x0 = ptr, x1 = len, x2 = lo, x3 = hi
                cb.push_res(encode_alu_reg(W::W64, Bin::Add, false, 0u32, 0u32, 2u32), "str_sub: ptr");
                cb.push_res(encode_alu_reg(W::W64, Bin::Sub, false, 1u32, 3u32, 2u32), "str_sub: len");
                cb.push(encode_ret());
                return Option::Some(cb.finalize_raw(fid));
            }
        }
        if ty_p.as_str() == "array" {
            let mut elem_ty: u32 = TY_U8;
            let mut count: u64 = 0u64;
            if let Option::Some(st) = self_ty_opt {
                if let MonoTy::Array(e, n) = mod_st.wl.tys.get(st) {
                    elem_ty = *e;
                    count = *n;
                }
            }
            if let Option::Some(t) = lookup_ty_subst(&mod_st.wl.insts[inst_idx].ty_subst, "T") {
                elem_ty = t;
            }
            if let Option::Some(n) = lookup_const_subst(&mod_st.wl.insts[inst_idx].const_subst, "N") {
                count = n;
            }
            let esz = mod_st.wl.tys.size_of(prog, elem_ty);
            if op.as_str() == "len" {
                let mut cb = CodeBuf::new();
                cb.emit_mov_imm64_val(0u32, count);
                cb.push(encode_ret());
                return Option::Some(cb.finalize_raw(fid));
            }
            if op.as_str() == "index_chk" {
                // x0 = &arr, x1 = idx -> &arr[idx]
                let mut cb = CodeBuf::new();
                if esz > 0u32 {
                    cb.emit_mov_imm64_val(9u32, esz as u64);
                    cb.push_res(encode_madd_msub(W::W64, false, 0u32, 1u32, 9u32, 0u32), "arr_idx");
                }
                cb.push(encode_ret());
                return Option::Some(cb.finalize_raw(fid));
            }
            if op.as_str() == "splat" {
                let total_sz = mod_st.wl.tys.size_of(prog, ret_ty);
                return Option::Some(emit_array_splat_fn(fid, esz, count, total_sz));
            }
        }
        if ty_p.as_str() == "tok" {
            let n_params = mod_st.wl.insts[inst_idx].param_tys.len();
            if op.as_str() == "slice_of" {
                if n_params == 2usize {
                    let mut cb = CodeBuf::new();
                    cb.push(encode_ret());
                    return Option::Some(cb.finalize_raw(fid));
                }
                if n_params == 3usize {
                    // with_mut_slice_raw(ptr: x0, len: x1, f: x2=fn_ptr, x3=env_ptr) -> R
                    let mut cb = CodeBuf::new();
                    cb.push_res(encode_stp_ldp(false, 2u32, 29u32, 30u32, 31u32, -2i32), "wms: stp");
                    cb.push_res(encode_add_sub_imm(W::W64, false, false, 29u32, 31u32, 0u32, false), "wms: fp");
                    cb.emit_mov_reg_val(W::W64, 16u32, 2u32); // fn_ptr
                    cb.emit_mov_reg_val(W::W64, 9u32, 0u32);  // ptr
                    cb.emit_mov_reg_val(W::W64, 10u32, 1u32); // len
                    cb.emit_mov_reg_val(W::W64, 0u32, 3u32);  // env_ptr
                    cb.emit_mov_reg_val(W::W64, 1u32, 9u32);  // slice.ptr
                    cb.emit_mov_reg_val(W::W64, 2u32, 10u32); // slice.len
                    cb.push_res(encode_blr(16u32), "wms: blr");
                    cb.push_res(encode_stp_ldp(true, 1u32, 29u32, 30u32, 31u32, 2i32), "wms: ldp");
                    cb.push(encode_ret());
                    return Option::Some(cb.finalize_raw(fid));
                }
            }
            // All other tok.* are ghost no-ops
            let mut cb = CodeBuf::new();
            cb.push(encode_ret());
            return Option::Some(cb.finalize_raw(fid));
        }
    }

    // 5. Special `lang/*` and `std/ptr` intrinsics (`todo()`-bodied or NEON fast paths)
    if mod_path.as_str() == "lang::trap" && fn_name.as_str() == "todo" {
        let mut cb = CodeBuf::new();
        cb.emit_mov_imm64_val(0u32, 2u64);
        cb.emit_bl_ext(EXT_TRAP);
        return Option::Some(cb.finalize_raw(fid));
    }
    if mod_path.as_str() == "lang::ptr" {
        if fn_name.as_str() == "null" || fn_name.as_str() == "null_mut" {
            let mut cb = CodeBuf::new();
            cb.emit_mov_imm64_val(0u32, 0u64);
            cb.push(encode_ret());
            return Option::Some(cb.finalize_raw(fid));
        }
        if fn_name.as_str() == "dangling" || fn_name.as_str() == "dangling_mut" {
            let t = match lookup_ty_subst(&mod_st.wl.insts[inst_idx].ty_subst, "T") {
                Option::Some(x) => x,
                Option::None => TY_U8,
            };
            let al = mod_st.wl.tys.align_of(prog, t);
            let mut cb = CodeBuf::new();
            cb.emit_mov_imm64_val(0u32, if al == 0u32 { 1u64 } else { al as u64 });
            cb.push(encode_ret());
            return Option::Some(cb.finalize_raw(fid));
        }
        if fn_name.as_str() == "cast"
            || fn_name.as_str() == "cast_mut"
            || fn_name.as_str() == "cast_const"
            || fn_name.as_str() == "as_ref"
        {
            let mut cb = CodeBuf::new();
            cb.push(encode_ret());
            return Option::Some(cb.finalize_raw(fid));
        }
        if fn_name.as_str() == "write" {
            let elem_ty = match self_ty_opt {
                Option::Some(st) => match mod_st.wl.tys.deref_inner(st) {
                    Option::Some(e) => e,
                    Option::None => TY_U8,
                },
                Option::None => TY_U8,
            };
            let esz = mod_st.wl.tys.size_of(prog, elem_ty);
            return Option::Some(emit_ptr_store_fn(fid, esz));
        }
        if fn_name.as_str() == "with_mut" {
            // (self: *mut T in x0, f: (fn_ptr, env_ptr) in x1, x2) -> R (x8 preserved)
            let mut cb = CodeBuf::new();
            cb.push_res(encode_stp_ldp(false, 2u32, 29u32, 30u32, 31u32, -2i32), "wm: stp");
            cb.push_res(encode_add_sub_imm(W::W64, false, false, 29u32, 31u32, 0u32, false), "wm: fp");
            cb.emit_mov_reg_val(W::W64, 16u32, 1u32); // fn_ptr
            cb.emit_mov_reg_val(W::W64, 9u32, 0u32);  // self ptr
            cb.emit_mov_reg_val(W::W64, 0u32, 2u32);  // env_ptr
            cb.emit_mov_reg_val(W::W64, 1u32, 9u32);  // arg0 = &mut T
            cb.push_res(encode_blr(16u32), "wm: blr");
            cb.push_res(encode_stp_ldp(true, 1u32, 29u32, 30u32, 31u32, 2i32), "wm: ldp");
            cb.push(encode_ret());
            return Option::Some(cb.finalize_raw(fid));
        }
    }
    if mod_path.as_str() == "std::ptr"
        && (fn_name.as_str() == "move_nonoverlapping" || fn_name.as_str() == "copy_nonoverlapping")
    {
        // (src: x0, dst: x1, count: x2) -> memmove(dst, src, count * esz)
        let elem_ty = match self_ty_opt {
            Option::Some(st) => match mod_st.wl.tys.deref_inner(st) {
                Option::Some(e) => e,
                Option::None => match lookup_ty_subst(&mod_st.wl.insts[inst_idx].ty_subst, "T") {
                    Option::Some(e) => e,
                    Option::None => TY_U8,
                },
            },
            Option::None => match lookup_ty_subst(&mod_st.wl.insts[inst_idx].ty_subst, "T") {
                Option::Some(e) => e,
                Option::None => TY_U8,
            },
        };
        let esz = mod_st.wl.tys.size_of(prog, elem_ty);
        let mut cb = CodeBuf::new();
        if esz == 0u32 {
            cb.push(encode_ret());
            return Option::Some(cb.finalize_raw(fid));
        }
        cb.push_res(encode_stp_ldp(false, 2u32, 29u32, 30u32, 31u32, -2i32), "mvno: stp");
        cb.push_res(encode_add_sub_imm(W::W64, false, false, 29u32, 31u32, 0u32, false), "mvno: fp");
        let skip_ph = cb.emit_cbz_ph(W::W64, false, 2u32);
        cb.emit_mov_reg_val(W::W64, 9u32, 0u32); // src
        cb.emit_mov_reg_val(W::W64, 0u32, 1u32); // dst
        cb.emit_mov_reg_val(W::W64, 1u32, 9u32); // src
        cb.emit_mov_imm64_val(10u32, esz as u64);
        cb.push_res(encode_alu_reg(W::W64, Bin::Mul, false, 2u32, 2u32, 10u32), "mvno: mul");
        cb.emit_bl_ext(EXT_MEMMOVE);
        let done_w = cb.cur_word();
        cb.patch_cbz(skip_ph, W::W64, false, 2u32, done_w);
        cb.push_res(encode_stp_ldp(true, 1u32, 29u32, 30u32, 31u32, 2i32), "mvno: ldp");
        cb.push(encode_ret());
        return Option::Some(cb.finalize_raw(fid));
    }
    if mod_path.as_str() == "lang::array" {
        let mut elem_ty: u32 = TY_U8;
        let mut count: u64 = 0u64;
        if let Option::Some(st) = self_ty_opt {
            if let MonoTy::Array(e, n) = mod_st.wl.tys.get(st) {
                elem_ty = *e;
                count = *n;
            }
        }
        if let Option::Some(t) = lookup_ty_subst(&mod_st.wl.insts[inst_idx].ty_subst, "T") {
            elem_ty = t;
        }
        if let Option::Some(n) = lookup_const_subst(&mod_st.wl.insts[inst_idx].const_subst, "N") {
            count = n;
        }
        let esz = mod_st.wl.tys.size_of(prog, elem_ty);
        if fn_name.as_str() == "splat" {
            let total_sz = mod_st.wl.tys.size_of(prog, ret_ty);
            return Option::Some(emit_array_splat_fn(fid, esz, count, total_sz));
        }
        if fn_name.as_str() == "copy" {
            let total_sz = mod_st.wl.tys.size_of(prog, ret_ty);
            return Option::Some(emit_ptr_load_fn(fid, total_sz));
        }
        if fn_name.as_str() == "as_slice" {
            // x0 = &arr -> returns { x0, N }
            let mut cb = CodeBuf::new();
            cb.emit_mov_imm64_val(1u32, count);
            cb.push(encode_ret());
            return Option::Some(cb.finalize_raw(fid));
        }
        if fn_name.as_str() == "update" {
            // (self: &mut [T; N] in x0, i: usize in x1, f: (fn, env) in x2, x3) -> R
            let mut cb = CodeBuf::new();
            cb.push_res(encode_stp_ldp(false, 2u32, 29u32, 30u32, 31u32, -2i32), "au: stp");
            cb.push_res(encode_add_sub_imm(W::W64, false, false, 29u32, 31u32, 0u32, false), "au: fp");
            cb.emit_mov_reg_val(W::W64, 16u32, 2u32); // fn_ptr
            cb.emit_mov_reg_val(W::W64, 9u32, 0u32);  // arr_ptr
            cb.emit_mov_reg_val(W::W64, 10u32, 1u32); // idx
            cb.emit_mov_reg_val(W::W64, 0u32, 3u32);  // env_ptr
            if esz > 0u32 {
                cb.emit_mov_imm64_val(11u32, esz as u64);
                cb.push_res(encode_madd_msub(W::W64, false, 1u32, 10u32, 11u32, 9u32), "au: ptr");
            } else {
                cb.emit_mov_reg_val(W::W64, 1u32, 9u32);
            }
            cb.push_res(encode_blr(16u32), "au: blr");
            cb.push_res(encode_stp_ldp(true, 1u32, 29u32, 30u32, 31u32, 2i32), "au: ldp");
            cb.push(encode_ret());
            return Option::Some(cb.finalize_raw(fid));
        }
    }
    if mod_path.as_str() == "lang::slice" && fn_name.as_str() == "update" {
        let elem_ty = match self_ty_opt {
            Option::Some(st) => match mod_st.wl.tys.get(st) {
                MonoTy::Slice(e) | MonoTy::MutSlice(e) => *e,
                _ => TY_U8,
            },
            Option::None => TY_U8,
        };
        let esz = mod_st.wl.tys.size_of(prog, elem_ty);
        let idx_ty = if mod_st.wl.insts[inst_idx].param_tys.len() > 1usize {
            mod_st.wl.insts[inst_idx].param_tys[1usize]
        } else {
            TY_USIZE
        };
        let mut cb = CodeBuf::new();
        cb.push_res(encode_stp_ldp(false, 2u32, 29u32, 30u32, 31u32, -2i32), "su: stp");
        cb.push_res(encode_add_sub_imm(W::W64, false, false, 29u32, 31u32, 0u32, false), "su: fp");
        if idx_ty == TY_USIZE {
            // x0=ptr, x1=len, x2=idx, x3=fn_ptr, x4=env_ptr
            cb.emit_mov_reg_val(W::W64, 16u32, 3u32);
            cb.emit_mov_reg_val(W::W64, 9u32, 0u32);
            cb.emit_mov_reg_val(W::W64, 10u32, 2u32);
            cb.emit_mov_reg_val(W::W64, 0u32, 4u32);
            if esz > 0u32 {
                cb.emit_mov_imm64_val(11u32, esz as u64);
                cb.push_res(encode_madd_msub(W::W64, false, 1u32, 10u32, 11u32, 9u32), "su: ptr");
            } else {
                cb.emit_mov_reg_val(W::W64, 1u32, 9u32);
            }
        } else {
            // Range<usize>: x0=ptr, x1=len, x2=start, x3=end, x4=fn_ptr, x5=env_ptr
            cb.emit_mov_reg_val(W::W64, 16u32, 4u32);
            cb.emit_mov_reg_val(W::W64, 9u32, 0u32);
            cb.emit_mov_reg_val(W::W64, 10u32, 2u32);
            cb.emit_mov_reg_val(W::W64, 11u32, 3u32);
            cb.emit_mov_reg_val(W::W64, 0u32, 5u32);
            if esz > 0u32 {
                cb.emit_mov_imm64_val(12u32, esz as u64);
                cb.push_res(encode_madd_msub(W::W64, false, 1u32, 10u32, 12u32, 9u32), "sur: ptr");
            } else {
                cb.emit_mov_reg_val(W::W64, 1u32, 9u32);
            }
            cb.push_res(encode_alu_reg(W::W64, Bin::Sub, false, 2u32, 11u32, 10u32), "sur: len");
        }
        cb.push_res(encode_blr(16u32), "su: blr");
        cb.push_res(encode_stp_ldp(true, 1u32, 29u32, 30u32, 31u32, 2i32), "su: ldp");
        cb.push(encode_ret());
        return Option::Some(cb.finalize_raw(fid));
    }
    if mod_path.as_str() == "lang::option"
        && (fn_name.as_str() == "take" || fn_name.as_str() == "replace")
    {
        let opt_ty = match self_ty_opt { Option::Some(t) => t, Option::None => ret_ty };
        return Option::Some(emit_option_take_or_replace_fn(
            prog,
            &mut mod_st.wl.tys,
            fid,
            opt_ty,
            fn_name.as_str() == "replace",
        ));
    }
    if mod_path.as_str() == "std::str" && fn_name.as_str() == "from_utf8_proved" {
        let mut cb = CodeBuf::new();
        cb.push(encode_ret());
        return Option::Some(cb.finalize_raw(fid));
    }

    Option::None
}

// ---- Per-Function Lowering Context (`FnCtx`) --------------------------------------------------------

#[derive(Copy, Clone, Eq)]
struct LoweredVal {
    pub ty: u32,
    pub slot: u32,
    pub is_lval: bool,
    pub is_ptr: bool,
    pub is_never: bool,
}

impl LoweredVal {
    fn unit() -> LoweredVal {
        LoweredVal { ty: TY_UNIT, slot: 0u32, is_lval: false, is_ptr: false, is_never: false }
    }

    fn never() -> LoweredVal {
        LoweredVal { ty: TY_NEVER, slot: 0u32, is_lval: false, is_ptr: false, is_never: true }
    }
}

struct LocalEntry {
    pub name: String,
    pub ty: u32,
    pub slot: u32,
    pub is_ptr: bool,
    pub closure_ret: Option<u32>,
}

impl Drop for LocalEntry {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let LocalEntry { name, ty: _, slot: _, is_ptr: _, closure_ret: _ } = self;
        let _ = name;
    }
}

struct LoopEntry {
    pub label: String,
    pub cont_target: Option<usize>,
    pub cont_patches: Vec<usize>,
    pub break_patches: Vec<usize>,
    pub res_slot: Option<u32>,
    pub res_ty: u32,
    pub scope_depth: usize,
}

impl Drop for LoopEntry {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let LoopEntry {
            label,
            cont_target: _,
            cont_patches,
            break_patches,
            res_slot: _,
            res_ty: _,
            scope_depth: _,
        } = self;
        let _ = (label, cont_patches, break_patches);
    }
}

struct FailFrameEntry {
    pub frame_slot: u32,
    pub scope_depth: usize,
    pub check_phs: Vec<(usize, bool)>,
}

impl Drop for FailFrameEntry {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let FailFrameEntry {
            frame_slot: _,
            scope_depth: _,
            check_phs,
        } = self;
        let _ = check_phs;
    }
}

struct FnCtx {
    pub file_idx: usize,
    pub item_id: ItemId,
    pub impl_member_idx: Option<usize>,
    pub self_ty: Option<u32>,
    pub ty_subst: Vec<(String, u32)>,
    pub const_subst: Vec<(String, u64)>,
    pub ret_ty: u32,
    pub ret_mode: u8,
    pub ret_ptr_slot: u32,
    pub is_eff_handler: bool,
    pub eff_ret_ptr_slot: u32,
    pub may_fail: bool,
    pub in_unwind_defer: bool,
    pub code: CodeBuf,
    pub frame_off: u32,
    pub max_frame_off: u32,
    pub locals: Vec<LocalEntry>,
    pub local_floor: usize,
    pub inline_depth: u32,
    pub match_skip_top_tag: bool,
    pub match_cached_tag: Option<u32>,
    pub scope_local_marks: Vec<usize>,
    pub scope_frame_marks: Vec<u32>,
    pub defers: Vec<Vec<BlockId>>,
    pub loops: Vec<LoopEntry>,
    pub ret_patches: Vec<usize>,
    pub fail_unwind_phs: Vec<(usize, bool)>,
    pub fail_frame_stack: Vec<FailFrameEntry>,
    pub record_layouts: bool,
    pub raw_call_sites: Vec<RawCallSite>,
}

impl Drop for FnCtx {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let FnCtx {
            file_idx: _,
            item_id: _,
            impl_member_idx: _,
            self_ty: _,
            ty_subst,
            const_subst,
            ret_ty: _,
            ret_mode: _,
            ret_ptr_slot: _,
            is_eff_handler: _,
            eff_ret_ptr_slot: _,
            may_fail: _,
            in_unwind_defer: _,
            code,
            frame_off: _,
            max_frame_off: _,
            locals,
            local_floor: _,
            inline_depth: _,
            match_skip_top_tag: _,
            match_cached_tag: _,
            scope_local_marks,
            scope_frame_marks,
            defers,
            loops,
            ret_patches,
            fail_unwind_phs,
            fail_frame_stack,
            record_layouts: _,
            raw_call_sites,
        } = self;
        let _ = (
            ty_subst,
            const_subst,
            code,
            locals,
            scope_local_marks,
            scope_frame_marks,
            defers,
            loops,
            ret_patches,
            fail_unwind_phs,
            fail_frame_stack,
            raw_call_sites,
        );
    }
}

impl FnCtx {
    fn new(
        file_idx: usize,
        item_id: ItemId,
        impl_member_idx: Option<usize>,
        self_ty: Option<u32>,
        ty_subst: Vec<(String, u32)>,
        const_subst: Vec<(String, u64)>,
        ret_ty: u32,
        ret_mode: u8,
    ) -> FnCtx with Alloc {
        let mut scope_local_marks: Vec<usize> = Vec::with_capacity(16usize);
        scope_local_marks.push(0usize);
        let mut scope_frame_marks: Vec<u32> = Vec::with_capacity(16usize);
        scope_frame_marks.push(OUT_AREA);
        let mut defers: Vec<Vec<BlockId>> = Vec::with_capacity(16usize);
        defers.push(Vec::new());
        FnCtx {
            file_idx,
            item_id,
            impl_member_idx,
            self_ty,
            ty_subst,
            const_subst,
            ret_ty,
            ret_mode,
            ret_ptr_slot: 0u32,
            is_eff_handler: false,
            eff_ret_ptr_slot: 0u32,
            may_fail: false,
            in_unwind_defer: false,
            code: CodeBuf::new(),
            frame_off: OUT_AREA,
            max_frame_off: OUT_AREA,
            locals: Vec::with_capacity(32usize),
            local_floor: 0usize,
            inline_depth: 0u32,
            match_skip_top_tag: false,
            match_cached_tag: Option::None,
            scope_local_marks,
            scope_frame_marks,
            defers,
            loops: Vec::new(),
            ret_patches: Vec::new(),
            fail_unwind_phs: Vec::new(),
            fail_frame_stack: Vec::new(),
            record_layouts: false,
            raw_call_sites: Vec::new(),
        }
    }

    fn record_call_site_if_enabled(
        &mut self,
        mod_st: &mut LowerModule,
        prog: &MonoProgram,
    ) with Alloc + div {
        if !self.record_layouts {
            return;
        }
        let bl_word_idx = self.code.cur_word();
        let mut slots: Vec<RawLiveSlot> = Vec::new();
        for i in 0usize..self.locals.len() {
            if self.locals[i].is_ptr {
                continue;
            }
            let lty = self.locals[i].ty;
            let lslot = self.locals[i].slot;
            let sz = mod_st.wl.tys.size_of(prog, lty);
            if sz == 0u32 {
                continue;
            }
            let tp_opt: Option<String> = match mod_st.wl.tys.get(lty) {
                MonoTy::Struct { mod_path, name, .. } => {
                    Option::Some(join_two(mod_path.as_str(), name.as_str()))
                }
                MonoTy::Enum { mod_path, name, .. } => {
                    Option::Some(join_two(mod_path.as_str(), name.as_str()))
                }
                _ => Option::None,
            };
            if let Option::Some(type_path) = tp_opt {
                self.code.mark_sp_escaped(lslot);
                slots.push(RawLiveSlot { slot: lslot, size: sz, type_path });
            }
        }
        self.raw_call_sites.push(RawCallSite { bl_word_idx, slots });
    }

    /// Allocates an 8-byte-aligned stack slot of `size` bytes (padded up to a multiple of 8 bytes).
    fn alloc_slot(&mut self, size: u32, align: u32) -> u32 with Alloc {
        if size == 0u32 {
            return self.frame_off;
        }
        let al = if align > 8u32 { align } else { 8u32 };
        let off = mono_align_up(self.frame_off, al);
        let padded = mono_align_up(size, 8u32);
        let next = off.wrapping_add(padded);
        self.frame_off = next;
        if next > self.max_frame_off {
            self.max_frame_off = next;
        }
        self.code.record_slot(off, padded);
        off
    }

    fn alloc_ty_slot(&mut self, mod_st: &mut LowerModule, prog: &MonoProgram, ty_id: u32) -> u32 with Alloc + div {
        let sz = mod_st.wl.tys.size_of(prog, ty_id);
        let al = mod_st.wl.tys.align_of(prog, ty_id);
        self.alloc_slot(sz, al)
    }

    fn push_scope(&mut self) with Alloc {
        self.scope_local_marks.push(self.locals.len());
        self.scope_frame_marks.push(self.frame_off);
        self.defers.push(Vec::new());
    }

    fn pop_scope_no_frame_reset(&mut self) {
        if self.scope_local_marks.len() > 1usize {
            let mark = match self.scope_local_marks.pop() {
                Option::Some(m) => m,
                Option::None => 0usize,
            };
            while self.locals.len() > mark
                decreases self.locals.len() - mark
            {
                let _ = self.locals.pop();
            }
            let _ = self.scope_frame_marks.pop();
            let _ = self.defers.pop();
        }
    }

    fn restore_temp_frame(&mut self, mark: u32) {
        if self.frame_off > 2560u32 {
            let floor = if mark > 2560u32 { mark } else { 2560u32 };
            if self.frame_off > floor {
                self.frame_off = floor;
            }
        }
    }

    fn pop_scope_restore_frame(&mut self) {
        if self.scope_local_marks.len() > 1usize {
            let mark = match self.scope_local_marks.pop() {
                Option::Some(m) => m,
                Option::None => 0usize,
            };
            while self.locals.len() > mark
                decreases self.locals.len() - mark
            {
                let _ = self.locals.pop();
            }
            if let Option::Some(fm) = self.scope_frame_marks.pop() {
                self.restore_temp_frame(fm);
            }
            let _ = self.defers.pop();
        }
    }

    fn bind_local(&mut self, name: String, ty: u32, slot: u32, is_ptr: bool) with Alloc {
        if name.as_str() == "_" || name.is_empty() {
            return;
        }
        self.locals.push(LocalEntry { name, ty, slot, is_ptr, closure_ret: Option::None });
    }

    fn bind_local_closure(&mut self, name: String, ty: u32, slot: u32, ret_ty: u32) with Alloc {
        if name.as_str() == "_" || name.is_empty() {
            return;
        }
        self.locals.push(LocalEntry { name, ty, slot, is_ptr: false, closure_ret: Option::Some(ret_ty) });
    }

    fn lookup_local_closure_ret(&self, name: &str) -> Option<u32> {
        let mut i = self.locals.len();
        while i > self.local_floor
            decreases i
        {
            i -= 1usize;
            if self.locals[i].name.as_str() == name {
                return self.locals[i].closure_ret;
            }
        }
        Option::None
    }

    fn lookup_local(&self, name: &str) -> Option<(u32, u32, bool)> {
        let mut i = self.locals.len();
        while i > self.local_floor
            decreases i
        {
            i -= 1usize;
            if self.locals[i].name.as_str() == name {
                return Option::Some((self.locals[i].ty, self.locals[i].slot, self.locals[i].is_ptr));
            }
        }
        Option::None
    }

    fn emit_defers_for_top(&mut self, mod_st: &mut LowerModule, prog: &MonoProgram) with Alloc + div {
        let d_idx = self.defers.len() - 1usize;
        let mut blks: Vec<BlockId> = Vec::new();
        for i in 0usize..self.defers[d_idx].len() {
            blks.push(self.defers[d_idx][i]);
        }
        let mut i = blks.len();
        while i > 0usize
            decreases i
        {
            i -= 1usize;
            let _ = self.lower_block(mod_st, prog, blks[i], Option::None, Option::None);
        }
    }

    fn emit_defers_down_to(&mut self, mod_st: &mut LowerModule, prog: &MonoProgram, target_depth: usize) with Alloc + div {
        let mut d = self.defers.len();
        while d > target_depth
            decreases d
        {
            d -= 1usize;
            let mut blks: Vec<BlockId> = Vec::new();
            for i in 0usize..self.defers[d].len() {
                blks.push(self.defers[d][i]);
            }
            let mut i = blks.len();
            while i > 0usize
                decreases i
            {
                i -= 1usize;
                let _ = self.lower_block(mod_st, prog, blks[i], Option::None, Option::None);
            }
        }
    }

    fn has_defers_down_to(&self, target_depth: usize) -> bool {
        let mut d = self.defers.len();
        while d > target_depth
            decreases d
        {
            d -= 1usize;
            if self.defers[d].len() > 0usize {
                return true;
            }
        }
        false
    }

    fn emit_fail_pops_down_to(&mut self, target_depth: usize) with Alloc {
        let mut i = self.fail_frame_stack.len();
        while i > 0usize
            decreases i
        {
            i -= 1usize;
            if self.fail_frame_stack[i].scope_depth > target_depth {
                let fslot = self.fail_frame_stack[i].frame_slot;
                self.code.emit_addr_off(0u32, 31u32, fslot);
                self.code.emit_bl_ext(EXT_FAIL_POP);
            } else {
                break;
            }
        }
    }

    fn emit_fail_check_after_call(
        &mut self,
        mod_st: &mut LowerModule,
        prog: &MonoProgram,
    ) with Alloc + div {
        let in_handle = self.fail_frame_stack.len() > 0usize;
        if self.in_unwind_defer || (!self.may_fail && !in_handle) {
            return;
        }
        self.code.emit_bl_ext(EXT_FAIL_IS_ACTIVE);
        let target_depth = if in_handle {
            self.fail_frame_stack[self.fail_frame_stack.len() - 1usize].scope_depth
        } else {
            0usize
        };
        if !self.has_defers_down_to(target_depth) {
            let ph = self.code.emit_cbz_ph(W::W32, true, 0u32);
            if in_handle {
                let top = self.fail_frame_stack.len() - 1usize;
                self.fail_frame_stack.update(top, |ff| {
                    ff.check_phs.push((ph, true));
                });
            } else {
                self.fail_unwind_phs.push((ph, true));
            }
        } else {
            let ok_ph = self.code.emit_cbz_ph(W::W32, false, 0u32);
            let saved_ud = self.in_unwind_defer;
            self.in_unwind_defer = true;
            self.emit_defers_down_to(mod_st, prog, target_depth);
            self.in_unwind_defer = saved_ud;
            let b_ph = self.code.emit_b_ph();
            if in_handle {
                let top = self.fail_frame_stack.len() - 1usize;
                self.fail_frame_stack.update(top, |ff| {
                    ff.check_phs.push((b_ph, false));
                });
            } else {
                self.fail_unwind_phs.push((b_ph, false));
            }
            let ok_w = self.code.cur_word();
            self.code.patch_cbz(ok_ph, W::W32, false, 0u32, ok_w);
        }
    }

    fn emit_propagate_active_fail(
        &mut self,
        mod_st: &mut LowerModule,
        prog: &MonoProgram,
    ) with Alloc + div {
        let in_handle = self.fail_frame_stack.len() > 0usize;
        let target_depth = if in_handle {
            self.fail_frame_stack[self.fail_frame_stack.len() - 1usize].scope_depth
        } else {
            0usize
        };
        if self.has_defers_down_to(target_depth) {
            let saved_ud = self.in_unwind_defer;
            self.in_unwind_defer = true;
            self.emit_defers_down_to(mod_st, prog, target_depth);
            self.in_unwind_defer = saved_ud;
        }
        let b_ph = self.code.emit_b_ph();
        if in_handle {
            let top = self.fail_frame_stack.len() - 1usize;
            self.fail_frame_stack.update(top, |ff| {
                ff.check_phs.push((b_ph, false));
            });
        } else {
            self.fail_unwind_phs.push((b_ph, false));
        }
    }

    fn emit_fail_unwind_epilogue(&mut self) with Alloc {
        if self.fail_unwind_phs.len() == 0usize {
            return;
        }
        let unwind_w = self.code.cur_word();
        for ui in 0usize..self.fail_unwind_phs.len() {
            self.code.patch_fail_ph(self.fail_unwind_phs[ui], unwind_w);
        }
        if self.ret_mode == 1u8 {
            self.code.emit_mov_imm64_val(0u32, 0u64);
        } else if self.ret_mode == 2u8 {
            self.code.emit_mov_imm64_val(0u32, 0u64);
            self.code.emit_mov_imm64_val(1u32, 0u64);
        }
    }

    /// Loads the address of `val`'s storage into `rd`.
    fn emit_addr_of_val(&mut self, val: LoweredVal, rd: u32) with Alloc {
        if val.is_ptr {
            self.code.emit_load_off(W::W64, rd, 31u32, val.slot);
        } else {
            self.code.emit_addr_off(rd, 31u32, val.slot);
        }
    }

    /// Loads a scalar value (`1..=8` bytes) from `val` into `rd` (clobbers `x16`, `x17`).
    fn emit_load_scalar(
        &mut self,
        mod_st: &mut LowerModule,
        prog: &MonoProgram,
        val: LoweredVal,
        rd: u32,
    ) with Alloc + div {
        let sz = mod_st.wl.tys.size_of(prog, val.ty);
        if sz == 0u32 {
            self.code.emit_mov_imm64_val(rd, 0u64);
            return;
        }
        let w = scalar_w_for_size(sz);
        if val.is_ptr {
            self.code.emit_load_off(W::W64, 16u32, 31u32, val.slot);
            self.code.emit_load_off(w, rd, 16u32, 0u32);
        } else {
            self.code.emit_load_off(w, rd, 31u32, val.slot);
        }
    }

    /// Stores scalar register `rt` into `dst_slot` using exact width `sz` (safe for packed struct fields).
    fn emit_store_scalar_slot(
        &mut self,
        mod_st: &mut LowerModule,
        prog: &MonoProgram,
        ty_id: u32,
        rt: u32,
        dst_slot: u32,
    ) with Alloc + div {
        let sz = mod_st.wl.tys.size_of(prog, ty_id);
        if sz == 0u32 {
            return;
        }
        self.code.emit_store_off(scalar_w_for_size(sz), rt, 31u32, dst_slot);
    }

    /// Copies `val` (of any size!) into `[sp + dst_slot]`.
    fn emit_copy_val_to_slot(
        &mut self,
        mod_st: &mut LowerModule,
        prog: &MonoProgram,
        val: LoweredVal,
        dst_slot: u32,
    ) with Alloc + div {
        let sz = mod_st.wl.tys.size_of(prog, val.ty);
        if sz == 0u32 {
            return;
        }
        if !val.is_ptr && val.slot == dst_slot {
            return;
        }
        if val.is_ptr {
            self.code.emit_load_off(W::W64, 12u32, 31u32, val.slot);
            self.code.emit_memcpy_const(31u32, dst_slot, 12u32, 0u32, sz);
        } else {
            self.code.emit_memcpy_const(31u32, dst_slot, 31u32, val.slot, sz);
        }
    }

    /// Copies `val` into `[dst_ptr_reg + 0]` (`dst_ptr_reg` should be `13u32`, distinct from `12u32`).
    fn emit_copy_val_to_ptr(
        &mut self,
        mod_st: &mut LowerModule,
        prog: &MonoProgram,
        val: LoweredVal,
        dst_ptr_reg: u32,
    ) with Alloc + div {
        let sz = mod_st.wl.tys.size_of(prog, val.ty);
        if sz == 0u32 {
            return;
        }
        if val.is_ptr {
            self.code.emit_load_off(W::W64, 12u32, 31u32, val.slot);
            self.code.emit_memcpy_const(dst_ptr_reg, 0u32, 12u32, 0u32, sz);
        } else {
            self.code.emit_memcpy_const(dst_ptr_reg, 0u32, 31u32, val.slot, sz);
        }
    }

    /// Materializes `val` into a non-pointer stack slot (either `dst_opt` or a fresh temp slot).
    fn materialize_val(
        &mut self,
        mod_st: &mut LowerModule,
        prog: &MonoProgram,
        val: LoweredVal,
        dst_opt: Option<u32>,
    ) -> LoweredVal with Alloc + div {
        if val.is_never {
            return val;
        }
        let sz = mod_st.wl.tys.size_of(prog, val.ty);
        if sz == 0u32 {
            return LoweredVal { ty: val.ty, slot: 0u32, is_lval: false, is_ptr: false, is_never: false };
        }
        match dst_opt {
            Option::Some(dst) => {
                self.emit_copy_val_to_slot(mod_st, prog, val, dst);
                LoweredVal { ty: val.ty, slot: dst, is_lval: false, is_ptr: false, is_never: false }
            }
            Option::None => {
                if !val.is_ptr {
                    return val;
                }
                let s = self.alloc_ty_slot(mod_st, prog, val.ty);
                self.emit_copy_val_to_slot(mod_st, prog, val, s);
                LoweredVal { ty: val.ty, slot: s, is_lval: false, is_ptr: false, is_never: false }
            }
        }
    }

    /// Coerces `val` from `val.ty` to `target_ty` (slices, `&mut` -> `&`, `&Vec<T>` -> `&[T]`,
    /// `&String` -> `&str`, `&[T; N]` -> `&[T]`, int casts).
    fn coerce_val(
        &mut self,
        mod_st: &mut LowerModule,
        prog: &MonoProgram,
        val: LoweredVal,
        target_ty: u32,
        dst_opt: Option<u32>,
    ) -> LoweredVal with Alloc + div {
        if val.is_never || target_ty == TY_UNIT || val.ty == target_ty {
            if let Option::Some(dst) = dst_opt {
                if !val.is_never && target_ty != TY_UNIT {
                    self.emit_copy_val_to_slot(mod_st, prog, val, dst);
                    return LoweredVal { ty: val.ty, slot: dst, is_lval: false, is_ptr: false, is_never: false };
                }
            }
            return val;
        }

        // Check &mut T -> &T, &mut [T] -> &[T], &T -> *const T, &mut T -> *mut T / *const T
        let mut same_bits = false;
        let mut ref_array_info: Option<(u32, u64)> = Option::None;
        let mut ref_vec_inner: Option<u32> = Option::None;
        let mut ref_string_to_str = false;

        let from_kind_is_ref_or_ptr = mod_st.wl.tys.is_ref_or_ptr(val.ty);
        let to_kind_is_ref_or_ptr = mod_st.wl.tys.is_ref_or_ptr(target_ty);
        if from_kind_is_ref_or_ptr && to_kind_is_ref_or_ptr {
            same_bits = true;
        }
        if mod_st.wl.tys.is_fat_slice(val.ty) && mod_st.wl.tys.is_fat_slice(target_ty) {
            same_bits = true;
        }

        if !same_bits {
            if let Option::Some(inner) = mod_st.wl.tys.deref_inner(val.ty) {
                if mod_st.wl.tys.is_fat_slice(target_ty) {
                    match mod_st.wl.tys.get(inner) {
                        MonoTy::Array(e, n) => {
                            ref_array_info = Option::Some((*e, *n));
                        }
                        MonoTy::Struct { name, .. } => {
                            if name.as_str() == "Vec" {
                                ref_vec_inner = Option::Some(inner);
                            } else if name.as_str() == "String" && target_ty == TY_STR {
                                ref_string_to_str = true;
                            }
                        }
                        _ => {}
                    }
                }
            }
        }

        if same_bits {
            let mut out = val;
            out.ty = target_ty;
            if let Option::Some(dst) = dst_opt {
                self.emit_copy_val_to_slot(mod_st, prog, out, dst);
                return LoweredVal { ty: target_ty, slot: dst, is_lval: false, is_ptr: false, is_never: false };
            }
            return out;
        }

        if let Option::Some((_, count)) = ref_array_info {
            let dst = match dst_opt {
                Option::Some(d) => d,
                Option::None => self.alloc_slot(16u32, 8u32),
            };
            if count == 0u64 {
                self.code.emit_mov_imm64_val(9u32, 16u64);
            } else {
                self.emit_load_scalar(mod_st, prog, val, 9u32);
            }
            self.code.emit_store_off(W::W64, 9u32, 31u32, dst);
            self.code.emit_mov_imm64_val(10u32, count);
            self.code.emit_store_off(W::W64, 10u32, 31u32, dst + 8u32);
            return LoweredVal { ty: target_ty, slot: dst, is_lval: false, is_ptr: false, is_never: false };
        }

        if let Option::Some(vec_ty) = ref_vec_inner {
            // Read Vec { ptr, len, cap } fields directly via MonoLayout
            let dst = match dst_opt {
                Option::Some(d) => d,
                Option::None => self.alloc_slot(16u32, 8u32),
            };
            mod_st.wl.tys.ensure_layout(prog, vec_ty);
            let mut ptr_off: u32 = 0u32;
            let mut len_off: u32 = 8u32;
            for fi in 0usize..mod_st.wl.tys.layouts[vec_ty as usize].fields.len() {
                let fl = &mod_st.wl.tys.layouts[vec_ty as usize].fields[fi];
                if fl.name.as_str() == "ptr" {
                    ptr_off = fl.offset;
                } else if fl.name.as_str() == "len" {
                    len_off = fl.offset;
                }
            }
            self.emit_load_scalar(mod_st, prog, val, 9u32);
            self.code.emit_load_off(W::W64, 10u32, 9u32, ptr_off);
            self.code.emit_load_off(W::W64, 11u32, 9u32, len_off);
            self.code.emit_store_off(W::W64, 10u32, 31u32, dst);
            self.code.emit_store_off(W::W64, 11u32, 31u32, dst + 8u32);
            return LoweredVal { ty: target_ty, slot: dst, is_lval: false, is_ptr: false, is_never: false };
        }

        if ref_string_to_str {
            let dst = match dst_opt {
                Option::Some(d) => d,
                Option::None => self.alloc_slot(16u32, 8u32),
            };
            if let Option::Some(str_ty) = mod_st.wl.tys.deref_inner(val.ty) {
                mod_st.wl.tys.ensure_layout(prog, str_ty);
                let mut bytes_off: u32 = 0u32;
                let mut bytes_ty: u32 = TY_UNIT;
                for fi in 0usize..mod_st.wl.tys.layouts[str_ty as usize].fields.len() {
                    let fl = &mod_st.wl.tys.layouts[str_ty as usize].fields[fi];
                    if fl.name.as_str() == "bytes" {
                        bytes_off = fl.offset;
                        bytes_ty = fl.ty;
                    }
                }
                mod_st.wl.tys.ensure_layout(prog, bytes_ty);
                let mut ptr_off: u32 = 0u32;
                let mut len_off: u32 = 8u32;
                for fi in 0usize..mod_st.wl.tys.layouts[bytes_ty as usize].fields.len() {
                    let fl = &mod_st.wl.tys.layouts[bytes_ty as usize].fields[fi];
                    if fl.name.as_str() == "ptr" {
                        ptr_off = fl.offset;
                    } else if fl.name.as_str() == "len" {
                        len_off = fl.offset;
                    }
                }
                self.emit_load_scalar(mod_st, prog, val, 9u32);
                self.code.emit_load_off(W::W64, 10u32, 9u32, bytes_off + ptr_off);
                self.code.emit_load_off(W::W64, 11u32, 9u32, bytes_off + len_off);
                self.code.emit_store_off(W::W64, 10u32, 31u32, dst);
                self.code.emit_store_off(W::W64, 11u32, 31u32, dst + 8u32);
                return LoweredVal { ty: target_ty, slot: dst, is_lval: false, is_ptr: false, is_never: false };
            }
        }

        // Scalar int coercion
        if mod_st.wl.tys.is_int(val.ty) && mod_st.wl.tys.is_int(target_ty) {
            let dst = match dst_opt {
                Option::Some(d) => d,
                Option::None => self.alloc_ty_slot(mod_st, prog, target_ty),
            };
            self.emit_load_scalar(mod_st, prog, val, 9u32);
            emit_scalar_cast(&mut self.code, &mod_st.wl.tys, val.ty, target_ty, 9u32);
            self.emit_store_scalar_slot(mod_st, prog, target_ty, 9u32, dst);
            return LoweredVal { ty: target_ty, slot: dst, is_lval: false, is_ptr: false, is_never: false };
        }

        if let Option::Some(dst) = dst_opt {
            self.emit_copy_val_to_slot(mod_st, prog, val, dst);
            return LoweredVal { ty: val.ty, slot: dst, is_lval: false, is_ptr: false, is_never: false };
        }
        val
    }

    /// Emits an AAPCS64 call (either `Callee::Direct(fid)` or indirect closure `fn_ptr` in `fn_ptr_slot`).
    fn emit_abi_call(
        &mut self,
        mod_st: &mut LowerModule,
        prog: &MonoProgram,
        target_opt: Option<Callee>,
        fn_ptr_slot: Option<u32>,
        param_tys: &[u32],
        arg_vals: &[LoweredVal],
        ret_ty: u32,
        dst_opt: Option<u32>,
    ) -> LoweredVal with Alloc + div {
        let plan = compute_abi_plan(prog, &mut mod_st.wl.tys, param_tys, ret_ty);
        if plan.stack_bytes > OUT_AREA {
            self.code.set_err("a64_lower: outgoing stack args exceeded OUT_AREA");
        }

        // Step 1: Coerce every arg & prepare home slots (fresh copy for >16B args)
        let mut arg_slots: Vec<u32> = Vec::with_capacity(plan.params.len());
        for i in 0usize..plan.params.len() {
            let p = plan.params[i];
            if p.mode == 0u8 || i >= arg_vals.len() {
                arg_slots.push(0u32);
                continue;
            }
            let cv = self.coerce_val(mod_st, prog, arg_vals[i], p.ty, Option::None);
            if p.mode == 3u8 || p.mode == 6u8 {
                // >16B composite: pass freshly-materialized rvalue slots directly (zero-copy!), else copy
                let same_dst = match dst_opt {
                    Option::Some(d) => d == cv.slot,
                    Option::None => false,
                };
                if !cv.is_ptr && !cv.is_lval && cv.slot >= OUT_AREA && !same_dst {
                    arg_slots.push(cv.slot);
                } else {
                    let cs = self.alloc_slot(p.size, p.align);
                    self.emit_copy_val_to_slot(mod_st, prog, cv, cs);
                    arg_slots.push(cs);
                }
            } else {
                let mv = self.materialize_val(mod_st, prog, cv, Option::None);
                arg_slots.push(mv.slot);
            }
        }

        // Step 2: Allocate return slot
        let ret_slot: u32 = if plan.ret_mode == 0u8 {
            0u32
        } else {
            match dst_opt {
                Option::Some(d) => d,
                Option::None => self.alloc_slot(plan.ret_size, plan.ret_align),
            }
        };

        // Step 3: Store outgoing stack arguments (`mode == 4, 5, 6`) into `[sp + p.stack_off]`
        for i in 0usize..plan.params.len() {
            let p = plan.params[i];
            let s = arg_slots[i];
            if p.mode == 4u8 {
                if p.size == 1u32 || p.size == 2u32 || p.size == 4u32 || p.size == 8u32 {
                    self.code.emit_load_off(scalar_w_for_size(p.size), 9u32, 31u32, s);
                    self.code.emit_store_off(W::W64, 9u32, 31u32, p.stack_off);
                } else {
                    self.code.emit_store_off(W::W64, 31u32, 31u32, p.stack_off);
                    self.code.emit_memcpy_const(31u32, p.stack_off, 31u32, s, p.size);
                }
            } else if p.mode == 5u8 {
                self.code.emit_store_off(W::W64, 31u32, 31u32, p.stack_off);
                self.code.emit_store_off(W::W64, 31u32, 31u32, p.stack_off + 8u32);
                self.code.emit_memcpy_const(31u32, p.stack_off, 31u32, s, p.size);
            } else if p.mode == 6u8 {
                self.code.emit_addr_off(9u32, 31u32, s);
                self.code.emit_store_off(W::W64, 9u32, 31u32, p.stack_off);
            }
        }

        // Step 3b: Prepare clean 8B/16B padded copies for odd-sized GP register args (3,5,6,7,9..15 != 12)
        for i in 0usize..plan.params.len() {
            let p = plan.params[i];
            let s = arg_slots[i];
            if p.mode == 1u8
                && p.size != 1u32
                && p.size != 2u32
                && p.size != 4u32
                && p.size != 8u32
            {
                let ts = self.alloc_slot(8u32, 8u32);
                self.code.emit_store_off(W::W64, 31u32, 31u32, ts);
                self.code.emit_memcpy_const(31u32, ts, 31u32, s, p.size);
                arg_slots.update(i, |slot| { *slot = ts; });
            } else if p.mode == 2u8 && p.size != 12u32 && p.size != 16u32 {
                let ts = self.alloc_slot(16u32, 8u32);
                self.code.emit_store_off(W::W64, 31u32, 31u32, ts);
                self.code.emit_store_off(W::W64, 31u32, 31u32, ts + 8u32);
                self.code.emit_memcpy_const(31u32, ts, 31u32, s, p.size);
                arg_slots.update(i, |slot| { *slot = ts; });
            }
        }

        // Step 4: Load indirect return buffer into `x8` if `ret_mode == 3`
        if plan.ret_mode == 3u8 {
            self.code.emit_addr_off(8u32, 31u32, ret_slot);
        }

        // Step 5: Load GP register arguments (`x0..x7`) using exact byte widths
        for i in 0usize..plan.params.len() {
            let p = plan.params[i];
            let s = arg_slots[i];
            if p.mode == 1u8 {
                if p.size == 1u32 || p.size == 2u32 || p.size == 4u32 || p.size == 8u32 {
                    self.code.emit_load_off(scalar_w_for_size(p.size), p.reg, 31u32, s);
                } else {
                    self.code.emit_load_off(W::W64, p.reg, 31u32, s);
                }
            } else if p.mode == 2u8 {
                self.code.emit_load_off(W::W64, p.reg, 31u32, s);
                if p.size == 12u32 {
                    self.code.emit_load_off(W::W32, p.reg + 1u32, 31u32, s + 8u32);
                } else {
                    self.code.emit_load_off(W::W64, p.reg + 1u32, 31u32, s + 8u32);
                }
            } else if p.mode == 3u8 {
                self.code.emit_addr_off(p.reg, 31u32, s);
            }
        }

        // Step 6: Emit `bl` or `blr x16`
        match target_opt {
            Option::Some(callee) => {
                self.record_call_site_if_enabled(mod_st, prog);
                self.code.emit_bl_target(callee);
            }
            Option::None => {
                if let Option::Some(fps) = fn_ptr_slot {
                    self.code.emit_load_off(W::W64, 16u32, 31u32, fps);
                    self.record_call_site_if_enabled(mod_st, prog);
                    self.code.push_res(encode_blr(16u32), "a64_lower: blr");
                }
            }
        }

        let callee_may_fail = match target_opt {
            Option::Some(Callee::Extern(_)) => false,
            _ => true,
        };
        let check_fail = callee_may_fail
            && !self.in_unwind_defer
            && (self.may_fail || self.fail_frame_stack.len() > 0usize);

        // Step 7: Store return value from `x0` / `x0, x1` using EXACT `ret_size` (never clobbering past `ret_slot + ret_size`!)
        if ret_ty == TY_NEVER {
            if check_fail {
                self.emit_fail_check_after_call(mod_st, prog);
            }
            return LoweredVal::never();
        }
        let defer_store_to_dst = check_fail
            && dst_opt.is_some()
            && self.fail_frame_stack.len() > 0usize
            && (plan.ret_mode == 1u8 || plan.ret_mode == 2u8);
        if defer_store_to_dst {
            let save_s = self.alloc_slot(if plan.ret_mode == 2u8 { 16u32 } else { 8u32 }, 8u32);
            self.code.emit_store_off(W::W64, 0u32, 31u32, save_s);
            if plan.ret_mode == 2u8 {
                self.code.emit_store_off(W::W64, 1u32, 31u32, save_s + 8u32);
            }
            self.emit_fail_check_after_call(mod_st, prog);
            self.code.emit_load_off(W::W64, 0u32, 31u32, save_s);
            if plan.ret_mode == 2u8 {
                self.code.emit_load_off(W::W64, 1u32, 31u32, save_s + 8u32);
            }
        }
        if plan.ret_mode == 1u8 {
            if plan.ret_size == 1u32 || plan.ret_size == 2u32 || plan.ret_size == 4u32 || plan.ret_size == 8u32 {
                self.code.emit_store_off(scalar_w_for_size(plan.ret_size), 0u32, 31u32, ret_slot);
            } else {
                let ts = self.alloc_slot(8u32, 8u32);
                self.code.emit_store_off(W::W64, 0u32, 31u32, ts);
                self.code.emit_memcpy_const(31u32, ret_slot, 31u32, ts, plan.ret_size);
            }
        } else if plan.ret_mode == 2u8 {
            if plan.ret_size == 16u32 {
                self.code.emit_store_off(W::W64, 0u32, 31u32, ret_slot);
                self.code.emit_store_off(W::W64, 1u32, 31u32, ret_slot + 8u32);
            } else if plan.ret_size == 12u32 {
                self.code.emit_store_off(W::W64, 0u32, 31u32, ret_slot);
                self.code.emit_store_off(W::W32, 1u32, 31u32, ret_slot + 8u32);
            } else {
                let ts = self.alloc_slot(16u32, 8u32);
                self.code.emit_store_off(W::W64, 0u32, 31u32, ts);
                self.code.emit_store_off(W::W64, 1u32, 31u32, ts + 8u32);
                self.code.emit_memcpy_const(31u32, ret_slot, 31u32, ts, plan.ret_size);
            }
        }
        if check_fail && !defer_store_to_dst {
            self.emit_fail_check_after_call(mod_st, prog);
        }
        LoweredVal {
            ty: ret_ty,
            slot: ret_slot,
            is_lval: false,
            is_ptr: false,
            is_never: false,
        }
    }

    /// Stores `ret_val` into the ABI return registers/`*x8` and branches to the function epilogue.
    fn emit_return_val(
        &mut self,
        mod_st: &mut LowerModule,
        prog: &MonoProgram,
        val: LoweredVal,
    ) with Alloc + div {
        if val.is_never {
            return;
        }
        let cv = self.coerce_val(mod_st, prog, val, self.ret_ty, Option::None);
        let rsz = mod_st.wl.tys.size_of(prog, self.ret_ty);
        if self.ret_mode == 1u8 {
            let mv = self.materialize_val(mod_st, prog, cv, Option::None);
            if rsz == 1u32 || rsz == 2u32 || rsz == 4u32 || rsz == 8u32 {
                self.code.emit_load_off(scalar_w_for_size(rsz), 0u32, 31u32, mv.slot);
            } else {
                let ts = self.alloc_slot(8u32, 8u32);
                self.code.emit_store_off(W::W64, 31u32, 31u32, ts);
                self.code.emit_memcpy_const(31u32, ts, 31u32, mv.slot, rsz);
                self.code.emit_load_off(W::W64, 0u32, 31u32, ts);
            }
        } else if self.ret_mode == 2u8 {
            let mv = self.materialize_val(mod_st, prog, cv, Option::None);
            if rsz == 16u32 {
                self.code.emit_load_off(W::W64, 0u32, 31u32, mv.slot);
                self.code.emit_load_off(W::W64, 1u32, 31u32, mv.slot + 8u32);
            } else if rsz == 12u32 {
                self.code.emit_load_off(W::W64, 0u32, 31u32, mv.slot);
                self.code.emit_load_off(W::W32, 1u32, 31u32, mv.slot + 8u32);
            } else {
                let ts = self.alloc_slot(16u32, 8u32);
                self.code.emit_store_off(W::W64, 31u32, 31u32, ts);
                self.code.emit_store_off(W::W64, 31u32, 31u32, ts + 8u32);
                self.code.emit_memcpy_const(31u32, ts, 31u32, mv.slot, rsz);
                self.code.emit_load_off(W::W64, 0u32, 31u32, ts);
                self.code.emit_load_off(W::W64, 1u32, 31u32, ts + 8u32);
            }
        } else if self.ret_mode == 3u8 {
            self.code.emit_load_off(W::W64, 13u32, 31u32, self.ret_ptr_slot);
            self.emit_copy_val_to_ptr(mod_st, prog, cv, 13u32);
        }
        self.ret_patches.push(self.code.emit_b_ph());
    }
}

// ---- Pattern Matching & Irrefutable Binding (with Match Ergonomics) ---------------------------------

fn eval_range_end_val(
    prog: &MonoProgram,
    file_idx: usize,
    re: &RangeEndAst,
    self_ty: Option<u32>,
    const_subst: &Vec<(String, u64)>,
) -> Option<u64> with Alloc + div {
    match re {
        RangeEndAst::Int { neg, lit, .. } => {
            let raw = match lit.value_u64 { Option::Some(x) => x, Option::None => 0u64 };
            if *neg {
                Option::Some(0u64.wrapping_sub(raw))
            } else {
                Option::Some(raw)
            }
        }
        RangeEndAst::Char(c, _) => Option::Some((*c as u32) as u64),
        RangeEndAst::Byte(b, _) => Option::Some(*b as u64),
        RangeEndAst::Path(tp) => {
            // Try const or assoc const
            let src = prog.file_src(file_idx);
            let mut segs: Vec<String> = Vec::with_capacity(tp.segs.len());
            for i in 0usize..tp.segs.len() {
                segs.push(mono_path_seg_str(src, tp.segs[i].kind));
            }
            if let Option::Some((cm, cn)) = prog.resolve_path_item(file_idx, &segs) {
                let fk = join_two(cm.as_str(), cn.as_str());
                if let Option::Some((cf, ci)) = prog.consts.get(&fk) {
                    if let Option::Some(it) = prog.file_arena(*cf).items.get(*ci) {
                        if let ItemKind::Const(c) = &it.kind {
                            return eval_const_item_value(prog, *cf, c);
                        }
                    }
                }
            }
            let _ = (self_ty, const_subst);
            Option::None
        }
        RangeEndAst::QualPath(_) => Option::None,
    }
}

/// Projects field `(foff, fty)` from a `LoweredVal` (zero-copy when `!base.is_ptr`).
fn project_val_field(
    ctx: &mut FnCtx,
    base: LoweredVal,
    foff: u32,
    fty: u32,
) -> LoweredVal with Alloc {
    if !base.is_ptr {
        LoweredVal {
            ty: fty,
            slot: base.slot.wrapping_add(foff),
            is_lval: base.is_lval,
            is_ptr: false,
            is_never: false,
        }
    } else {
        let ps = ctx.alloc_slot(8u32, 8u32);
        ctx.code.emit_load_off(W::W64, 9u32, 31u32, base.slot);
        if foff > 0u32 {
            ctx.code.emit_addr_off(9u32, 9u32, foff);
        }
        ctx.code.emit_store_off(W::W64, 9u32, 31u32, ps);
        LoweredVal {
            ty: fty,
            slot: ps,
            is_lval: base.is_lval,
            is_ptr: true,
            is_never: false,
        }
    }
}

/// Dereferences a `LoweredVal` whose type is `Ref(T)` / `MutRef(T)` / `Ptr(T)` / `MutPtr(T)`
/// into a `LoweredVal` with `ty = T` and `is_ptr = true`.
fn deref_val_once(ctx: &mut FnCtx, val: LoweredVal, inner_ty: u32) -> LoweredVal with Alloc {
    if !val.is_ptr {
        // `val.slot` directly holds the 8-byte pointer!
        LoweredVal {
            ty: inner_ty,
            slot: val.slot,
            is_lval: true,
            is_ptr: true,
            is_never: false,
        }
    } else {
        let ps = ctx.alloc_slot(8u32, 8u32);
        ctx.code.emit_load_off(W::W64, 9u32, 31u32, val.slot);
        ctx.code.emit_load_off(W::W64, 9u32, 9u32, 0u32);
        ctx.code.emit_store_off(W::W64, 9u32, 31u32, ps);
        LoweredVal {
            ty: inner_ty,
            slot: ps,
            is_lval: true,
            is_ptr: true,
            is_never: false,
        }
    }
}

/// Applies match ergonomics: peels `&T` / `&mut T` off `val` and updates `bind_mode` (`1 = &`, `2 = &mut`).
fn peel_ref_for_pat(
    ctx: &mut FnCtx,
    mod_st: &LowerModule,
    mut val: LoweredVal,
    mut bind_mode: u8,
) -> (LoweredVal, u8) with Alloc {
    let mut hops: u32 = 0u32;
    while hops < 4u32
        decreases 4u32 - hops
    {
        let next_opt: Option<(u32, u8)> = match mod_st.wl.tys.get(val.ty) {
            MonoTy::Ref(inner) => Option::Some((*inner, 1u8)),
            MonoTy::MutRef(inner) => Option::Some((*inner, if bind_mode == 1u8 { 1u8 } else { 2u8 })),
            _ => Option::None,
        };
        match next_opt {
            Option::Some((inner, bm)) => {
                val = deref_val_once(ctx, val, inner);
                bind_mode = bm;
                hops += 1u32;
            }
            Option::None => break,
        }
    }
    (val, bind_mode)
}

/// Binds a single identifier `name` to `val` respecting match-ergonomics `bind_mode` (`0=val, 1=&, 2=&mut`).
fn bind_pat_ident(
    ctx: &mut FnCtx,
    mod_st: &mut LowerModule,
    prog: &MonoProgram,
    name: String,
    val: LoweredVal,
    bind_mode: u8,
) with Alloc + div {
    if name.as_str() == "_" || name.is_empty() {
        return;
    }
    if bind_mode == 0u8 {
        let s = ctx.alloc_ty_slot(mod_st, prog, val.ty);
        ctx.emit_copy_val_to_slot(mod_st, prog, val, s);
        ctx.bind_local(name, val.ty, s, false);
    } else if mod_st.wl.tys.is_fat_slice(val.ty) {
        // Fat slice &str / &[T] stays a fat slice
        let s = ctx.alloc_ty_slot(mod_st, prog, val.ty);
        ctx.emit_copy_val_to_slot(mod_st, prog, val, s);
        ctx.bind_local(name, val.ty, s, false);
    } else {
        let ref_ty = if bind_mode == 2u8 {
            mod_st.wl.tys.intern(MonoTy::MutRef(val.ty))
        } else {
            mod_st.wl.tys.intern(MonoTy::Ref(val.ty))
        };
        let ps = ctx.alloc_slot(8u32, 8u32);
        ctx.emit_addr_of_val(val, 9u32);
        ctx.code.emit_store_off(W::W64, 9u32, 31u32, ps);
        ctx.bind_local(name, ref_ty, ps, false);
    }
}

/// Emits a refutable pattern test + bindings. Appends branch-to-mismatch word indices to `fail_patches`.
/// Note: every entry appended to `fail_patches` is an unconditional `b` (`encode_b`) emitted right after
/// a short conditional skip, so callers can patch ALL of `fail_patches` uniformly via `patch_b`!
fn emit_pat_match(
    ctx: &mut FnCtx,
    mod_st: &mut LowerModule,
    prog: &MonoProgram,
    pat_id: PatId,
    val: LoweredVal,
    bind_mode: u8,
    fail_patches: &mut Vec<usize>,
) with Alloc + div {
    let fidx = ctx.file_idx;
    let src = prog.file_src(fidx);
    let arena = prog.file_arena(fidx);
    let skip_top_tag = ctx.match_skip_top_tag;
    let cached_top_tag = ctx.match_cached_tag;
    ctx.match_skip_top_tag = false;
    ctx.match_cached_tag = Option::None;
    let Option::Some(pat) = arena.pats.get(pat_id) else {
        return;
    };
    match &pat.kind {
        PatKind::Wild | PatKind::Error | PatKind::Splice(_) => {}
        PatKind::Ident { name, subpat, .. } => {
            let nm = mono_span_ident(src, *name);
            // Check if bare identifier is actually a unit enum variant or const!
            let (peeled, _) = peel_ref_for_pat(ctx, mod_st, val, bind_mode);
            mod_st.wl.tys.ensure_layout(prog, peeled.ty);
            let mut matched_var: Option<u64> = Option::None;
            if subpat.is_none() && mod_st.wl.tys.layouts[peeled.ty as usize].tag_size > 0u32 {
                for vi in 0usize..mod_st.wl.tys.layouts[peeled.ty as usize].variants.len() {
                    let vl = &mod_st.wl.tys.layouts[peeled.ty as usize].variants[vi];
                    if vl.name.as_str() == nm.as_str() && vl.fields.len() == 0usize {
                        matched_var = Option::Some(vl.discr);
                        break;
                    }
                }
            }
            if let Option::Some(discr) = matched_var {
                if !skip_top_tag {
                    match cached_top_tag {
                        Option::Some(ts) => ctx.code.emit_load_off(W::W32, 10u32, 31u32, ts),
                        Option::None => {
                            ctx.emit_addr_of_val(peeled, 9u32);
                            ctx.code.emit_load_off(W::W32, 10u32, 9u32, 0u32);
                        }
                    }
                    ctx.code.emit_mov_imm64_val(11u32, discr);
                    ctx.code.emit_cmp_reg(W::W32, 10u32, 11u32);
                    let ok_ph = ctx.code.emit_b_cond_ph(A64CondX::Eq);
                    fail_patches.push(ctx.code.emit_b_ph());
                    let ok_w = ctx.code.cur_word();
                    ctx.code.patch_b_cond(ok_ph, A64CondX::Eq, ok_w);
                }
                return;
            }
            if let Option::Some(sp) = *subpat {
                emit_pat_match(ctx, mod_st, prog, sp, val, bind_mode, fail_patches);
            }
            bind_pat_ident(ctx, mod_st, prog, nm, val, bind_mode);
        }
        PatKind::Ref { inner, .. } => {
            let inner_ty_opt = mod_st.wl.tys.deref_inner(val.ty);
            let derefed = match inner_ty_opt {
                Option::Some(it) => deref_val_once(ctx, val, it),
                Option::None => val,
            };
            emit_pat_match(ctx, mod_st, prog, *inner, derefed, 0u8, fail_patches);
        }
        PatKind::Lit(lit) => {
            let (peeled, _) = peel_ref_for_pat(ctx, mod_st, val, bind_mode);
            match lit {
                LitAst::Bool(b) => {
                    ctx.emit_load_scalar(mod_st, prog, peeled, 9u32);
                    ctx.code.emit_cmp_imm(W::W32, 9u32, if *b { 1u32 } else { 0u32 });
                    let ok_ph = ctx.code.emit_b_cond_ph(A64CondX::Eq);
                    fail_patches.push(ctx.code.emit_b_ph());
                    let ok_w = ctx.code.cur_word();
                    ctx.code.patch_b_cond(ok_ph, A64CondX::Eq, ok_w);
                }
                LitAst::Char(c) => {
                    ctx.emit_load_scalar(mod_st, prog, peeled, 9u32);
                    ctx.code.emit_mov_imm64_val(10u32, (*c as u32) as u64);
                    ctx.code.emit_cmp_reg(W::W32, 9u32, 10u32);
                    let ok_ph = ctx.code.emit_b_cond_ph(A64CondX::Eq);
                    fail_patches.push(ctx.code.emit_b_ph());
                    let ok_w = ctx.code.cur_word();
                    ctx.code.patch_b_cond(ok_ph, A64CondX::Eq, ok_w);
                }
                LitAst::Byte(b) => {
                    ctx.emit_load_scalar(mod_st, prog, peeled, 9u32);
                    ctx.code.emit_cmp_imm(W::W32, 9u32, *b as u32);
                    let ok_ph = ctx.code.emit_b_cond_ph(A64CondX::Eq);
                    fail_patches.push(ctx.code.emit_b_ph());
                    let ok_w = ctx.code.cur_word();
                    ctx.code.patch_b_cond(ok_ph, A64CondX::Eq, ok_w);
                }
                LitAst::Int { neg, data } => {
                    let raw = match data.value_u64 { Option::Some(x) => x, Option::None => 0u64 };
                    let v = if *neg { 0u64.wrapping_sub(raw) } else { raw };
                    ctx.emit_load_scalar(mod_st, prog, peeled, 9u32);
                    emit_norm_scalar(&mut ctx.code, &mod_st.wl.tys, peeled.ty, 9u32);
                    ctx.code.emit_mov_imm64_val(10u32, v);
                    emit_norm_scalar(&mut ctx.code, &mod_st.wl.tys, peeled.ty, 10u32);
                    ctx.code.emit_cmp_reg(W::W64, 9u32, 10u32);
                    let ok_ph = ctx.code.emit_b_cond_ph(A64CondX::Eq);
                    fail_patches.push(ctx.code.emit_b_ph());
                    let ok_w = ctx.code.cur_word();
                    ctx.code.patch_b_cond(ok_ph, A64CondX::Eq, ok_w);
                }
                LitAst::Str(sp) | LitAst::RawStr { span: sp, .. } | LitAst::ByteStr(sp) => {
                    let bs = match lit {
                        LitAst::ByteStr(_) => decode_byte_str_lit_bytes(src, *sp),
                        _ => decode_str_lit_bytes(src, *sp),
                    };
                    let blen = bs.len() as u64;
                    // Load `len` directly without escaping `peeled` when `!peeled.is_ptr`!
                    if peeled.is_ptr {
                        ctx.code.emit_load_off(W::W64, 9u32, 31u32, peeled.slot);
                        ctx.code.emit_load_off(W::W64, 10u32, 9u32, 8u32);
                    } else {
                        ctx.code.emit_load_off(W::W64, 10u32, 31u32, peeled.slot + 8u32);
                    }
                    if blen < 4096u64 {
                        ctx.code.emit_cmp_imm(W::W64, 10u32, u32::truncate(blen));
                    } else {
                        ctx.code.emit_mov_imm64_val(11u32, blen);
                        ctx.code.emit_cmp_reg(W::W64, 10u32, 11u32);
                    }
                    let len_ok = ctx.code.emit_b_cond_ph(A64CondX::Eq);
                    fail_patches.push(ctx.code.emit_b_ph());
                    let lok_w = ctx.code.cur_word();
                    ctx.code.patch_b_cond(len_ok, A64CondX::Eq, lok_w);
                    if blen > 0u64 {
                        // Load data pointer into `x9`
                        if peeled.is_ptr {
                            ctx.code.emit_load_off(W::W64, 9u32, 31u32, peeled.slot);
                            ctx.code.emit_load_off(W::W64, 9u32, 9u32, 0u32);
                        } else {
                            ctx.code.emit_load_off(W::W64, 9u32, 31u32, peeled.slot);
                        }
                        if blen <= 16u64 {
                            // Inline constant byte/halfword/word/qword compare (ZERO `bl _memcmp`, ZERO `rodata`!)
                            if blen == 1u64 {
                                ctx.code.emit_load_off(W::W8, 10u32, 9u32, 0u32);
                                ctx.code.emit_cmp_imm(W::W32, 10u32, bs[0usize] as u32);
                                let ok1 = ctx.code.emit_b_cond_ph(A64CondX::Eq);
                                fail_patches.push(ctx.code.emit_b_ph());
                                let w1 = ctx.code.cur_word();
                                ctx.code.patch_b_cond(ok1, A64CondX::Eq, w1);
                            } else if blen == 2u64 {
                                let v16 = (bs[0usize] as u64) | ((bs[1usize] as u64) << 8u64);
                                ctx.code.emit_load_off(W::W16, 10u32, 9u32, 0u32);
                                ctx.code.emit_mov_imm64_val(11u32, v16);
                                ctx.code.emit_cmp_reg(W::W32, 10u32, 11u32);
                                let ok1 = ctx.code.emit_b_cond_ph(A64CondX::Eq);
                                fail_patches.push(ctx.code.emit_b_ph());
                                let w1 = ctx.code.cur_word();
                                ctx.code.patch_b_cond(ok1, A64CondX::Eq, w1);
                            } else if blen == 3u64 {
                                let v16 = (bs[0usize] as u64) | ((bs[1usize] as u64) << 8u64);
                                ctx.code.emit_load_off(W::W16, 10u32, 9u32, 0u32);
                                ctx.code.emit_mov_imm64_val(11u32, v16);
                                ctx.code.emit_cmp_reg(W::W32, 10u32, 11u32);
                                let ok1 = ctx.code.emit_b_cond_ph(A64CondX::Eq);
                                fail_patches.push(ctx.code.emit_b_ph());
                                let w1 = ctx.code.cur_word();
                                ctx.code.patch_b_cond(ok1, A64CondX::Eq, w1);
                                ctx.code.emit_load_off(W::W8, 10u32, 9u32, 2u32);
                                ctx.code.emit_cmp_imm(W::W32, 10u32, bs[2usize] as u32);
                                let ok2 = ctx.code.emit_b_cond_ph(A64CondX::Eq);
                                fail_patches.push(ctx.code.emit_b_ph());
                                let w2 = ctx.code.cur_word();
                                ctx.code.patch_b_cond(ok2, A64CondX::Eq, w2);
                            } else if blen == 4u64 {
                                let v32 = (bs[0usize] as u64)
                                    | ((bs[1usize] as u64) << 8u64)
                                    | ((bs[2usize] as u64) << 16u64)
                                    | ((bs[3usize] as u64) << 24u64);
                                ctx.code.emit_load_off(W::W32, 10u32, 9u32, 0u32);
                                ctx.code.emit_mov_imm64_val(11u32, v32);
                                ctx.code.emit_cmp_reg(W::W32, 10u32, 11u32);
                                let ok1 = ctx.code.emit_b_cond_ph(A64CondX::Eq);
                                fail_patches.push(ctx.code.emit_b_ph());
                                let w1 = ctx.code.cur_word();
                                ctx.code.patch_b_cond(ok1, A64CondX::Eq, w1);
                            } else if blen < 8u64 {
                                // Overlapping 4-byte loads `[ptr+0]` and `[ptr+blen-4]`
                                let v32a = (bs[0usize] as u64)
                                    | ((bs[1usize] as u64) << 8u64)
                                    | ((bs[2usize] as u64) << 16u64)
                                    | ((bs[3usize] as u64) << 24u64);
                                let off2 = (blen - 4u64) as usize;
                                let v32b = (bs[off2] as u64)
                                    | ((bs[off2 + 1usize] as u64) << 8u64)
                                    | ((bs[off2 + 2usize] as u64) << 16u64)
                                    | ((bs[off2 + 3usize] as u64) << 24u64);
                                ctx.code.emit_load_off(W::W32, 10u32, 9u32, 0u32);
                                ctx.code.emit_mov_imm64_val(11u32, v32a);
                                ctx.code.emit_cmp_reg(W::W32, 10u32, 11u32);
                                let ok1 = ctx.code.emit_b_cond_ph(A64CondX::Eq);
                                fail_patches.push(ctx.code.emit_b_ph());
                                let w1 = ctx.code.cur_word();
                                ctx.code.patch_b_cond(ok1, A64CondX::Eq, w1);
                                ctx.code.emit_load_off(W::W32, 10u32, 9u32, u32::truncate(off2));
                                ctx.code.emit_mov_imm64_val(11u32, v32b);
                                ctx.code.emit_cmp_reg(W::W32, 10u32, 11u32);
                                let ok2 = ctx.code.emit_b_cond_ph(A64CondX::Eq);
                                fail_patches.push(ctx.code.emit_b_ph());
                                let w2 = ctx.code.cur_word();
                                ctx.code.patch_b_cond(ok2, A64CondX::Eq, w2);
                            } else if blen == 8u64 {
                                let mut v64: u64 = 0u64;
                                for bi in 0usize..8usize {
                                    v64 = v64 | ((bs[bi] as u64) << ((bi * 8usize) as u64));
                                }
                                ctx.code.emit_load_off(W::W64, 10u32, 9u32, 0u32);
                                ctx.code.emit_mov_imm64_val(11u32, v64);
                                ctx.code.emit_cmp_reg(W::W64, 10u32, 11u32);
                                let ok1 = ctx.code.emit_b_cond_ph(A64CondX::Eq);
                                fail_patches.push(ctx.code.emit_b_ph());
                                let w1 = ctx.code.cur_word();
                                ctx.code.patch_b_cond(ok1, A64CondX::Eq, w1);
                            } else {
                                // Overlapping 8-byte loads `[ptr+0]` and `[ptr+blen-8]` (`9..=16` bytes)
                                let mut v64a: u64 = 0u64;
                                for bi in 0usize..8usize {
                                    v64a = v64a | ((bs[bi] as u64) << ((bi * 8usize) as u64));
                                }
                                let off2 = (blen - 8u64) as usize;
                                let mut v64b: u64 = 0u64;
                                for bi in 0usize..8usize {
                                    v64b = v64b | ((bs[off2 + bi] as u64) << ((bi * 8usize) as u64));
                                }
                                ctx.code.emit_load_off(W::W64, 10u32, 9u32, 0u32);
                                ctx.code.emit_mov_imm64_val(11u32, v64a);
                                ctx.code.emit_cmp_reg(W::W64, 10u32, 11u32);
                                let ok1 = ctx.code.emit_b_cond_ph(A64CondX::Eq);
                                fail_patches.push(ctx.code.emit_b_ph());
                                let w1 = ctx.code.cur_word();
                                ctx.code.patch_b_cond(ok1, A64CondX::Eq, w1);
                                ctx.code.emit_load_off(W::W64, 10u32, 9u32, u32::truncate(off2));
                                ctx.code.emit_mov_imm64_val(11u32, v64b);
                                ctx.code.emit_cmp_reg(W::W64, 10u32, 11u32);
                                let ok2 = ctx.code.emit_b_cond_ph(A64CondX::Eq);
                                fail_patches.push(ctx.code.emit_b_ph());
                                let w2 = ctx.code.cur_word();
                                ctx.code.patch_b_cond(ok2, A64CondX::Eq, w2);
                            }
                        } else {
                            let ro_off = mod_st.intern_rodata(bs);
                            ctx.code.emit_mov_reg_val(W::W64, 0u32, 9u32);
                            ctx.code.emit_adrp_add(1u32, Callee::Extern(ExternId(EXT_RODATA)), ro_off.cast_signed());
                            ctx.code.emit_mov_imm64_val(2u32, blen);
                            ctx.code.emit_bl_ext(EXT_MEMCMP);
                            let cmp_ok = ctx.code.emit_cbz_ph(W::W32, false, 0u32);
                            fail_patches.push(ctx.code.emit_b_ph());
                            let cok_w = ctx.code.cur_word();
                            ctx.code.patch_cbz(cmp_ok, W::W32, false, 0u32, cok_w);
                        }
                    }
                }
                LitAst::FStr(_) => {}
            }
        }
        PatKind::Range { lo, hi, inclusive } => {
            let (peeled, _) = peel_ref_for_pat(ctx, mod_st, val, bind_mode);
            let signed = mod_st.wl.tys.is_signed(peeled.ty);
            if let Option::Some(lo_re) = lo {
                if let Option::Some(lv) = eval_range_end_val(prog, fidx, lo_re, ctx.self_ty, &ctx.const_subst) {
                    ctx.emit_load_scalar(mod_st, prog, peeled, 9u32);
                    emit_norm_scalar(&mut ctx.code, &mod_st.wl.tys, peeled.ty, 9u32);
                    ctx.code.emit_mov_imm64_val(10u32, lv);
                    emit_norm_scalar(&mut ctx.code, &mod_st.wl.tys, peeled.ty, 10u32);
                    ctx.code.emit_cmp_reg(W::W64, 9u32, 10u32);
                    let cond = if signed { A64CondX::Ge } else { A64CondX::Cs };
                    let ok_ph = ctx.code.emit_b_cond_ph(cond);
                    fail_patches.push(ctx.code.emit_b_ph());
                    let ok_w = ctx.code.cur_word();
                    ctx.code.patch_b_cond(ok_ph, cond, ok_w);
                }
            }
            if let Option::Some(hi_re) = hi {
                if let Option::Some(hv) = eval_range_end_val(prog, fidx, hi_re, ctx.self_ty, &ctx.const_subst) {
                    ctx.emit_load_scalar(mod_st, prog, peeled, 9u32);
                    emit_norm_scalar(&mut ctx.code, &mod_st.wl.tys, peeled.ty, 9u32);
                    ctx.code.emit_mov_imm64_val(10u32, hv);
                    emit_norm_scalar(&mut ctx.code, &mod_st.wl.tys, peeled.ty, 10u32);
                    ctx.code.emit_cmp_reg(W::W64, 9u32, 10u32);
                    let cond = if *inclusive {
                        if signed { A64CondX::Le } else { A64CondX::Ls }
                    } else {
                        if signed { A64CondX::Lt } else { A64CondX::Cc }
                    };
                    let ok_ph = ctx.code.emit_b_cond_ph(cond);
                    fail_patches.push(ctx.code.emit_b_ph());
                    let ok_w = ctx.code.cur_word();
                    ctx.code.patch_b_cond(ok_ph, cond, ok_w);
                }
            }
        }
        PatKind::Tuple(elems) => {
            let (peeled, bm) = peel_ref_for_pat(ctx, mod_st, val, bind_mode);
            mod_st.wl.tys.ensure_layout(prog, peeled.ty);
            let mut non_g_pats: Vec<PatId> = Vec::with_capacity(elems.len());
            for ei in 0usize..elems.len() {
                if let PatElem::Pat { is_ghost, pat: sub } = &elems[ei] {
                    if !*is_ghost {
                        non_g_pats.push(*sub);
                    }
                }
            }
            // Ghost-erased tuple pattern: e.g. `let (ptr, ghost tok) = alloc_bytes(...)` where
            // the runtime return type collapsed to the single non-ghost type `*mut u8`.
            let is_tuple_ty = match mod_st.wl.tys.get(peeled.ty) {
                MonoTy::Tuple(_) => true,
                _ => false,
            };
            if non_g_pats.len() == 1usize && !is_tuple_ty {
                emit_pat_match(ctx, mod_st, prog, non_g_pats[0usize], peeled, bm, fail_patches);
                return;
            }
            for fi in 0usize..non_g_pats.len() {
                if fi < mod_st.wl.tys.layouts[peeled.ty as usize].fields.len() {
                    let foff = mod_st.wl.tys.layouts[peeled.ty as usize].fields[fi].offset;
                    let fty = mod_st.wl.tys.layouts[peeled.ty as usize].fields[fi].ty;
                    let fv = project_val_field(ctx, peeled, foff, fty);
                    emit_pat_match(ctx, mod_st, prog, non_g_pats[fi], fv, bm, fail_patches);
                }
            }
        }
        PatKind::Path(epq) => {
            let (peeled, _) = peel_ref_for_pat(ctx, mod_st, val, bind_mode);
            if let ExprPathOrQual::Path(tp) = epq {
                // 1. Enum unit variant?
                let last_name = if tp.segs.len() > 0usize {
                    mono_path_seg_str(src, tp.segs[tp.segs.len() - 1usize].kind)
                } else {
                    String::new()
                };
                mod_st.wl.tys.ensure_layout(prog, peeled.ty);
                if mod_st.wl.tys.layouts[peeled.ty as usize].tag_size > 0u32 {
                    let mut discr_opt: Option<u64> = Option::None;
                    for vi in 0usize..mod_st.wl.tys.layouts[peeled.ty as usize].variants.len() {
                        if mod_st.wl.tys.layouts[peeled.ty as usize].variants[vi].name.as_str()
                            == last_name.as_str()
                        {
                            discr_opt = Option::Some(mod_st.wl.tys.layouts[peeled.ty as usize].variants[vi].discr);
                            break;
                        }
                    }
                    if let Option::Some(discr) = discr_opt {
                        if !skip_top_tag {
                            match cached_top_tag {
                                Option::Some(ts) => ctx.code.emit_load_off(W::W32, 10u32, 31u32, ts),
                                Option::None => {
                                    ctx.emit_addr_of_val(peeled, 9u32);
                                    ctx.code.emit_load_off(W::W32, 10u32, 9u32, 0u32);
                                }
                            }
                            ctx.code.emit_mov_imm64_val(11u32, discr);
                            ctx.code.emit_cmp_reg(W::W32, 10u32, 11u32);
                            let ok_ph = ctx.code.emit_b_cond_ph(A64CondX::Eq);
                            fail_patches.push(ctx.code.emit_b_ph());
                            let ok_w = ctx.code.cur_word();
                            ctx.code.patch_b_cond(ok_ph, A64CondX::Eq, ok_w);
                        }
                        return;
                    }
                }
                // 2. Constant scalar pattern?
                let mut segs: Vec<String> = Vec::with_capacity(tp.segs.len());
                for i in 0usize..tp.segs.len() {
                    segs.push(mono_path_seg_str(src, tp.segs[i].kind));
                }
                if let Option::Some((cm, cn)) = prog.resolve_path_item(fidx, &segs) {
                    let fk = join_two(cm.as_str(), cn.as_str());
                    if let Option::Some((cf, ci)) = prog.consts.get(&fk) {
                        if let Option::Some(it) = prog.file_arena(*cf).items.get(*ci) {
                            if let ItemKind::Const(c) = &it.kind {
                                let empty_c: Vec<(String, u64)> = Vec::new();
                                if let Option::Some(cv) = eval_const_item_value(prog, *cf, c) {
                                    ctx.emit_load_scalar(mod_st, prog, peeled, 9u32);
                                    emit_norm_scalar(&mut ctx.code, &mod_st.wl.tys, peeled.ty, 9u32);
                                    ctx.code.emit_mov_imm64_val(10u32, cv);
                                    emit_norm_scalar(&mut ctx.code, &mod_st.wl.tys, peeled.ty, 10u32);
                                    ctx.code.emit_cmp_reg(W::W64, 9u32, 10u32);
                                    let ok_ph = ctx.code.emit_b_cond_ph(A64CondX::Eq);
                                    fail_patches.push(ctx.code.emit_b_ph());
                                    let ok_w = ctx.code.cur_word();
                                    ctx.code.patch_b_cond(ok_ph, A64CondX::Eq, ok_w);
                                }
                            }
                        }
                    }
                }
            }
        }
        PatKind::TupleStruct { path, elems } => {
            let (peeled, bm) = peel_ref_for_pat(ctx, mod_st, val, bind_mode);
            mod_st.wl.tys.ensure_layout(prog, peeled.ty);
            let last_name = match path {
                ExprPathOrQual::Path(tp) => {
                    if tp.segs.len() > 0usize {
                        mono_path_seg_str(src, tp.segs[tp.segs.len() - 1usize].kind)
                    } else {
                        String::new()
                    }
                }
                ExprPathOrQual::Qual(qp) => {
                    if qp.segs.len() > 0usize {
                        mono_path_seg_str(src, qp.segs[qp.segs.len() - 1usize].kind)
                    } else {
                        String::new()
                    }
                }
            };
            if mod_st.wl.tys.layouts[peeled.ty as usize].tag_size > 0u32 {
                // Enum tuple variant
                let mut vidx_opt: Option<usize> = Option::None;
                for vi in 0usize..mod_st.wl.tys.layouts[peeled.ty as usize].variants.len() {
                    if mod_st.wl.tys.layouts[peeled.ty as usize].variants[vi].name.as_str() == last_name.as_str() {
                        vidx_opt = Option::Some(vi);
                        break;
                    }
                }
                if let Option::Some(vi) = vidx_opt {
                    let discr = mod_st.wl.tys.layouts[peeled.ty as usize].variants[vi].discr;
                    if !skip_top_tag {
                        match cached_top_tag {
                            Option::Some(ts) => ctx.code.emit_load_off(W::W32, 10u32, 31u32, ts),
                            Option::None => {
                                ctx.emit_addr_of_val(peeled, 9u32);
                                ctx.code.emit_load_off(W::W32, 10u32, 9u32, 0u32);
                            }
                        }
                        ctx.code.emit_mov_imm64_val(11u32, discr);
                        ctx.code.emit_cmp_reg(W::W32, 10u32, 11u32);
                        let ok_ph = ctx.code.emit_b_cond_ph(A64CondX::Eq);
                        fail_patches.push(ctx.code.emit_b_ph());
                        let ok_w = ctx.code.cur_word();
                        ctx.code.patch_b_cond(ok_ph, A64CondX::Eq, ok_w);
                    }

                    let mut fi: usize = 0usize;
                    let n_vfields = mod_st.wl.tys.layouts[peeled.ty as usize].variants[vi].fields.len();
                    for ei in 0usize..elems.len() {
                        match &elems[ei] {
                            PatElem::Pat { is_ghost, pat: sub } => {
                                if *is_ghost {
                                    continue;
                                }
                                while fi < n_vfields
                                    && mod_st.wl.tys.layouts[peeled.ty as usize].variants[vi].fields[fi].is_ghost
                                    decreases n_vfields - fi
                                {
                                    fi += 1usize;
                                }
                                if fi < n_vfields {
                                    let foff = mod_st.wl.tys.layouts[peeled.ty as usize].variants[vi].fields[fi].offset;
                                    let fty = mod_st.wl.tys.layouts[peeled.ty as usize].variants[vi].fields[fi].ty;
                                    let fv = project_val_field(ctx, peeled, foff, fty);
                                    emit_pat_match(ctx, mod_st, prog, *sub, fv, bm, fail_patches);
                                }
                                fi += 1usize;
                            }
                            PatElem::Rest { .. } => break,
                        }
                    }
                }
            } else {
                // Tuple struct
                let mut fi: usize = 0usize;
                let n_fields = mod_st.wl.tys.layouts[peeled.ty as usize].fields.len();
                for ei in 0usize..elems.len() {
                    match &elems[ei] {
                        PatElem::Pat { is_ghost, pat: sub } => {
                            if *is_ghost {
                                continue;
                            }
                            while fi < n_fields
                                && mod_st.wl.tys.layouts[peeled.ty as usize].fields[fi].is_ghost
                                decreases n_fields - fi
                            {
                                fi += 1usize;
                            }
                            if fi < n_fields {
                                let foff = mod_st.wl.tys.layouts[peeled.ty as usize].fields[fi].offset;
                                let fty = mod_st.wl.tys.layouts[peeled.ty as usize].fields[fi].ty;
                                let fv = project_val_field(ctx, peeled, foff, fty);
                                emit_pat_match(ctx, mod_st, prog, *sub, fv, bm, fail_patches);
                            }
                            fi += 1usize;
                        }
                        PatElem::Rest { .. } => break,
                    }
                }
            }
        }
        PatKind::Struct { path, fields, .. } => {
            let (peeled, bm) = peel_ref_for_pat(ctx, mod_st, val, bind_mode);
            mod_st.wl.tys.ensure_layout(prog, peeled.ty);
            let last_name = match path {
                ExprPathOrQual::Path(tp) => {
                    if tp.segs.len() > 0usize {
                        mono_path_seg_str(src, tp.segs[tp.segs.len() - 1usize].kind)
                    } else {
                        String::new()
                    }
                }
                ExprPathOrQual::Qual(qp) => {
                    if qp.segs.len() > 0usize {
                        mono_path_seg_str(src, qp.segs[qp.segs.len() - 1usize].kind)
                    } else {
                        String::new()
                    }
                }
            };
            if mod_st.wl.tys.layouts[peeled.ty as usize].tag_size > 0u32 {
                // Enum struct variant
                let mut vidx_opt: Option<usize> = Option::None;
                for vi in 0usize..mod_st.wl.tys.layouts[peeled.ty as usize].variants.len() {
                    if mod_st.wl.tys.layouts[peeled.ty as usize].variants[vi].name.as_str() == last_name.as_str() {
                        vidx_opt = Option::Some(vi);
                        break;
                    }
                }
                if let Option::Some(vi) = vidx_opt {
                    let discr = mod_st.wl.tys.layouts[peeled.ty as usize].variants[vi].discr;
                    if !skip_top_tag {
                        match cached_top_tag {
                            Option::Some(ts) => ctx.code.emit_load_off(W::W32, 10u32, 31u32, ts),
                            Option::None => {
                                ctx.emit_addr_of_val(peeled, 9u32);
                                ctx.code.emit_load_off(W::W32, 10u32, 9u32, 0u32);
                            }
                        }
                        ctx.code.emit_mov_imm64_val(11u32, discr);
                        ctx.code.emit_cmp_reg(W::W32, 10u32, 11u32);
                        let ok_ph = ctx.code.emit_b_cond_ph(A64CondX::Eq);
                        fail_patches.push(ctx.code.emit_b_ph());
                        let ok_w = ctx.code.cur_word();
                        ctx.code.patch_b_cond(ok_ph, A64CondX::Eq, ok_w);
                    }

                    for pfi in 0usize..fields.len() {
                        if let FieldPatAst::Field { is_ghost, field_name, pat: sub_opt, .. } = &fields[pfi] {
                            if *is_ghost {
                                continue;
                            }
                            let fnm = mono_span_ident(src, *field_name);
                            let n_vf = mod_st.wl.tys.layouts[peeled.ty as usize].variants[vi].fields.len();
                            for fi in 0usize..n_vf {
                                if mod_st.wl.tys.layouts[peeled.ty as usize].variants[vi].fields[fi].name.as_str()
                                    == fnm.as_str()
                                {
                                    let foff = mod_st.wl.tys.layouts[peeled.ty as usize].variants[vi].fields[fi].offset;
                                    let fty = mod_st.wl.tys.layouts[peeled.ty as usize].variants[vi].fields[fi].ty;
                                    let fv = project_val_field(ctx, peeled, foff, fty);
                                    match *sub_opt {
                                        Option::Some(sub) => emit_pat_match(ctx, mod_st, prog, sub, fv, bm, fail_patches),
                                        Option::None => bind_pat_ident(ctx, mod_st, prog, fnm, fv, bm),
                                    }
                                    break;
                                }
                            }
                        }
                    }
                }
            } else {
                // Record struct
                for pfi in 0usize..fields.len() {
                    if let FieldPatAst::Field { is_ghost, field_name, pat: sub_opt, .. } = &fields[pfi] {
                        if *is_ghost {
                            continue;
                        }
                        let fnm = mono_span_ident(src, *field_name);
                        let n_f = mod_st.wl.tys.layouts[peeled.ty as usize].fields.len();
                        for fi in 0usize..n_f {
                            if mod_st.wl.tys.layouts[peeled.ty as usize].fields[fi].name.as_str() == fnm.as_str() {
                                let foff = mod_st.wl.tys.layouts[peeled.ty as usize].fields[fi].offset;
                                let fty = mod_st.wl.tys.layouts[peeled.ty as usize].fields[fi].ty;
                                let fv = project_val_field(ctx, peeled, foff, fty);
                                match *sub_opt {
                                    Option::Some(sub) => emit_pat_match(ctx, mod_st, prog, sub, fv, bm, fail_patches),
                                    Option::None => bind_pat_ident(ctx, mod_st, prog, fnm, fv, bm),
                                }
                                break;
                            }
                        }
                    }
                }
            }
        }
        PatKind::Slice(elems) => {
            let (peeled, bm) = peel_ref_for_pat(ctx, mod_st, val, bind_mode);
            let mut elem_ty: u32 = TY_U8;
            let mut is_arr = false;
            let mut arr_n: u64 = 0u64;
            match mod_st.wl.tys.get(peeled.ty) {
                MonoTy::Slice(e) | MonoTy::MutSlice(e) => {
                    elem_ty = *e;
                }
                MonoTy::Array(e, n) => {
                    elem_ty = *e;
                    is_arr = true;
                    arr_n = *n;
                }
                _ => {}
            }
            let esz = mod_st.wl.tys.size_of(prog, elem_ty);
            let mut has_rest = false;
            let mut prefix_n: usize = 0usize;
            for ei in 0usize..elems.len() {
                match &elems[ei] {
                    PatElem::Rest { .. } => {
                        has_rest = true;
                        break;
                    }
                    PatElem::Pat { .. } => prefix_n += 1usize,
                }
            }
            if !is_arr {
                ctx.emit_addr_of_val(peeled, 9u32);
                ctx.code.emit_load_off(W::W64, 10u32, 9u32, 8u32); // len
                ctx.code.emit_mov_imm64_val(11u32, prefix_n as u64);
                ctx.code.emit_cmp_reg(W::W64, 10u32, 11u32);
                let cond = if has_rest { A64CondX::Cs } else { A64CondX::Eq };
                let ok_ph = ctx.code.emit_b_cond_ph(cond);
                fail_patches.push(ctx.code.emit_b_ph());
                let ok_w = ctx.code.cur_word();
                ctx.code.patch_b_cond(ok_ph, cond, ok_w);
            } else {
                let len_ok = if has_rest { arr_n >= (prefix_n as u64) } else { arr_n == (prefix_n as u64) };
                if !len_ok {
                    fail_patches.push(ctx.code.emit_b_ph());
                    return;
                }
            }
            for ei in 0usize..prefix_n {
                if let PatElem::Pat { is_ghost, pat: sub } = &elems[ei] {
                    if *is_ghost {
                        continue;
                    }
                    let ps = ctx.alloc_slot(8u32, 8u32);
                    if is_arr {
                        ctx.emit_addr_of_val(peeled, 9u32);
                        ctx.code.emit_addr_off(9u32, 9u32, u32::truncate(ei).wrapping_mul(esz));
                    } else {
                        ctx.emit_addr_of_val(peeled, 9u32);
                        ctx.code.emit_load_off(W::W64, 9u32, 9u32, 0u32);
                        ctx.code.emit_addr_off(9u32, 9u32, u32::truncate(ei).wrapping_mul(esz));
                    }
                    ctx.code.emit_store_off(W::W64, 9u32, 31u32, ps);
                    let ev = LoweredVal { ty: elem_ty, slot: ps, is_lval: true, is_ptr: true, is_never: false };
                    emit_pat_match(ctx, mod_st, prog, *sub, ev, bm, fail_patches);
                }
            }
        }
        PatKind::Or(alts) => {
            if alts.len() == 0usize {
                return;
            }
            // Note: Or-pattern alternatives bind identical names (if any). Allocate shared slots via first alt
            // or run each alt in order and jump to `or_ok` on first match.
            let mut ok_patches: Vec<usize> = Vec::with_capacity(alts.len());
            let base_locals_len = ctx.locals.len();
            // For or-patterns with bindings, store bindings into first alt's slots when later alts match.
            // (For the common binding-free case `A | B | C`, zero overhead!)
            let mut first_alt_bindings: Vec<(String, u32, u32, bool)> = Vec::new();
            for ai in 0usize..alts.len() {
                let mut alt_fails: Vec<usize> = Vec::new();
                while ctx.locals.len() > base_locals_len
                    decreases ctx.locals.len() - base_locals_len
                {
                    let _ = ctx.locals.pop();
                }
                emit_pat_match(ctx, mod_st, prog, alts[ai], val, bind_mode, &mut alt_fails);
                if ai == 0usize {
                    for li in base_locals_len..ctx.locals.len() {
                        first_alt_bindings.push((
                            ctx.locals[li].name.clone(),
                            ctx.locals[li].ty,
                            ctx.locals[li].slot,
                            ctx.locals[li].is_ptr,
                        ));
                    }
                } else {
                    // Copy bound locals from this alt into first_alt's canonical slots
                    for bi in 0usize..first_alt_bindings.len() {
                        let bname = first_alt_bindings[bi].0.as_str();
                        let bslot = first_alt_bindings[bi].2;
                        let mut li = ctx.locals.len();
                        while li > base_locals_len
                            decreases li - base_locals_len
                        {
                            li -= 1usize;
                            if ctx.locals[li].name.as_str() == bname {
                                let av = LoweredVal {
                                    ty: ctx.locals[li].ty,
                                    slot: ctx.locals[li].slot,
                                    is_lval: false,
                                    is_ptr: ctx.locals[li].is_ptr,
                                    is_never: false,
                                };
                                ctx.emit_copy_val_to_slot(mod_st, prog, av, bslot);
                                break;
                            }
                        }
                    }
                }
                ok_patches.push(ctx.code.emit_b_ph());
                let next_w = ctx.code.cur_word();
                for fi in 0usize..alt_fails.len() {
                    ctx.code.patch_b(alt_fails[fi], next_w);
                }
            }
            // All alternatives failed
            fail_patches.push(ctx.code.emit_b_ph());
            let ok_w = ctx.code.cur_word();
            for oi in 0usize..ok_patches.len() {
                ctx.code.patch_b(ok_patches[oi], ok_w);
            }
            // Restore canonical first-alt local bindings
            while ctx.locals.len() > base_locals_len
                decreases ctx.locals.len() - base_locals_len
            {
                let _ = ctx.locals.pop();
            }
            for bi in 0usize..first_alt_bindings.len() {
                ctx.locals.push(LocalEntry {
                    name: first_alt_bindings[bi].0.clone(),
                    ty: first_alt_bindings[bi].1,
                    slot: first_alt_bindings[bi].2,
                    is_ptr: first_alt_bindings[bi].3,
                    closure_ret: Option::None,
                });
            }
        }
    }
}

// ---- Capture Scanner for Closures & Tail-Resumptive Effect Handlers ---------------------------------

fn push_unique_name(out: &mut Vec<String>, name: &str) with Alloc {
    if name.len() == 0usize || name == "_" {
        return;
    }
    for i in 0usize..out.len() {
        if out[i].as_str() == name {
            return;
        }
    }
    out.push(String::from_str(name));
}

fn collect_pat_bound_names(src: &str, arena: &AstArena, pat_id: PatId, out: &mut Vec<String>) with Alloc + div {
    let Option::Some(p) = arena.pats.get(pat_id) else {
        return;
    };
    match &p.kind {
        PatKind::Ident { name, subpat, .. } => {
            let nm = mono_span_ident(src, *name);
            push_unique_name(out, nm.as_str());
            if let Option::Some(sp) = *subpat {
                collect_pat_bound_names(src, arena, sp, out);
            }
        }
        PatKind::Ref { inner, .. } => collect_pat_bound_names(src, arena, *inner, out),
        PatKind::Tuple(es) | PatKind::Slice(es) | PatKind::TupleStruct { elems: es, .. } => {
            for i in 0usize..es.len() {
                if let PatElem::Pat { pat: sp, .. } = &es[i] {
                    collect_pat_bound_names(src, arena, *sp, out);
                }
            }
        }
        PatKind::Struct { fields, .. } => {
            for i in 0usize..fields.len() {
                if let FieldPatAst::Field { field_name, pat: sp_opt, .. } = &fields[i] {
                    match *sp_opt {
                        Option::Some(sp) => collect_pat_bound_names(src, arena, sp, out),
                        Option::None => {
                            let nm = mono_span_ident(src, *field_name);
                            push_unique_name(out, nm.as_str());
                        }
                    }
                }
            }
        }
        PatKind::Or(alts) => {
            if alts.len() > 0usize {
                collect_pat_bound_names(src, arena, alts[0usize], out);
            }
        }
        _ => {}
    }
}

fn name_in_list(list: &Vec<String>, name: &str) -> bool {
    for i in 0usize..list.len() {
        if list[i].as_str() == name {
            return true;
        }
    }
    false
}

fn collect_refs_block(
    src: &str,
    arena: &AstArena,
    blk_id: BlockId,
    bound: &mut Vec<String>,
    refs: &mut Vec<String>,
) with Alloc + div {
    let Option::Some(blk) = arena.blocks.get(blk_id) else {
        return;
    };
    let saved_bound = bound.len();
    for i in 0u32..blk.stmts.len() {
        let sid = blk.stmts.at(i);
        let Option::Some(st) = arena.stmts.get(sid) else {
            continue;
        };
        match &st.kind {
            StmtKind::Let { is_ghost, pat, init, else_block, .. } => {
                if !*is_ghost {
                    collect_refs_expr(src, arena, *init, bound, refs);
                    if let Option::Some(eb) = *else_block {
                        collect_refs_block(src, arena, eb, bound, refs);
                    }
                    collect_pat_bound_names(src, arena, *pat, bound);
                }
            }
            StmtKind::Assign { lhs, rhs, .. } => {
                collect_refs_expr(src, arena, *lhs, bound, refs);
                collect_refs_expr(src, arena, *rhs, bound, refs);
            }
            StmtKind::Expr { expr, .. } => {
                collect_refs_expr(src, arena, *expr, bound, refs);
            }
            StmtKind::Defer(db) => {
                collect_refs_block(src, arena, *db, bound, refs);
            }
            _ => {}
        }
    }
    if let Option::Some(tail) = blk.tail {
        collect_refs_expr(src, arena, tail, bound, refs);
    }
    while bound.len() > saved_bound
        decreases bound.len() - saved_bound
    {
        let _ = bound.pop();
    }
}

fn collect_refs_expr(
    src: &str,
    arena: &AstArena,
    eid: ExprId,
    bound: &mut Vec<String>,
    refs: &mut Vec<String>,
) with Alloc + div {
    let Option::Some(ex) = arena.exprs.get(eid) else {
        return;
    };
    match &ex.kind {
        ExprKind::Path(tp) => {
            if tp.segs.len() == 1usize {
                let nm = mono_path_seg_str(src, tp.segs[0usize].kind);
                if !name_in_list(bound, nm.as_str()) {
                    push_unique_name(refs, nm.as_str());
                }
            }
        }
        ExprKind::Tuple(args) => {
            for i in 0usize..args.len() {
                if !args[i].is_ghost {
                    collect_refs_expr(src, arena, args[i].expr, bound, refs);
                }
            }
        }
        ExprKind::Array(es) => {
            for i in 0usize..es.len() {
                collect_refs_expr(src, arena, es[i], bound, refs);
            }
        }
        ExprKind::Repeat { elem, count } => {
            collect_refs_expr(src, arena, *elem, bound, refs);
            collect_refs_expr(src, arena, *count, bound, refs);
        }
        ExprKind::StructLit { fields, base, .. } => {
            for i in 0usize..fields.len() {
                if let FieldInitAst::Field { is_ghost, name, value, .. } = &fields[i] {
                    if !*is_ghost {
                        match *value {
                            Option::Some(v) => collect_refs_expr(src, arena, v, bound, refs),
                            Option::None => {
                                let nm = mono_span_ident(src, *name);
                                if !name_in_list(bound, nm.as_str()) {
                                    push_unique_name(refs, nm.as_str());
                                }
                            }
                        }
                    }
                }
            }
            if let Option::Some(b) = *base {
                collect_refs_expr(src, arena, b, bound, refs);
            }
        }
        ExprKind::Field { base, .. } | ExprKind::TupleIndex { base, .. } => {
            collect_refs_expr(src, arena, *base, bound, refs);
        }
        ExprKind::Call { callee, args } => {
            collect_refs_expr(src, arena, *callee, bound, refs);
            for i in 0usize..args.len() {
                if !args[i].is_ghost {
                    collect_refs_expr(src, arena, args[i].expr, bound, refs);
                }
            }
        }
        ExprKind::MethodCall { receiver, args, .. } => {
            collect_refs_expr(src, arena, *receiver, bound, refs);
            for i in 0usize..args.len() {
                if !args[i].is_ghost {
                    collect_refs_expr(src, arena, args[i].expr, bound, refs);
                }
            }
        }
        ExprKind::Index { base, index } => {
            collect_refs_expr(src, arena, *base, bound, refs);
            collect_refs_expr(src, arena, *index, bound, refs);
        }
        ExprKind::Try(e) | ExprKind::Unary { operand: e, .. } | ExprKind::Cast { expr: e, .. } => {
            collect_refs_expr(src, arena, *e, bound, refs);
        }
        ExprKind::Binary { lhs, rhs, .. } => {
            collect_refs_expr(src, arena, *lhs, bound, refs);
            collect_refs_expr(src, arena, *rhs, bound, refs);
        }
        ExprKind::Range { lo, hi, .. } => {
            if let Option::Some(l) = *lo {
                collect_refs_expr(src, arena, l, bound, refs);
            }
            if let Option::Some(h) = *hi {
                collect_refs_expr(src, arena, h, bound, refs);
            }
        }
        ExprKind::Return(opt) | ExprKind::Break { value: opt, .. } | ExprKind::Resume(opt) => {
            if let Option::Some(v) = *opt {
                collect_refs_expr(src, arena, v, bound, refs);
            }
        }
        ExprKind::Block(bid) => collect_refs_block(src, arena, *bid, bound, refs),
        ExprKind::Labeled { body, .. } => collect_refs_expr(src, arena, *body, bound, refs),
        ExprKind::If { cond, then_block, else_expr } => {
            let saved = bound.len();
            collect_refs_expr(src, arena, *cond, bound, refs);
            collect_refs_block(src, arena, *then_block, bound, refs);
            while bound.len() > saved
                decreases bound.len() - saved
            {
                let _ = bound.pop();
            }
            if let Option::Some(ee) = *else_expr {
                collect_refs_expr(src, arena, ee, bound, refs);
            }
        }
        ExprKind::CondLet { pat, scrutinee } => {
            collect_refs_expr(src, arena, *scrutinee, bound, refs);
            collect_pat_bound_names(src, arena, *pat, bound);
        }
        ExprKind::Match { scrutinee, arms } => {
            collect_refs_expr(src, arena, *scrutinee, bound, refs);
            for i in 0u32..arms.len() {
                if let Option::Some(MatchArm::Arm { pat, guard, body, .. }) = arena.arms.get(arms.at(i)) {
                    let saved = bound.len();
                    collect_pat_bound_names(src, arena, *pat, bound);
                    if let Option::Some(g) = *guard {
                        collect_refs_expr(src, arena, g, bound, refs);
                    }
                    match body {
                        ArmBody::Expr(e) => collect_refs_expr(src, arena, *e, bound, refs),
                        ArmBody::Assign { lhs, rhs, .. } => {
                            collect_refs_expr(src, arena, *lhs, bound, refs);
                            collect_refs_expr(src, arena, *rhs, bound, refs);
                        }
                    }
                    while bound.len() > saved
                        decreases bound.len() - saved
                    {
                        let _ = bound.pop();
                    }
                }
            }
        }
        ExprKind::Loop { body, .. } => collect_refs_block(src, arena, *body, bound, refs),
        ExprKind::While { cond, body, .. } => {
            let saved = bound.len();
            collect_refs_expr(src, arena, *cond, bound, refs);
            collect_refs_block(src, arena, *body, bound, refs);
            while bound.len() > saved
                decreases bound.len() - saved
            {
                let _ = bound.pop();
            }
        }
        ExprKind::For { pat, iter_expr, body, .. } => {
            collect_refs_expr(src, arena, *iter_expr, bound, refs);
            let saved = bound.len();
            collect_pat_bound_names(src, arena, *pat, bound);
            collect_refs_block(src, arena, *body, bound, refs);
            while bound.len() > saved
                decreases bound.len() - saved
            {
                let _ = bound.pop();
            }
        }
        ExprKind::Handle { scrutinee, arms, .. } => {
            collect_refs_expr(src, arena, *scrutinee, bound, refs);
            for i in 0u32..arms.len() {
                if let Option::Some(ha) = arena.handler_arms.get(arms.at(i)) {
                    let saved = bound.len();
                    for pi in 0usize..ha.params.len() {
                        collect_pat_bound_names(src, arena, ha.params[pi], bound);
                    }
                    match &ha.body {
                        ArmBody::Expr(e) => collect_refs_expr(src, arena, *e, bound, refs),
                        ArmBody::Assign { lhs, rhs, .. } => {
                            collect_refs_expr(src, arena, *lhs, bound, refs);
                            collect_refs_expr(src, arena, *rhs, bound, refs);
                        }
                    }
                    while bound.len() > saved
                        decreases bound.len() - saved
                    {
                        let _ = bound.pop();
                    }
                }
            }
        }
        ExprKind::Closure { params, body, .. } => {
            let saved = bound.len();
            for pi in 0usize..params.len() {
                if !params[pi].is_ghost {
                    collect_pat_bound_names(src, arena, params[pi].pat, bound);
                }
            }
            match body {
                ClosureBody::Expr(e) => collect_refs_expr(src, arena, *e, bound, refs),
                ClosureBody::TypedBlock { body: bid, .. } => collect_refs_block(src, arena, *bid, bound, refs),
                ClosureBody::Assign { lhs, rhs, .. } => {
                    collect_refs_expr(src, arena, *lhs, bound, refs);
                    collect_refs_expr(src, arena, *rhs, bound, refs);
                }
            }
            while bound.len() > saved
                decreases bound.len() - saved
            {
                let _ = bound.pop();
            }
        }
        _ => {}
    }
}

fn clone_ty_sub(src: &Vec<(String, u32)>) -> Vec<(String, u32)> with Alloc {
    let mut out: Vec<(String, u32)> = Vec::with_capacity(src.len());
    for i in 0usize..src.len() {
        out.push((src[i].0.clone(), src[i].1));
    }
    out
}

fn clone_const_sub(src: &Vec<(String, u64)>) -> Vec<(String, u64)> with Alloc {
    let mut out: Vec<(String, u64)> = Vec::with_capacity(src.len());
    for i in 0usize..src.len() {
        out.push((src[i].0.clone(), src[i].1));
    }
    out
}

/// Emits a fat closure `(fn_ptr, env_ptr)` for `closure_expr_id`, returning `(LoweredVal, cl_ret_ty)`.
fn lower_closure_to_fat(
    ctx: &mut FnCtx,
    mod_st: &mut LowerModule,
    prog: &MonoProgram,
    closure_expr_id: ExprId,
    param_hints: &Vec<u32>,
    ret_hint: Option<u32>,
) -> (LoweredVal, u32) with Alloc + div {
    let fidx = ctx.file_idx;
    let src = prog.file_src(fidx);
    let arena = prog.file_arena(fidx);
    let Option::Some(ex) = arena.exprs.get(closure_expr_id) else {
        return (LoweredVal::unit(), TY_UNIT);
    };
    let ExprKind::Closure { params, body, .. } = &ex.kind else {
        return (LoweredVal::unit(), TY_UNIT);
    };

    // 1. Collect captured outer locals
    let mut bound: Vec<String> = Vec::new();
    let mut refs: Vec<String> = Vec::new();
    for pi in 0usize..params.len() {
        if !params[pi].is_ghost {
            collect_pat_bound_names(src, arena, params[pi].pat, &mut bound);
        }
    }
    match body {
        ClosureBody::Expr(e) => collect_refs_expr(src, arena, *e, &mut bound, &mut refs),
        ClosureBody::TypedBlock { body: bid, .. } => collect_refs_block(src, arena, *bid, &mut bound, &mut refs),
        ClosureBody::Assign { lhs, rhs, .. } => {
            collect_refs_expr(src, arena, *lhs, &mut bound, &mut refs);
            collect_refs_expr(src, arena, *rhs, &mut bound, &mut refs);
        }
    }

    // Filter to actual outer locals visible in `ctx`
    let mut cap_names: Vec<String> = Vec::new();
    let mut cap_tys: Vec<u32> = Vec::new();
    let mut cap_slots: Vec<u32> = Vec::new();
    let mut cap_is_ptrs: Vec<bool> = Vec::new();
    for ri in 0usize..refs.len() {
        if let Option::Some((lty, lslot, lptr)) = ctx.lookup_local(refs[ri].as_str()) {
            cap_names.push(refs[ri].clone());
            cap_tys.push(lty);
            cap_slots.push(lslot);
            cap_is_ptrs.push(lptr);
        }
    }

    // Allocate capture env block on caller stack (`8 * cap_names.len()` bytes)
    let env_sz = if cap_names.len() == 0usize {
        8u32
    } else {
        u32::truncate(cap_names.len()) * 8u32
    };
    let env_slot = ctx.alloc_slot(env_sz, 8u32);
    for ci in 0usize..cap_names.len() {
        if cap_is_ptrs[ci] {
            ctx.code.emit_load_off(W::W64, 9u32, 31u32, cap_slots[ci]);
        } else {
            ctx.code.emit_addr_off(9u32, 31u32, cap_slots[ci]);
        }
        ctx.code.emit_store_off(W::W64, 9u32, 31u32, env_slot + u32::truncate(ci) * 8u32);
    }

    // 2. Resolve closure parameter types (`env_ptr: u64` is param 0, followed by closure params)
    let mut cl_param_tys: Vec<u32> = Vec::with_capacity(params.len() + 1usize);
    let mut cl_param_pats: Vec<PatId> = Vec::with_capacity(params.len());
    cl_param_tys.push(TY_U64); // env_ptr
    let mut hi: usize = 0usize;
    for pi in 0usize..params.len() {
        if params[pi].is_ghost {
            continue;
        }
        let pt = match params[pi].ty {
            Option::Some(tid) => resolve_type_ast(
                prog,
                &mut mod_st.wl.tys,
                fidx,
                tid,
                ctx.self_ty,
                &ctx.ty_subst,
                &ctx.const_subst,
            ),
            Option::None => {
                if hi < param_hints.len() {
                    param_hints[hi]
                } else {
                    TY_UNIT
                }
            }
        };
        cl_param_tys.push(pt);
        cl_param_pats.push(params[pi].pat);
        hi += 1usize;
    }

    // Determine explicit return type if TypedBlock
    let mut cl_ret_ty: u32 = match ret_hint {
        Option::Some(rt) => rt,
        Option::None => TY_UNIT,
    };
    let mut has_explicit_ret = ret_hint.is_some();
    if let ClosureBody::TypedBlock { ret, .. } = body {
        has_explicit_ret = true;
        match ret {
            compiler::front::parse::RetTypeAst::Unnamed(tid) => {
                cl_ret_ty = resolve_type_ast(
                    prog,
                    &mut mod_st.wl.tys,
                    fidx,
                    *tid,
                    ctx.self_ty,
                    &ctx.ty_subst,
                    &ctx.const_subst,
                );
            }
            compiler::front::parse::RetTypeAst::Named(parts, _) => {
                let mut rtys: Vec<u32> = Vec::new();
                for k in 0usize..parts.len() {
                    if !parts[k].is_ghost {
                        rtys.push(resolve_type_ast(
                            prog,
                            &mut mod_st.wl.tys,
                            fidx,
                            parts[k].ty,
                            ctx.self_ty,
                            &ctx.ty_subst,
                            &ctx.const_subst,
                        ));
                    }
                }
                cl_ret_ty = if rtys.len() == 0usize {
                    TY_UNIT
                } else if rtys.len() == 1usize {
                    rtys[0usize]
                } else {
                    mod_st.wl.tys.intern(MonoTy::Tuple(rtys))
                };
            }
        }
    }

    // 3. Emit closure helper `EmittedFun`
    let (cl_fid, cl_sym) = mod_st.alloc_helper_fid("tl_cl_");
    let abi = compute_abi_plan(prog, &mut mod_st.wl.tys, cl_param_tys.as_slice(), cl_ret_ty);
    let mut cl_ctx = FnCtx::new(
        fidx,
        ctx.item_id,
        ctx.impl_member_idx,
        ctx.self_ty,
        clone_ty_sub(&ctx.ty_subst),
        clone_const_sub(&ctx.const_subst),
        cl_ret_ty,
        abi.ret_mode,
    );
    // Always reserve ret_ptr_slot (`x8`) in case return type is inferred >16B!
    cl_ctx.may_fail = true;
    cl_ctx.ret_ptr_slot = cl_ctx.alloc_slot(8u32, 8u32);
    cl_ctx.code.emit_store_off(W::W64, 8u32, 31u32, cl_ctx.ret_ptr_slot);

    // Receive incoming ABI params safely (zero-copy `is_ptr = true` for >16B indirect params!)
    let recv_slots = emit_receive_abi_params(&mut cl_ctx, &abi);

    // Bind captured locals via `*(env_ptr + ci*8)` (`is_ptr = true`)
    let (env_ptr_slot, _) = recv_slots[0usize];
    for ci in 0usize..cap_names.len() {
        let cs = cl_ctx.alloc_slot(8u32, 8u32);
        cl_ctx.code.emit_load_off(W::W64, 9u32, 31u32, env_ptr_slot);
        cl_ctx.code.emit_load_off(W::W64, 9u32, 9u32, u32::truncate(ci) * 8u32);
        cl_ctx.code.emit_store_off(W::W64, 9u32, 31u32, cs);
        cl_ctx.bind_local(cap_names[ci].clone(), cap_tys[ci], cs, true);
    }

    // Bind closure parameter patterns
    let mut dummy_fails: Vec<usize> = Vec::new();
    for pi in 0usize..cl_param_pats.len() {
        let (pslot, pis_ptr) = recv_slots[pi + 1usize];
        let lv = LoweredVal {
            ty: cl_param_tys[pi + 1usize],
            slot: pslot,
            is_lval: true,
            is_ptr: pis_ptr,
            is_never: false,
        };
        emit_pat_match(&mut cl_ctx, mod_st, prog, cl_param_pats[pi], lv, 0u8, &mut dummy_fails);
    }

    // Lower closure body
    let exp_opt = if has_explicit_ret { Option::Some(cl_ret_ty) } else { Option::None };
    let res_val = match body {
        ClosureBody::Expr(e) => lower_expr(&mut cl_ctx, mod_st, prog, *e, exp_opt, Option::None),
        ClosureBody::TypedBlock { body: bid, .. } => {
            cl_ctx.lower_block(mod_st, prog, *bid, exp_opt, Option::None)
        }
        ClosureBody::Assign { lhs, op, rhs } => {
            lower_assign_stmt(&mut cl_ctx, mod_st, prog, *lhs, *op, *rhs);
            LoweredVal::unit()
        }
    };
    if !has_explicit_ret && !res_val.is_never {
        cl_ret_ty = res_val.ty;
        let rsz = mod_st.wl.tys.size_of(prog, cl_ret_ty);
        cl_ctx.ret_ty = cl_ret_ty;
        cl_ctx.ret_mode = if rsz == 0u32 {
            0u8
        } else if rsz <= 8u32 {
            1u8
        } else if rsz <= 16u32 {
            2u8
        } else {
            3u8
        };
    }

    cl_ctx.emit_defers_down_to(mod_st, prog, 0usize);
    if !res_val.is_never {
        cl_ctx.emit_return_val(mod_st, prog, res_val);
    }
    cl_ctx.emit_fail_unwind_epilogue();
    let epi_w = cl_ctx.code.cur_word();
    for ri in 0usize..cl_ctx.ret_patches.len() {
        cl_ctx.code.patch_b(cl_ctx.ret_patches[ri], epi_w);
    }
    cl_ctx.code.push_res(encode_add_sub_imm(W::W64, false, false, 31u32, 29u32, 0u32, false), "cl: epi_sp");
    cl_ctx.code.push_res(encode_stp_ldp(true, 1u32, 29u32, 30u32, 31u32, 2i32), "cl: epi_ldp");
    cl_ctx.code.push(encode_ret());
    let max_f = cl_ctx.max_frame_off;
    if !cl_ctx.code.err.is_empty() {
        mod_st.record_err(cl_ctx.code.err.as_str());
    }
    let FnCtx { code: cl_code, .. } = cl_ctx;
    let ef = cl_code.finalize_with_prologue(cl_fid, max_f);
    mod_st.push_emitted(ef, cl_sym);

    // 4. Construct 16-byte fat closure `{ fn_ptr, env_ptr }` in caller
    let fat_slot = ctx.alloc_slot(16u32, 8u32);
    ctx.code.emit_adrp_add(9u32, Callee::Direct(cl_fid), 0i32);
    ctx.code.emit_store_off(W::W64, 9u32, 31u32, fat_slot);
    ctx.code.emit_addr_off(10u32, 31u32, env_slot);
    ctx.code.emit_store_off(W::W64, 10u32, 31u32, fat_slot + 8u32);
    (
        LoweredVal {
            ty: mod_st.closure_ty,
            slot: fat_slot,
            is_lval: false,
            is_ptr: false,
            is_never: false,
        },
        cl_ret_ty,
    )
}

/// Infers `Fail<E>` error type from `expected_ty` (`Result<_, E>`) or handler arm `Result::Err(e)`.
fn infer_fail_err_ty(
    mod_st: &MonoTyArena,
    expected_ty: Option<u32>,
) -> Option<u32> {
    if let Option::Some(et) = expected_ty {
        if let MonoTy::Enum { name, targs, .. } = mod_st.get(et) {
            if name.as_str() == "Result" && targs.len() >= 2usize {
                return Option::Some(targs[1usize]);
            }
        }
    }
    Option::None
}

/// Resolves an effect declaration `Eff` and operation `op_name` -> `(canon_tag_key, param_tys, ret_ty)`.
fn resolve_effect_op_info(
    mod_st: &mut LowerModule,
    prog: &MonoProgram,
    file_idx: usize,
    eff_segs: &Vec<String>,
    op_name: &str,
) -> Option<(String, Vec<u32>, u32)> with Alloc + div {
    let (emod, ename) = prog.resolve_path_item(file_idx, eff_segs)?;
    let efk = join_two(emod.as_str(), ename.as_str());
    let (efidx, eiid) = match prog.effects.get(&efk) {
        Option::Some(r) => *r,
        Option::None => return Option::None,
    };
    let esrc = prog.file_src(efidx);
    let earena = prog.file_arena(efidx);
    let Option::Some(eit) = earena.items.get(eiid) else {
        return Option::None;
    };
    let ItemKind::Effect(eff) = &eit.kind else {
        return Option::None;
    };
    let empty_t: Vec<(String, u32)> = Vec::new();
    let empty_c: Vec<(String, u64)> = Vec::new();
    for mi in 0usize..eff.members.len() {
        if let compiler::front::parse::EffectMemberKind::Op(op) = &eff.members[mi].kind {
            if mono_decl_ident(esrc, op.name).as_str() == op_name {
                let mut ptys: Vec<u32> = Vec::new();
                for pi in 0usize..op.params.params.len() {
                    if !op.params.params[pi].is_ghost {
                        ptys.push(resolve_type_ast(
                            prog,
                            &mut mod_st.wl.tys,
                            efidx,
                            op.params.params[pi].ty,
                            Option::None,
                            &empty_t,
                            &empty_c,
                        ));
                    }
                }
                let rty: u32 = match &op.ret {
                    Option::None => TY_UNIT,
                    Option::Some(compiler::front::parse::RetTypeAst::Unnamed(rt)) => {
                        resolve_type_ast(prog, &mut mod_st.wl.tys, efidx, *rt, Option::None, &empty_t, &empty_c)
                    }
                    Option::Some(compiler::front::parse::RetTypeAst::Named(parts, _)) => {
                        let mut rtys: Vec<u32> = Vec::new();
                        for k in 0usize..parts.len() {
                            if !parts[k].is_ghost {
                                rtys.push(resolve_type_ast(
                                    prog,
                                    &mut mod_st.wl.tys,
                                    efidx,
                                    parts[k].ty,
                                    Option::None,
                                    &empty_t,
                                    &empty_c,
                                ));
                            }
                        }
                        if rtys.len() == 0usize {
                            TY_UNIT
                        } else if rtys.len() == 1usize {
                            rtys[0usize]
                        } else {
                            mod_st.wl.tys.intern(MonoTy::Tuple(rtys))
                        }
                    }
                };
                let tag_key = join_two(efk.as_str(), op_name);
                return Option::Some((tag_key, ptys, rty));
            }
        }
    }
    Option::None
}

/// Lowers `handle { scrutinee } with { arms... }` for `Fail::fail` (explicit flag) and tail-resumptive effects.
fn lower_handle_expr(
    ctx: &mut FnCtx,
    mod_st: &mut LowerModule,
    prog: &MonoProgram,
    scrutinee: ExprId,
    arms: IdRange<HandlerArm>,
    expected_ty: Option<u32>,
    dst_opt: Option<u32>,
) -> LoweredVal with Alloc + div {
    let fidx = ctx.file_idx;
    let src = prog.file_src(fidx);
    let arena = prog.file_arena(fidx);

    // Partition arms into Fail arm (if any) and tail-resumptive effect arms
    let mut fail_arm_idx: Option<u32> = Option::None;
    let mut tr_arms: Vec<u32> = Vec::new();
    for i in 0u32..arms.len() {
        if let Option::Some(ha) = arena.handler_arms.get(arms.at(i)) {
            let nsegs = ha.op_path.segs.len();
            if nsegs >= 2usize {
                let eff_nm = mono_path_seg_str(src, ha.op_path.segs[nsegs - 2usize].kind);
                let op_nm = mono_path_seg_str(src, ha.op_path.segs[nsegs - 1usize].kind);
                if eff_nm.as_str() == "Fail" && op_nm.as_str() == "fail" {
                    fail_arm_idx = Option::Some(i);
                } else {
                    tr_arms.push(i);
                }
            }
        }
    }

    // 1. Push any tail-resumptive effect handler frames
    let mut eff_frame_slots: Vec<u32> = Vec::with_capacity(tr_arms.len());
    for ti in 0usize..tr_arms.len() {
        let ai = tr_arms[ti];
        let Option::Some(ha) = arena.handler_arms.get(arms.at(ai)) else {
            continue;
        };
        let nsegs = ha.op_path.segs.len();
        let mut eff_segs: Vec<String> = Vec::with_capacity(nsegs - 1usize);
        for si in 0usize..(nsegs - 1usize) {
            eff_segs.push(mono_path_seg_str(src, ha.op_path.segs[si].kind));
        }
        let op_nm = mono_path_seg_str(src, ha.op_path.segs[nsegs - 1usize].kind);
        let (tag_key, op_ptys, op_rty) = match resolve_effect_op_info(mod_st, prog, fidx, &eff_segs, op_nm.as_str()) {
            Option::Some(info) => info,
            Option::None => {
                let fallback_key = join_two(eff_segs[eff_segs.len() - 1usize].as_str(), op_nm.as_str());
                (fallback_key, Vec::new(), TY_UNIT)
            }
        };
        let op_tag = mod_st.eff_op_tag(tag_key.as_str());

        // Collect captures for this handler arm body
        let mut bound: Vec<String> = Vec::new();
        let mut refs: Vec<String> = Vec::new();
        for pi in 0usize..ha.params.len() {
            collect_pat_bound_names(src, arena, ha.params[pi], &mut bound);
        }
        match &ha.body {
            ArmBody::Expr(e) => collect_refs_expr(src, arena, *e, &mut bound, &mut refs),
            ArmBody::Assign { lhs, rhs, .. } => {
                collect_refs_expr(src, arena, *lhs, &mut bound, &mut refs);
                collect_refs_expr(src, arena, *rhs, &mut bound, &mut refs);
            }
        }
        let mut cap_names: Vec<String> = Vec::new();
        let mut cap_tys: Vec<u32> = Vec::new();
        let mut cap_slots: Vec<u32> = Vec::new();
        let mut cap_is_ptrs: Vec<bool> = Vec::new();
        for ri in 0usize..refs.len() {
            if let Option::Some((lty, lslot, lptr)) = ctx.lookup_local(refs[ri].as_str()) {
                cap_names.push(refs[ri].clone());
                cap_tys.push(lty);
                cap_slots.push(lslot);
                cap_is_ptrs.push(lptr);
            }
        }
        let env_sz = if cap_names.len() == 0usize { 8u32 } else { u32::truncate(cap_names.len()) * 8u32 };
        let env_slot = ctx.alloc_slot(env_sz, 8u32);
        for ci in 0usize..cap_names.len() {
            if cap_is_ptrs[ci] {
                ctx.code.emit_load_off(W::W64, 9u32, 31u32, cap_slots[ci]);
            } else {
                ctx.code.emit_addr_off(9u32, 31u32, cap_slots[ci]);
            }
            ctx.code.emit_store_off(W::W64, 9u32, 31u32, env_slot + u32::truncate(ci) * 8u32);
        }

        // Emit handler thunk `fn(x0=ctx_ptr, x1=arg_ptr, x2=ret_ptr)`
        let (hfid, hsym) = mod_st.alloc_helper_fid("tl_eff_");
        let mut hctx = FnCtx::new(
            fidx,
            ctx.item_id,
            ctx.impl_member_idx,
            ctx.self_ty,
            clone_ty_sub(&ctx.ty_subst),
            clone_const_sub(&ctx.const_subst),
            op_rty,
            0u8,
        );
        hctx.is_eff_handler = true;
        hctx.may_fail = ctx.may_fail || ctx.fail_frame_stack.len() > 0usize;
        let ctx_p_slot = hctx.alloc_slot(8u32, 8u32);
        let arg_p_slot = hctx.alloc_slot(8u32, 8u32);
        hctx.eff_ret_ptr_slot = hctx.alloc_slot(8u32, 8u32);
        hctx.code.emit_store_off(W::W64, 0u32, 31u32, ctx_p_slot);
        hctx.code.emit_store_off(W::W64, 1u32, 31u32, arg_p_slot);
        hctx.code.emit_store_off(W::W64, 2u32, 31u32, hctx.eff_ret_ptr_slot);

        // Bind captured outer locals
        for ci in 0usize..cap_names.len() {
            let cs = hctx.alloc_slot(8u32, 8u32);
            hctx.code.emit_load_off(W::W64, 9u32, 31u32, ctx_p_slot);
            hctx.code.emit_load_off(W::W64, 9u32, 9u32, u32::truncate(ci) * 8u32);
            hctx.code.emit_store_off(W::W64, 9u32, 31u32, cs);
            hctx.bind_local(cap_names[ci].clone(), cap_tys[ci], cs, true);
        }

        // Bind effect operation parameter patterns from `arg_ptr` (tuple layout)
        if op_ptys.len() > 0usize {
            let mut arg_tup_elems: Vec<u32> = Vec::with_capacity(op_ptys.len());
            for pi in 0usize..op_ptys.len() {
                arg_tup_elems.push(op_ptys[pi]);
            }
            let arg_tup_ty = mod_st.wl.tys.intern(MonoTy::Tuple(arg_tup_elems));
            mod_st.wl.tys.ensure_layout(prog, arg_tup_ty);
            let arg_tup_val = LoweredVal {
                ty: arg_tup_ty,
                slot: arg_p_slot,
                is_lval: false,
                is_ptr: true,
                is_never: false,
            };
            let mut dummy_fails: Vec<usize> = Vec::new();
            for pi in 0usize..ha.params.len() {
                if pi < mod_st.wl.tys.layouts[arg_tup_ty as usize].fields.len() {
                    let foff = mod_st.wl.tys.layouts[arg_tup_ty as usize].fields[pi].offset;
                    let fty = mod_st.wl.tys.layouts[arg_tup_ty as usize].fields[pi].ty;
                    let fv = project_val_field(&mut hctx, arg_tup_val, foff, fty);
                    emit_pat_match(&mut hctx, mod_st, prog, ha.params[pi], fv, 0u8, &mut dummy_fails);
                }
            }
        }

        // Lower handler body
        match &ha.body {
            ArmBody::Expr(e) => {
                let _ = lower_expr(&mut hctx, mod_st, prog, *e, Option::Some(op_rty), Option::None);
            }
            ArmBody::Assign { lhs, op, rhs } => {
                lower_assign_stmt(&mut hctx, mod_st, prog, *lhs, *op, *rhs);
            }
        }
        hctx.emit_fail_unwind_epilogue();
        let epi_w = hctx.code.cur_word();
        for ri in 0usize..hctx.ret_patches.len() {
            hctx.code.patch_b(hctx.ret_patches[ri], epi_w);
        }
        hctx.code.push_res(encode_add_sub_imm(W::W64, false, false, 31u32, 29u32, 0u32, false), "effh: sp");
        hctx.code.push_res(encode_stp_ldp(true, 1u32, 29u32, 30u32, 31u32, 2i32), "effh: ldp");
        hctx.code.push(encode_ret());
        let hmax = hctx.max_frame_off;
        if !hctx.code.err.is_empty() {
            mod_st.record_err(hctx.code.err.as_str());
        }
        let FnCtx { code: hcode, .. } = hctx;
        let hef = hcode.finalize_with_prologue(hfid, hmax);
        mod_st.push_emitted(hef, hsym);

        // Push `tl_eff_frame` on caller stack
        let fslot = ctx.alloc_slot(EFF_FRAME_BYTES, 8u32);
        eff_frame_slots.push(fslot);
        ctx.code.emit_addr_off(0u32, 31u32, fslot);
        ctx.code.emit_mov_imm64_val(1u32, op_tag);
        ctx.code.emit_adrp_add(2u32, Callee::Direct(hfid), 0i32);
        ctx.code.emit_addr_off(3u32, 31u32, env_slot);
        ctx.code.emit_bl_ext(EXT_EFF_PUSH);
    }

    // 2. If there is a `Fail::fail` arm, push `tl_fail_frame` and check the explicit fail flag!
    let result: LoweredVal = match fail_arm_idx {
        Option::None => lower_expr(ctx, mod_st, prog, scrutinee, expected_ty, dst_opt),
        Option::Some(fai) => {
            let err_ty_opt = infer_fail_err_ty(&mod_st.wl.tys, expected_ty);
            let err_ty = match err_ty_opt {
                Option::Some(t) => t,
                Option::None => TY_U64,
            };
            let err_sz = mod_st.wl.tys.size_of(prog, err_ty);
            let err_al = mod_st.wl.tys.align_of(prog, err_ty);
            let type_tag: u64 = match err_ty_opt {
                Option::Some(t) => (t as u64) + 1u64,
                Option::None => 0u64, // wildcard match
            };

            let fail_frame_slot = ctx.alloc_slot(FAIL_FRAME_BYTES, 8u32);
            let payload_slot = ctx.alloc_slot(if err_sz < 8u32 { 8u32 } else { err_sz }, err_al);

            // Result slot allocated BEFORE branching so both normal & caught paths write to same slot
            let res_ty_guess = match expected_ty {
                Option::Some(et) => et,
                Option::None => TY_UNIT,
            };
            let pre_res_slot: Option<u32> = match dst_opt {
                Option::Some(d) => Option::Some(d),
                Option::None => {
                    if expected_ty.is_some() && mod_st.wl.tys.size_of(prog, res_ty_guess) > 0u32 {
                        Option::Some(ctx.alloc_ty_slot(mod_st, prog, res_ty_guess))
                    } else {
                        Option::None
                    }
                }
            };

            // tl_a64_fail_push(&fail_frame, type_tag, &payload, err_sz)
            ctx.code.emit_addr_off(0u32, 31u32, fail_frame_slot);
            ctx.code.emit_mov_imm64_val(1u32, type_tag);
            ctx.code.emit_addr_off(2u32, 31u32, payload_slot);
            ctx.code.emit_mov_imm64_val(3u32, err_sz as u64);
            ctx.code.emit_bl_ext(EXT_FAIL_PUSH);

            let ff_scope_depth = ctx.defers.len();
            ctx.fail_frame_stack.push(FailFrameEntry {
                frame_slot: fail_frame_slot,
                scope_depth: ff_scope_depth,
                check_phs: Vec::new(),
            });

            // Normal path
            let norm_val = lower_expr(ctx, mod_st, prog, scrutinee, expected_ty, pre_res_slot);
            let ff_entry = match ctx.fail_frame_stack.pop() {
                Option::Some(e) => e,
                Option::None => FailFrameEntry {
                    frame_slot: fail_frame_slot,
                    scope_depth: ff_scope_depth,
                    check_phs: Vec::new(),
                },
            };
            let final_ty = if !norm_val.is_never { norm_val.ty } else { res_ty_guess };
            let final_res_slot = match pre_res_slot {
                Option::Some(d) => d,
                Option::None => {
                    if mod_st.wl.tys.size_of(prog, final_ty) > 0u32 {
                        ctx.alloc_ty_slot(mod_st, prog, final_ty)
                    } else {
                        0u32
                    }
                }
            };
            let mut end_active_ph: Option<usize> = Option::None;
            let mut done_ph_opt: Option<usize> = Option::None;
            if !norm_val.is_never {
                ctx.code.emit_bl_ext(EXT_FAIL_IS_ACTIVE);
                end_active_ph = Option::Some(ctx.code.emit_cbz_ph(W::W32, true, 0u32)); // cbnz w0, L_check_ff
                if mod_st.wl.tys.size_of(prog, final_ty) > 0u32 {
                    let cv = ctx.coerce_val(mod_st, prog, norm_val, final_ty, Option::Some(final_res_slot));
                    ctx.emit_copy_val_to_slot(mod_st, prog, cv, final_res_slot);
                }
                ctx.code.emit_addr_off(0u32, 31u32, fail_frame_slot);
                ctx.code.emit_bl_ext(EXT_FAIL_POP);
                done_ph_opt = Option::Some(ctx.code.emit_b_ph());
            }

            // L_check_ff: check whether THIS frame caught the active failure
            let check_ff_w = ctx.code.cur_word();
            if let Option::Some(eph) = end_active_ph {
                ctx.code.patch_cbz(eph, W::W32, true, 0u32, check_ff_w);
            }
            for ci in 0usize..ff_entry.check_phs.len() {
                ctx.code.patch_fail_ph(ff_entry.check_phs[ci], check_ff_w);
            }
            ctx.code.emit_addr_off(0u32, 31u32, fail_frame_slot);
            ctx.code.emit_bl_ext(EXT_FAIL_TAKE_CAUGHT);
            let caught_ph = ctx.code.emit_cbz_ph(W::W32, true, 0u32); // cbnz w0, L_caught

            // Caught by an outer handle: propagate to enclosing fail frame or function unwind
            ctx.emit_propagate_active_fail(mod_st, prog);

            // Caught path (tl_a64_fail_throw already popped fail_top and restored eff_top!)
            let caught_w = ctx.code.cur_word();
            ctx.code.patch_cbz(caught_ph, W::W32, true, 0u32, caught_w);
            ctx.push_scope();
            if let Option::Some(ha) = arena.handler_arms.get(arms.at(fai)) {
                if ha.params.len() > 0usize {
                    let pv = LoweredVal {
                        ty: err_ty,
                        slot: payload_slot,
                        is_lval: true,
                        is_ptr: false,
                        is_never: false,
                    };
                    let mut dummy_fails: Vec<usize> = Vec::new();
                    emit_pat_match(ctx, mod_st, prog, ha.params[0usize], pv, 0u8, &mut dummy_fails);
                }
                let arm_val = match &ha.body {
                    ArmBody::Expr(e) => lower_expr(ctx, mod_st, prog, *e, Option::Some(final_ty), Option::Some(final_res_slot)),
                    ArmBody::Assign { lhs, op, rhs } => {
                        lower_assign_stmt(ctx, mod_st, prog, *lhs, *op, *rhs);
                        LoweredVal::unit()
                    }
                };
                if !arm_val.is_never && mod_st.wl.tys.size_of(prog, final_ty) > 0u32 {
                    let cv = ctx.coerce_val(mod_st, prog, arm_val, final_ty, Option::Some(final_res_slot));
                    ctx.emit_copy_val_to_slot(mod_st, prog, cv, final_res_slot);
                }
            }
            ctx.emit_defers_for_top(mod_st, prog);
            ctx.pop_scope_no_frame_reset();

            let done_w = ctx.code.cur_word();
            if let Option::Some(dph) = done_ph_opt {
                ctx.code.patch_b(dph, done_w);
            }
            LoweredVal {
                ty: final_ty,
                slot: final_res_slot,
                is_lval: false,
                is_ptr: false,
                is_never: false,
            }
        }
    };

    // 3. Pop tail-resumptive effect frames in reverse order
    let mut ti = eff_frame_slots.len();
    while ti > 0usize
        decreases ti
    {
        ti -= 1usize;
        ctx.code.emit_addr_off(0u32, 31u32, eff_frame_slots[ti]);
        ctx.code.emit_bl_ext(EXT_EFF_POP);
    }

    result
}

/// Lowers an effect operation call (`Alloc::*`, `Fail::fail`, `Diag::report`, `Steps::*`, general effects).
fn try_lower_effect_op_call(
    ctx: &mut FnCtx,
    mod_st: &mut LowerModule,
    prog: &MonoProgram,
    segs: &Vec<String>,
    args: &Vec<ExprId>,
    expected_ty: Option<u32>,
    dst_opt: Option<u32>,
) -> Option<LoweredVal> with Alloc + div {
    if segs.len() < 2usize {
        return Option::None;
    }
    let eff_nm = segs[segs.len() - 2usize].as_str();
    let op_nm = segs[segs.len() - 1usize].as_str();

    // 1. Alloc effect operations
    if eff_nm == "Alloc" {
        if op_nm == "alloc_bytes" && args.len() >= 2usize {
            let sz_v = lower_expr(ctx, mod_st, prog, args[0usize], Option::Some(TY_USIZE), Option::None);
            let al_v = lower_expr(ctx, mod_st, prog, args[1usize], Option::Some(TY_USIZE), Option::None);
            let mut p_tys: Vec<u32> = Vec::with_capacity(2usize);
            p_tys.push(TY_USIZE);
            p_tys.push(TY_USIZE);
            let mut a_vals: Vec<LoweredVal> = Vec::with_capacity(2usize);
            a_vals.push(sz_v);
            a_vals.push(al_v);
            let rty = mod_st.wl.tys.intern(MonoTy::MutPtr(TY_U8));
            return Option::Some(ctx.emit_abi_call(
                mod_st,
                prog,
                Option::Some(Callee::Extern(ExternId(EXT_ALLOC_BYTES))),
                Option::None,
                p_tys.as_slice(),
                a_vals.as_slice(),
                rty,
                dst_opt,
            ));
        }
        if op_nm == "try_alloc_bytes" && args.len() >= 2usize {
            let sz_v = lower_expr(ctx, mod_st, prog, args[0usize], Option::Some(TY_USIZE), Option::None);
            let al_v = lower_expr(ctx, mod_st, prog, args[1usize], Option::Some(TY_USIZE), Option::None);
            let mut p_tys: Vec<u32> = Vec::with_capacity(2usize);
            p_tys.push(TY_USIZE);
            p_tys.push(TY_USIZE);
            let mut a_vals: Vec<LoweredVal> = Vec::with_capacity(2usize);
            a_vals.push(sz_v);
            a_vals.push(al_v);
            let ptr_ty = mod_st.wl.tys.intern(MonoTy::MutPtr(TY_U8));
            let ptr_v = ctx.emit_abi_call(
                mod_st,
                prog,
                Option::Some(Callee::Extern(ExternId(EXT_TRY_ALLOC_BYTES))),
                Option::None,
                p_tys.as_slice(),
                a_vals.as_slice(),
                ptr_ty,
                Option::None,
            );
            let rty = match expected_ty {
                Option::Some(et) => et,
                Option::None => match mod_st.wl.resolve_named_type(prog, "std::alloc::alloc::TryAllocBytes", Vec::new()) {
                    Option::Some(t) => t,
                    Option::None => TY_UNIT,
                },
            };
            mod_st.wl.tys.ensure_layout(prog, rty);
            let mut ok_discr: u64 = 0u64;
            let mut oom_discr: u64 = 1u64;
            let mut ok_off: u32 = 8u32;
            for vi in 0usize..mod_st.wl.tys.layouts[rty as usize].variants.len() {
                let vl = &mod_st.wl.tys.layouts[rty as usize].variants[vi];
                if vl.name.as_str() == "Ok" {
                    ok_discr = vl.discr;
                    if vl.fields.len() > 0usize {
                        ok_off = vl.fields[0usize].offset;
                    }
                } else if vl.name.as_str() == "Oom" {
                    oom_discr = vl.discr;
                }
            }
            let rslot = match dst_opt {
                Option::Some(d) => d,
                Option::None => ctx.alloc_ty_slot(mod_st, prog, rty),
            };
            ctx.emit_load_scalar(mod_st, prog, ptr_v, 9u32);
            let null_ph = ctx.code.emit_cbz_ph(W::W64, false, 9u32);
            ctx.code.emit_mov_imm64_val(10u32, ok_discr);
            ctx.code.emit_store_off(W::W32, 10u32, 31u32, rslot);
            ctx.code.emit_store_off(W::W64, 9u32, 31u32, rslot + ok_off);
            let end_ph = ctx.code.emit_b_ph();
            let null_w = ctx.code.cur_word();
            ctx.code.patch_cbz(null_ph, W::W64, false, 9u32, null_w);
            ctx.code.emit_mov_imm64_val(10u32, oom_discr);
            ctx.code.emit_store_off(W::W32, 10u32, 31u32, rslot);
            let end_w = ctx.code.cur_word();
            ctx.code.patch_b(end_ph, end_w);
            return Option::Some(LoweredVal {
                ty: rty,
                slot: rslot,
                is_lval: false,
                is_ptr: false,
                is_never: false,
            });
        }
        if op_nm == "dealloc_bytes" && args.len() >= 3usize {
            let ptr_ty = mod_st.wl.tys.intern(MonoTy::MutPtr(TY_U8));
            let p_v = lower_expr(ctx, mod_st, prog, args[0usize], Option::Some(ptr_ty), Option::None);
            let sz_v = lower_expr(ctx, mod_st, prog, args[1usize], Option::Some(TY_USIZE), Option::None);
            let al_v = lower_expr(ctx, mod_st, prog, args[2usize], Option::Some(TY_USIZE), Option::None);
            let mut p_tys: Vec<u32> = Vec::with_capacity(3usize);
            p_tys.push(ptr_ty);
            p_tys.push(TY_USIZE);
            p_tys.push(TY_USIZE);
            let mut a_vals: Vec<LoweredVal> = Vec::with_capacity(3usize);
            a_vals.push(p_v);
            a_vals.push(sz_v);
            a_vals.push(al_v);
            let _ = ctx.emit_abi_call(
                mod_st,
                prog,
                Option::Some(Callee::Extern(ExternId(EXT_DEALLOC_BYTES))),
                Option::None,
                p_tys.as_slice(),
                a_vals.as_slice(),
                TY_UNIT,
                Option::None,
            );
            return Option::Some(LoweredVal::unit());
        }
        if op_nm == "realloc_bytes" && args.len() >= 4usize {
            let ptr_ty = mod_st.wl.tys.intern(MonoTy::MutPtr(TY_U8));
            let p_v = lower_expr(ctx, mod_st, prog, args[0usize], Option::Some(ptr_ty), Option::None);
            let osz_v = lower_expr(ctx, mod_st, prog, args[1usize], Option::Some(TY_USIZE), Option::None);
            let nsz_v = lower_expr(ctx, mod_st, prog, args[2usize], Option::Some(TY_USIZE), Option::None);
            let al_v = lower_expr(ctx, mod_st, prog, args[3usize], Option::Some(TY_USIZE), Option::None);
            let mut p_tys: Vec<u32> = Vec::with_capacity(4usize);
            p_tys.push(ptr_ty);
            p_tys.push(TY_USIZE);
            p_tys.push(TY_USIZE);
            p_tys.push(TY_USIZE);
            let mut a_vals: Vec<LoweredVal> = Vec::with_capacity(4usize);
            a_vals.push(p_v);
            a_vals.push(osz_v);
            a_vals.push(nsz_v);
            a_vals.push(al_v);
            return Option::Some(ctx.emit_abi_call(
                mod_st,
                prog,
                Option::Some(Callee::Extern(ExternId(EXT_REALLOC_BYTES))),
                Option::None,
                p_tys.as_slice(),
                a_vals.as_slice(),
                ptr_ty,
                dst_opt,
            ));
        }
    }

    // 2. Fail::fail(e)
    if eff_nm == "Fail" && op_nm == "fail" && args.len() >= 1usize {
        let ev = lower_expr(ctx, mod_st, prog, args[0usize], Option::None, Option::None);
        if ev.is_never {
            return Option::Some(LoweredVal::never());
        }
        let mv = ctx.materialize_val(mod_st, prog, ev, Option::None);
        let esz = mod_st.wl.tys.size_of(prog, mv.ty);
        let type_tag = (mv.ty as u64) + 1u64;
        let in_handle = ctx.fail_frame_stack.len() > 0usize;
        let target_depth = if in_handle {
            ctx.fail_frame_stack[ctx.fail_frame_stack.len() - 1usize].scope_depth
        } else {
            0usize
        };
        ctx.emit_defers_down_to(mod_st, prog, target_depth);
        ctx.code.emit_mov_imm64_val(0u32, type_tag);
        ctx.code.emit_addr_off(1u32, 31u32, mv.slot);
        ctx.code.emit_mov_imm64_val(2u32, esz as u64);
        ctx.code.emit_bl_ext(EXT_FAIL_THROW);
        let b_ph = ctx.code.emit_b_ph();
        if in_handle {
            let top = ctx.fail_frame_stack.len() - 1usize;
            ctx.fail_frame_stack.update(top, |ff| {
                ff.check_phs.push((b_ph, false));
            });
        } else {
            ctx.fail_unwind_phs.push((b_ph, false));
        }
        return Option::Some(LoweredVal::never());
    }

    // 3. General tail-resumptive effect operation (`Diag::report`, `Steps::*`, `Store::*`, etc.)
    let mut eff_segs: Vec<String> = Vec::with_capacity(segs.len() - 1usize);
    for si in 0usize..(segs.len() - 1usize) {
        eff_segs.push(segs[si].clone());
    }
    if let Option::Some((tag_key, ptys, rty)) =
        resolve_effect_op_info(mod_st, prog, ctx.file_idx, &eff_segs, op_nm)
    {
        let op_tag = mod_st.eff_op_tag(tag_key.as_str());
        let arg_ptr_slot: Option<u32> = if ptys.len() > 0usize {
            let mut tup_elems: Vec<u32> = Vec::with_capacity(ptys.len());
            for pi in 0usize..ptys.len() {
                tup_elems.push(ptys[pi]);
            }
            let tup_ty = mod_st.wl.tys.intern(MonoTy::Tuple(tup_elems));
            let tslot = ctx.alloc_ty_slot(mod_st, prog, tup_ty);
            for pi in 0usize..ptys.len() {
                if pi < args.len() {
                    let foff = mod_st.wl.tys.layouts[tup_ty as usize].fields[pi].offset;
                    let av = lower_expr(ctx, mod_st, prog, args[pi], Option::Some(ptys[pi]), Option::None);
                    let cv = ctx.coerce_val(mod_st, prog, av, ptys[pi], Option::None);
                    ctx.emit_copy_val_to_slot(mod_st, prog, cv, tslot + foff);
                }
            }
            Option::Some(tslot)
        } else {
            Option::None
        };

        let rsz = mod_st.wl.tys.size_of(prog, rty);
        let ret_slot: Option<u32> = if rsz > 0u32 {
            match dst_opt {
                Option::Some(d) => Option::Some(d),
                Option::None => Option::Some(ctx.alloc_ty_slot(mod_st, prog, rty)),
            }
        } else {
            Option::None
        };

        ctx.code.emit_mov_imm64_val(0u32, op_tag);
        match arg_ptr_slot {
            Option::Some(aslot) => ctx.code.emit_addr_off(1u32, 31u32, aslot),
            Option::None => ctx.code.emit_mov_imm64_val(1u32, 0u64),
        }
        match ret_slot {
            Option::Some(rslot) => ctx.code.emit_addr_off(2u32, 31u32, rslot),
            Option::None => ctx.code.emit_mov_imm64_val(2u32, 0u64),
        }
        ctx.record_call_site_if_enabled(mod_st, prog);
        ctx.code.emit_bl_ext(EXT_EFF_DISPATCH);
        if rsz > 0u32 {
            let handled_ph = ctx.code.emit_cbz_ph(W::W64, true, 0u32);
            ctx.code.emit_mov_imm64_val(0u32, 9u64);
            ctx.code.emit_bl_ext(EXT_TRAP);
            let hw = ctx.code.cur_word();
            ctx.code.patch_cbz(handled_ph, W::W64, true, 0u32, hw);
            ctx.emit_fail_check_after_call(mod_st, prog);
            let rs = match ret_slot { Option::Some(d) => d, Option::None => 0u32 };
            return Option::Some(LoweredVal {
                ty: rty,
                slot: rs,
                is_lval: false,
                is_ptr: false,
                is_never: false,
            });
        }
        ctx.emit_fail_check_after_call(mod_st, prog);
        return Option::Some(LoweredVal::unit());
    }

    if eff_nm == "Steps" || eff_nm == "Trace" {
        return Option::Some(LoweredVal::unit());
    }
    Option::None
}

// ---- Blocks, Statements, Assignments & Conditions ---------------------------------------------------

/// Counts the declared generic type parameters of a struct or enum definition.
fn adt_ty_param_count(prog: &MonoProgram, is_enum: bool, mod_path: &str, name: &str) -> usize with Alloc {
    let key = join_two(mod_path, name);
    let def_opt = if is_enum { prog.enums.get(&key) } else { prog.structs.get(&key) };
    let Option::Some((dfidx, diid)) = def_opt else {
        return 0usize;
    };
    let Option::Some(it) = prog.file_arena(*dfidx).items.get(*diid) else {
        return 0usize;
    };
    let generics_opt: Option<&Vec<GenericParamAst>> = match &it.kind {
        ItemKind::Enum(en) => Option::Some(&en.generics),
        ItemKind::Struct(st) => Option::Some(&st.generics),
        _ => Option::None,
    };
    let Option::Some(generics) = generics_opt else {
        return 0usize;
    };
    let mut n: usize = 0usize;
    for gi in 0usize..generics.len() {
        if let GenericParamAst::Type { .. } = &generics[gi] {
            n += 1usize;
        }
    }
    n
}

fn ty_has_direct_targs_ready(prog: &MonoProgram, mod_st: &LowerModule, ty: u32) -> bool with Alloc {
    match mod_st.wl.tys.get(ty) {
        MonoTy::Enum { mod_path, name, targs } => {
            let need = adt_ty_param_count(prog, true, mod_path.as_str(), name.as_str());
            if targs.len() < need {
                return false;
            }
            for i in 0usize..targs.len() {
                if targs[i] == TY_UNIT {
                    return false;
                }
            }
            true
        }
        MonoTy::Struct { mod_path, name, targs } => {
            let need = adt_ty_param_count(prog, false, mod_path.as_str(), name.as_str());
            if targs.len() < need {
                return false;
            }
            for i in 0usize..targs.len() {
                if targs[i] == TY_UNIT {
                    return false;
                }
            }
            true
        }
        _ => true,
    }
}

/// Returns `true` if `ty` is an under-parameterized generic `Enum`/`Struct` (fewer `targs` than
/// declared type parameters, or any `TY_UNIT` placeholder arg), or a `Tuple` containing one.
fn ty_is_incomplete(prog: &MonoProgram, mod_st: &LowerModule, ty: u32) -> bool with Alloc + div {
    match mod_st.wl.tys.get(ty) {
        MonoTy::Enum { mod_path, name, targs } => {
            let need = adt_ty_param_count(prog, true, mod_path.as_str(), name.as_str());
            if targs.len() < need {
                return true;
            }
            for i in 0usize..targs.len() {
                if targs[i] == TY_UNIT || ty_is_incomplete(prog, mod_st, targs[i]) {
                    return true;
                }
            }
            false
        }
        MonoTy::Struct { mod_path, name, targs } => {
            let need = adt_ty_param_count(prog, false, mod_path.as_str(), name.as_str());
            if targs.len() < need {
                return true;
            }
            for i in 0usize..targs.len() {
                if targs[i] == TY_UNIT || ty_is_incomplete(prog, mod_st, targs[i]) {
                    return true;
                }
            }
            false
        }
        MonoTy::Tuple(es) => {
            for i in 0usize..es.len() {
                if ty_is_incomplete(prog, mod_st, es[i]) {
                    return true;
                }
            }
            false
        }
        _ => false,
    }
}

/// Merges two candidate branch types, replacing missing or `TY_UNIT` generic args with concrete args.
fn merge_inferred_tys(
    mod_st: &mut LowerModule,
    prog: &MonoProgram,
    a_opt: Option<u32>,
    b_opt: Option<u32>,
) -> Option<u32> with Alloc + div {
    let Option::Some(a) = a_opt else { return b_opt; };
    let Option::Some(b) = b_opt else { return Option::Some(a); };
    if a == TY_NEVER {
        return Option::Some(b);
    }
    if b == TY_NEVER {
        return Option::Some(a);
    }
    if a == b {
        return Option::Some(a);
    }
    let mut enum_merge: Option<(String, String, Vec<u32>, Vec<u32>)> = Option::None;
    let mut struct_merge: Option<(String, String, Vec<u32>, Vec<u32>)> = Option::None;
    let mut tuple_merge: Option<(Vec<u32>, Vec<u32>)> = Option::None;
    match (mod_st.wl.tys.get(a), mod_st.wl.tys.get(b)) {
        (
            MonoTy::Enum { mod_path: ma, name: na, targs: args_a },
            MonoTy::Enum { mod_path: mb, name: nb, targs: args_b },
        ) => {
            if ma.as_str() == mb.as_str() && na.as_str() == nb.as_str() {
                let mut ca: Vec<u32> = Vec::with_capacity(args_a.len());
                let mut cb: Vec<u32> = Vec::with_capacity(args_b.len());
                for i in 0usize..args_a.len() {
                    ca.push(args_a[i]);
                }
                for i in 0usize..args_b.len() {
                    cb.push(args_b[i]);
                }
                enum_merge = Option::Some((ma.clone(), na.clone(), ca, cb));
            }
        }
        (
            MonoTy::Struct { mod_path: ma, name: na, targs: args_a },
            MonoTy::Struct { mod_path: mb, name: nb, targs: args_b },
        ) => {
            if ma.as_str() == mb.as_str() && na.as_str() == nb.as_str() {
                let mut ca: Vec<u32> = Vec::with_capacity(args_a.len());
                let mut cb: Vec<u32> = Vec::with_capacity(args_b.len());
                for i in 0usize..args_a.len() {
                    ca.push(args_a[i]);
                }
                for i in 0usize..args_b.len() {
                    cb.push(args_b[i]);
                }
                struct_merge = Option::Some((ma.clone(), na.clone(), ca, cb));
            }
        }
        (MonoTy::Tuple(ea), MonoTy::Tuple(eb)) => {
            if ea.len() == eb.len() {
                let mut ca: Vec<u32> = Vec::with_capacity(ea.len());
                let mut cb: Vec<u32> = Vec::with_capacity(eb.len());
                for i in 0usize..ea.len() {
                    ca.push(ea[i]);
                    cb.push(eb[i]);
                }
                tuple_merge = Option::Some((ca, cb));
            }
        }
        _ => {}
    }
    if let Option::Some((ma, na, args_a, args_b)) = enum_merge {
        let n = if args_a.len() >= args_b.len() { args_a.len() } else { args_b.len() };
        let mut merged: Vec<u32> = Vec::with_capacity(n);
        for i in 0usize..n {
            let ai = if i < args_a.len() { args_a[i] } else { TY_UNIT };
            let bi = if i < args_b.len() { args_b[i] } else { TY_UNIT };
            if ai == TY_UNIT {
                merged.push(bi);
            } else if bi == TY_UNIT {
                merged.push(ai);
            } else {
                let m = merge_inferred_tys(mod_st, prog, Option::Some(ai), Option::Some(bi));
                merged.push(match m { Option::Some(t) => t, Option::None => ai });
            }
        }
        let ty = mod_st.wl.tys.intern(MonoTy::Enum { mod_path: ma, name: na, targs: merged });
        return Option::Some(ty);
    }
    if let Option::Some((ma, na, args_a, args_b)) = struct_merge {
        let n = if args_a.len() >= args_b.len() { args_a.len() } else { args_b.len() };
        let mut merged: Vec<u32> = Vec::with_capacity(n);
        for i in 0usize..n {
            let ai = if i < args_a.len() { args_a[i] } else { TY_UNIT };
            let bi = if i < args_b.len() { args_b[i] } else { TY_UNIT };
            if ai == TY_UNIT {
                merged.push(bi);
            } else if bi == TY_UNIT {
                merged.push(ai);
            } else {
                let m = merge_inferred_tys(mod_st, prog, Option::Some(ai), Option::Some(bi));
                merged.push(match m { Option::Some(t) => t, Option::None => ai });
            }
        }
        let ty = mod_st.wl.tys.intern(MonoTy::Struct { mod_path: ma, name: na, targs: merged });
        return Option::Some(ty);
    }
    if let Option::Some((ea, eb)) = tuple_merge {
        let mut merged: Vec<u32> = Vec::with_capacity(ea.len());
        for i in 0usize..ea.len() {
            let m = merge_inferred_tys(mod_st, prog, Option::Some(ea[i]), Option::Some(eb[i]));
            merged.push(match m { Option::Some(t) => t, Option::None => ea[i] });
        }
        let ty = mod_st.wl.tys.intern(MonoTy::Tuple(merged));
        return Option::Some(ty);
    }
    if ty_is_incomplete(prog, mod_st, a) && !ty_is_incomplete(prog, mod_st, b) {
        return Option::Some(b);
    }
    Option::Some(a)
}

/// Peels thin `&T`/`&mut T` references off a `MonoTy` for match ergonomics.
fn peel_ref_ty_for_hint(mod_st: &LowerModule, ty: u32, bm: u8) -> (u32, u8) with div {
    match mod_st.wl.tys.get(ty) {
        MonoTy::Ref(inner) => peel_ref_ty_for_hint(mod_st, *inner, 1u8),
        MonoTy::MutRef(inner) => {
            let next_bm = if bm == 1u8 { 1u8 } else { 2u8 };
            peel_ref_ty_for_hint(mod_st, *inner, next_bm)
        }
        _ => (ty, bm),
    }
}

/// Collects simple variable `(name, ty)` bindings introduced by `pat` matching a value of type `scrut_ty`.
fn collect_pat_ty_hints(
    ctx: &FnCtx,
    mod_st: &mut LowerModule,
    prog: &MonoProgram,
    pat_id: PatId,
    scrut_ty: u32,
    bm: u8,
    out: &mut Vec<(String, u32)>,
) with Alloc + div {
    let fidx = ctx.file_idx;
    let src = prog.file_src(fidx);
    let arena = prog.file_arena(fidx);
    let Option::Some(pat) = arena.pats.get(pat_id) else {
        return;
    };
    match &pat.kind {
        PatKind::Ident { name, subpat, .. } => {
            let nm = mono_span_ident(src, *name);
            let bty = if bm == 1u8 {
                mod_st.wl.tys.intern(MonoTy::Ref(scrut_ty))
            } else if bm == 2u8 {
                mod_st.wl.tys.intern(MonoTy::MutRef(scrut_ty))
            } else {
                scrut_ty
            };
            out.push((nm, bty));
            if let Option::Some(sp) = *subpat {
                collect_pat_ty_hints(ctx, mod_st, prog, sp, scrut_ty, bm, out);
            }
        }
        PatKind::Ref { inner, .. } => {
            let inner_ty = match mod_st.wl.tys.get(scrut_ty) {
                MonoTy::Ref(t) | MonoTy::MutRef(t) => *t,
                _ => scrut_ty,
            };
            collect_pat_ty_hints(ctx, mod_st, prog, *inner, inner_ty, 0u8, out);
        }
        PatKind::Tuple(elems) => {
            let (inner_ty, eff_bm) = peel_ref_ty_for_hint(mod_st, scrut_ty, bm);
            mod_st.wl.tys.ensure_layout(prog, inner_ty);
            let mut non_g: Vec<PatId> = Vec::new();
            for i in 0usize..elems.len() {
                if let PatElem::Pat { is_ghost, pat: sub } = &elems[i] {
                    if !*is_ghost {
                        non_g.push(*sub);
                    }
                }
            }
            if non_g.len() == 1usize && mod_st.wl.tys.layouts[inner_ty as usize].fields.len() == 0usize {
                collect_pat_ty_hints(ctx, mod_st, prog, non_g[0usize], inner_ty, eff_bm, out);
            } else {
                let n_fields = mod_st.wl.tys.layouts[inner_ty as usize].fields.len();
                let mut fi: usize = 0usize;
                for i in 0usize..non_g.len() {
                    while fi < n_fields && mod_st.wl.tys.layouts[inner_ty as usize].fields[fi].is_ghost
                        decreases n_fields - fi
                    {
                        fi += 1usize;
                    }
                    if fi >= n_fields {
                        break;
                    }
                    let fty = mod_st.wl.tys.layouts[inner_ty as usize].fields[fi].ty;
                    collect_pat_ty_hints(ctx, mod_st, prog, non_g[i], fty, eff_bm, out);
                    fi += 1usize;
                }
            }
        }
        PatKind::TupleStruct { path, elems } => {
            let (inner_ty, eff_bm) = peel_ref_ty_for_hint(mod_st, scrut_ty, bm);
            mod_st.wl.tys.ensure_layout(prog, inner_ty);
            let last_nm = match path {
                ExprPathOrQual::Path(tp) => {
                    if tp.segs.len() > 0usize {
                        mono_path_seg_str(src, tp.segs[tp.segs.len() - 1usize].kind)
                    } else {
                        String::new()
                    }
                }
                ExprPathOrQual::Qual(qp) => {
                    if qp.segs.len() > 0usize {
                        mono_path_seg_str(src, qp.segs[qp.segs.len() - 1usize].kind)
                    } else {
                        String::new()
                    }
                }
            };
            if !last_nm.is_empty() {
                let mut vidx_opt: Option<usize> = Option::None;
                for vi in 0usize..mod_st.wl.tys.layouts[inner_ty as usize].variants.len() {
                    if mod_st.wl.tys.layouts[inner_ty as usize].variants[vi].name.as_str() == last_nm.as_str() {
                        vidx_opt = Option::Some(vi);
                        break;
                    }
                }
                if let Option::Some(vi) = vidx_opt {
                    let n_vf = mod_st.wl.tys.layouts[inner_ty as usize].variants[vi].fields.len();
                    let mut fi: usize = 0usize;
                    for i in 0usize..elems.len() {
                        match &elems[i] {
                            PatElem::Pat { is_ghost, pat: sub } => {
                                if *is_ghost {
                                    continue;
                                }
                                while fi < n_vf
                                    && mod_st.wl.tys.layouts[inner_ty as usize].variants[vi].fields[fi].is_ghost
                                    decreases n_vf - fi
                                {
                                    fi += 1usize;
                                }
                                if fi >= n_vf {
                                    break;
                                }
                                let fty = mod_st.wl.tys.layouts[inner_ty as usize].variants[vi].fields[fi].ty;
                                collect_pat_ty_hints(ctx, mod_st, prog, *sub, fty, eff_bm, out);
                                fi += 1usize;
                            }
                            PatElem::Rest { .. } => break,
                        }
                    }
                } else {
                    let n_f = mod_st.wl.tys.layouts[inner_ty as usize].fields.len();
                    let mut fi: usize = 0usize;
                    for i in 0usize..elems.len() {
                        match &elems[i] {
                            PatElem::Pat { is_ghost, pat: sub } => {
                                if *is_ghost {
                                    continue;
                                }
                                while fi < n_f && mod_st.wl.tys.layouts[inner_ty as usize].fields[fi].is_ghost
                                    decreases n_f - fi
                                {
                                    fi += 1usize;
                                }
                                if fi >= n_f {
                                    break;
                                }
                                let fty = mod_st.wl.tys.layouts[inner_ty as usize].fields[fi].ty;
                                collect_pat_ty_hints(ctx, mod_st, prog, *sub, fty, eff_bm, out);
                                fi += 1usize;
                            }
                            PatElem::Rest { .. } => break,
                        }
                    }
                }
            }
        }
        PatKind::Struct { path, fields, .. } => {
            let (inner_ty, eff_bm) = peel_ref_ty_for_hint(mod_st, scrut_ty, bm);
            mod_st.wl.tys.ensure_layout(prog, inner_ty);
            let last_nm = match path {
                ExprPathOrQual::Path(tp) => {
                    if tp.segs.len() > 0usize {
                        mono_path_seg_str(src, tp.segs[tp.segs.len() - 1usize].kind)
                    } else {
                        String::new()
                    }
                }
                ExprPathOrQual::Qual(qp) => {
                    if qp.segs.len() > 0usize {
                        mono_path_seg_str(src, qp.segs[qp.segs.len() - 1usize].kind)
                    } else {
                        String::new()
                    }
                }
            };
            let mut vidx_opt: Option<usize> = Option::None;
            if !last_nm.is_empty() {
                for vi in 0usize..mod_st.wl.tys.layouts[inner_ty as usize].variants.len() {
                    if mod_st.wl.tys.layouts[inner_ty as usize].variants[vi].name.as_str() == last_nm.as_str() {
                        vidx_opt = Option::Some(vi);
                        break;
                    }
                }
            }
            for fi in 0usize..fields.len() {
                if let FieldPatAst::Field { is_ghost, field_name, pat: fp_opt, .. } = &fields[fi] {
                    if *is_ghost {
                        continue;
                    }
                    let fnm = mono_span_ident(src, *field_name);
                    let mut fty_opt: Option<u32> = Option::None;
                    match vidx_opt {
                        Option::Some(vi) => {
                            for lfi in 0usize..mod_st.wl.tys.layouts[inner_ty as usize].variants[vi].fields.len() {
                                if mod_st.wl.tys.layouts[inner_ty as usize].variants[vi].fields[lfi].name.as_str()
                                    == fnm.as_str()
                                {
                                    fty_opt = Option::Some(
                                        mod_st.wl.tys.layouts[inner_ty as usize].variants[vi].fields[lfi].ty,
                                    );
                                    break;
                                }
                            }
                        }
                        Option::None => {
                            for lfi in 0usize..mod_st.wl.tys.layouts[inner_ty as usize].fields.len() {
                                if mod_st.wl.tys.layouts[inner_ty as usize].fields[lfi].name.as_str() == fnm.as_str() {
                                    fty_opt = Option::Some(mod_st.wl.tys.layouts[inner_ty as usize].fields[lfi].ty);
                                    break;
                                }
                            }
                        }
                    }
                    if let Option::Some(fty) = fty_opt {
                        match *fp_opt {
                            Option::Some(subp) => {
                                collect_pat_ty_hints(ctx, mod_st, prog, subp, fty, eff_bm, out);
                            }
                            Option::None => {
                                let bty = if eff_bm == 1u8 {
                                    mod_st.wl.tys.intern(MonoTy::Ref(fty))
                                } else if eff_bm == 2u8 {
                                    mod_st.wl.tys.intern(MonoTy::MutRef(fty))
                                } else {
                                    fty
                                };
                                out.push((fnm, bty));
                            }
                        }
                    }
                }
            }
        }
        PatKind::Or(alts) => {
            if alts.len() > 0usize {
                collect_pat_ty_hints(ctx, mod_st, prog, alts[0usize], scrut_ty, bm, out);
            }
        }
        _ => {}
    }
}

/// Side-effect-free type peek on a statement-free block's tail expression (never reads shadowed locals).
fn peek_block_ty(
    ctx: &FnCtx,
    mod_st: &mut LowerModule,
    prog: &MonoProgram,
    blk_id: BlockId,
    extra: &Vec<(String, u32)>,
    depth: u32,
) -> Option<u32> with Alloc + div {
    if depth >= 6u32 {
        return Option::None;
    }
    let arena = prog.file_arena(ctx.file_idx);
    let Option::Some(blk) = arena.blocks.get(blk_id) else {
        return Option::None;
    };
    if blk.stmts.len() > 0u32 {
        return Option::None;
    }
    match blk.tail {
        Option::Some(teid) => peek_expr_ty(ctx, mod_st, prog, teid, extra, depth + 1u32),
        Option::None => Option::None,
    }
}

/// Side-effect-free type peek on an expression (used before lowering `if`/`match` when `expected_ty`
/// is missing or has placeholder `TY_UNIT` generic arguments).
fn peek_expr_ty(
    ctx: &FnCtx,
    mod_st: &mut LowerModule,
    prog: &MonoProgram,
    eid: ExprId,
    extra: &Vec<(String, u32)>,
    depth: u32,
) -> Option<u32> with Alloc + div {
    if depth >= 6u32 {
        return Option::None;
    }
    let fidx = ctx.file_idx;
    let src = prog.file_src(fidx);
    let arena = prog.file_arena(fidx);
    let Option::Some(ex) = arena.exprs.get(eid) else {
        return Option::None;
    };
    match &ex.kind {
        ExprKind::Block(bid) => peek_block_ty(ctx, mod_st, prog, *bid, extra, depth + 1u32),
        ExprKind::Return(_) | ExprKind::Break { .. } | ExprKind::Continue { .. } => Option::None,
        ExprKind::Lit(lit) => match lit {
            LitAst::Bool(_) => Option::Some(TY_BOOL),
            LitAst::Char(_) => Option::Some(TY_CHAR),
            LitAst::Byte(_) => Option::Some(TY_U8),
            LitAst::Str(_) | LitAst::RawStr { .. } => Option::Some(TY_STR),
            LitAst::ByteStr(_) => Option::Some(mod_st.wl.tys.intern(MonoTy::Slice(TY_U8))),
            LitAst::Int { data, .. } => match data.suffix {
                IntSuffix::None => Option::None,
                _ => Option::Some(int_suffix_to_ty(data.suffix, Option::None)),
            },
            LitAst::FStr(_) => Option::None,
        },
        ExprKind::Cast { target, .. } => a64_cast_target(prog, fidx, &target.segs),
        ExprKind::Path(tp) => {
            if tp.segs.len() == 1usize {
                let nm = mono_path_seg_str(src, tp.segs[0usize].kind);
                let mut ei = extra.len();
                while ei > 0usize
                    decreases ei
                {
                    ei -= 1usize;
                    if extra[ei].0.as_str() == nm.as_str() {
                        return Option::Some(extra[ei].1);
                    }
                }
                if let Option::Some((lty, _, _)) = ctx.lookup_local(nm.as_str()) {
                    return Option::Some(lty);
                }
            }
            if let Option::Some((ety, _)) = mod_st.wl.resolve_enum_variant(
                prog,
                fidx,
                tp,
                ctx.self_ty,
                &ctx.ty_subst,
                &ctx.const_subst,
            ) {
                return Option::Some(ety);
            }
            Option::None
        }
        ExprKind::Call { callee, args } => {
            if let Option::Some(cex) = arena.exprs.get(*callee) {
                if let ExprKind::Path(tp) = &cex.kind {
                    let mut arg_tys: Vec<u32> = Vec::new();
                    let mut all_known = true;
                    for i in 0usize..args.len() {
                        if args[i].is_ghost {
                            continue;
                        }
                        match peek_expr_ty(ctx, mod_st, prog, args[i].expr, extra, depth + 1u32) {
                            Option::Some(t) => arg_tys.push(t),
                            Option::None => {
                                all_known = false;
                                arg_tys.push(TY_UNIT);
                            }
                        }
                    }
                    let _ = all_known;
                    let rc = mod_st.wl.resolve_path_call(
                        prog,
                        fidx,
                        tp,
                        ctx.self_ty,
                        &ctx.ty_subst,
                        &ctx.const_subst,
                        &arg_tys,
                    );
                    match rc {
                        ResolvedCall::EnumVariant { enum_ty, .. } => return Option::Some(enum_ty),
                        ResolvedCall::TupleStruct(sty) => return Option::Some(sty),
                        ResolvedCall::Fn(inst_idx) => return Option::Some(mod_st.wl.insts[inst_idx].ret_ty),
                        ResolvedCall::Unresolved => {}
                    }
                }
            }
            Option::None
        }
        ExprKind::StructLit { path, .. } => {
            if path.segs.len() >= 2usize {
                if let Option::Some((ety, _)) = mod_st.wl.resolve_enum_variant(
                    prog,
                    fidx,
                    path,
                    ctx.self_ty,
                    &ctx.ty_subst,
                    &ctx.const_subst,
                ) {
                    return Option::Some(ety);
                }
            }
            if path.segs.len() == 1usize {
                let head = mono_path_seg_str(src, path.segs[0usize].kind);
                if head.as_str() == "Self" {
                    return ctx.self_ty;
                }
            }
            if path.segs.len() > 0usize {
                let mut segs: Vec<String> = Vec::with_capacity(path.segs.len());
                for si in 0usize..path.segs.len() {
                    segs.push(mono_path_seg_str(src, path.segs[si].kind));
                }
                if let Option::Some((dm, dn)) = prog.resolve_path_item_under(&ctx.ty_subst, fidx, &segs) {
                    let mut targs: Vec<u32> = Vec::new();
                    if let Option::Some(gargs) = &path.segs[path.segs.len() - 1usize].args {
                        for gi in 0usize..gargs.len() {
                            if let GenericArgAst::TypeOrRow(tids, _) = &gargs[gi] {
                                if tids.len() == 1usize {
                                    targs.push(resolve_type_ast(
                                        prog,
                                        &mut mod_st.wl.tys,
                                        fidx,
                                        tids[0usize],
                                        ctx.self_ty,
                                        &ctx.ty_subst,
                                        &ctx.const_subst,
                                    ));
                                }
                            }
                        }
                    }
                    let need = adt_ty_param_count(prog, false, dm.as_str(), dn.as_str());
                    if targs.len() >= need {
                        let sty = mod_st.wl.tys.intern(MonoTy::Struct { mod_path: dm, name: dn, targs });
                        return Option::Some(sty);
                    }
                }
            }
            Option::None
        }
        ExprKind::Tuple(elems) => {
            let mut ts: Vec<u32> = Vec::new();
            for i in 0usize..elems.len() {
                if elems[i].is_ghost {
                    continue;
                }
                match peek_expr_ty(ctx, mod_st, prog, elems[i].expr, extra, depth + 1u32) {
                    Option::Some(t) => ts.push(t),
                    Option::None => return Option::None,
                }
            }
            if ts.len() == 0usize {
                Option::Some(TY_UNIT)
            } else if ts.len() == 1usize {
                Option::Some(ts[0usize])
            } else {
                Option::Some(mod_st.wl.tys.intern(MonoTy::Tuple(ts)))
            }
        }
        ExprKind::Unary { op, operand } => match op {
            UnOp::Ref => {
                if let Option::Some(inner) = peek_expr_ty(ctx, mod_st, prog, *operand, extra, depth + 1u32) {
                    Option::Some(mod_st.wl.tys.intern(MonoTy::Ref(inner)))
                } else {
                    Option::None
                }
            }
            UnOp::RefMut => {
                if let Option::Some(inner) = peek_expr_ty(ctx, mod_st, prog, *operand, extra, depth + 1u32) {
                    Option::Some(mod_st.wl.tys.intern(MonoTy::MutRef(inner)))
                } else {
                    Option::None
                }
            }
            UnOp::Deref => {
                if let Option::Some(inner) = peek_expr_ty(ctx, mod_st, prog, *operand, extra, depth + 1u32) {
                    match mod_st.wl.tys.get(inner) {
                        MonoTy::Ref(t) | MonoTy::MutRef(t) | MonoTy::Ptr(t) | MonoTy::MutPtr(t) => Option::Some(*t),
                        _ => Option::None,
                    }
                } else {
                    Option::None
                }
            }
            _ => peek_expr_ty(ctx, mod_st, prog, *operand, extra, depth + 1u32),
        },
        ExprKind::Binary { op, lhs, .. } => match op {
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::And | BinOp::Or => {
                Option::Some(TY_BOOL)
            }
            _ => peek_expr_ty(ctx, mod_st, prog, *lhs, extra, depth + 1u32),
        },
        ExprKind::Field { base, member, .. } => {
            if let Option::Some(bty) = peek_expr_ty(ctx, mod_st, prog, *base, extra, depth + 1u32) {
                let fnm = mono_span_ident(src, *member);
                if let Option::Some((_, fty, ..)) = mod_st.wl.resolve_field_access(prog, bty, fnm.as_str()) {
                    return Option::Some(fty);
                }
            }
            Option::None
        }
        ExprKind::TupleIndex { base, index, .. } => {
            if let Option::Some(bty) = peek_expr_ty(ctx, mod_st, prog, *base, extra, depth + 1u32) {
                let inner = match mod_st.wl.tys.get(bty) {
                    MonoTy::Ref(t) | MonoTy::MutRef(t) => *t,
                    _ => bty,
                };
                mod_st.wl.tys.ensure_layout(prog, inner);
                let idx = *index as usize;
                if idx < mod_st.wl.tys.layouts[inner as usize].fields.len() {
                    return Option::Some(mod_st.wl.tys.layouts[inner as usize].fields[idx].ty);
                }
            }
            Option::None
        }
        ExprKind::If { then_block, else_expr, .. } => {
            let t_opt = peek_block_ty(ctx, mod_st, prog, *then_block, extra, depth + 1u32);
            let e_opt = match *else_expr {
                Option::Some(ee) => peek_expr_ty(ctx, mod_st, prog, ee, extra, depth + 1u32),
                Option::None => Option::None,
            };
            merge_inferred_tys(mod_st, prog, t_opt, e_opt)
        }
        ExprKind::Match { arms, .. } => {
            let mut merged: Option<u32> = Option::None;
            for ai in 0u32..arms.len() {
                if let Option::Some(MatchArm::Arm { body: ArmBody::Expr(beid), .. }) = arena.arms.get(arms.at(ai)) {
                    let at = peek_expr_ty(ctx, mod_st, prog, *beid, extra, depth + 1u32);
                    merged = merge_inferred_tys(mod_st, prog, merged, at);
                }
            }
            merged
        }
        _ => Option::None,
    }
}

/// Returns `true` if `blk_id` is a statement-free block whose tail is a bare `Path` (`Option::None`)
/// or 0-arg `Call` (`Vec::new()`), safe to flip after `else` when `expected_ty` is missing.
fn block_tail_is_bare_nullary(arena: &AstArena, blk_id: BlockId) -> bool {
    let Option::Some(blk) = arena.blocks.get(blk_id) else {
        return false;
    };
    if blk.stmts.len() > 0u32 {
        return false;
    }
    let Option::Some(teid) = blk.tail else {
        return false;
    };
    let Option::Some(ex) = arena.exprs.get(teid) else {
        return false;
    };
    match &ex.kind {
        ExprKind::Path(_) => true,
        ExprKind::Call { args, .. } => args.len() == 0usize,
        _ => false,
    }
}

/// Returns `true` if `eid` contains a `let pat = expr` condition (which binds locals for the `then` branch).
fn expr_has_cond_let(arena: &AstArena, eid: ExprId) -> bool with div {
    let Option::Some(ex) = arena.exprs.get(eid) else {
        return false;
    };
    match &ex.kind {
        ExprKind::CondLet { .. } => true,
        ExprKind::Binary { op: BinOp::And, lhs, rhs } => {
            expr_has_cond_let(arena, *lhs) || expr_has_cond_let(arena, *rhs)
        }
        _ => false,
    }
}

/// Peeks ahead in a block to infer the expected type of an unannotated `let x = Vec::with_capacity(...)`
/// or `let x = Option::None` from the block's tail expression or subsequent `x.push(...)` call.
fn peek_let_hint(
    ctx: &FnCtx,
    mod_st: &mut LowerModule,
    prog: &MonoProgram,
    var_name: &str,
    stmts: IdRange<compiler::front::parse::Stmt>,
    after_idx: u32,
    tail_opt: Option<ExprId>,
    block_expected: Option<u32>,
) -> Option<u32> with Alloc + div {
    let fidx = ctx.file_idx;
    let src = prog.file_src(fidx);
    let arena = prog.file_arena(fidx);

    if let Option::Some(tail_id) = tail_opt {
        if let Option::Some(tex) = arena.exprs.get(tail_id) {
            if let Option::Some(bexp) = block_expected {
                match &tex.kind {
                    ExprKind::Path(tp) => {
                        if tp.segs.len() == 1usize
                            && mono_path_seg_str(src, tp.segs[0usize].kind).as_str() == var_name
                        {
                            return Option::Some(bexp);
                        }
                    }
                    ExprKind::StructLit { fields, .. } => {
                        for fi in 0usize..fields.len() {
                            if let FieldInitAst::Field { is_ghost, name, value, .. } = &fields[fi] {
                                if *is_ghost {
                                    continue;
                                }
                                let fnm = mono_span_ident(src, *name);
                                let mut matches_var = false;
                                match *value {
                                    Option::None => {
                                        if fnm.as_str() == var_name {
                                            matches_var = true;
                                        }
                                    }
                                    Option::Some(veid) => {
                                        if let Option::Some(vex) = arena.exprs.get(veid) {
                                            if let ExprKind::Path(tp) = &vex.kind {
                                                if tp.segs.len() == 1usize
                                                    && mono_path_seg_str(src, tp.segs[0usize].kind).as_str()
                                                        == var_name
                                                {
                                                    matches_var = true;
                                                }
                                            }
                                        }
                                    }
                                }
                                if matches_var {
                                    mod_st.wl.tys.ensure_layout(prog, bexp);
                                    for lfi in 0usize..mod_st.wl.tys.layouts[bexp as usize].fields.len() {
                                        if mod_st.wl.tys.layouts[bexp as usize].fields[lfi].name.as_str()
                                            == fnm.as_str()
                                        {
                                            return Option::Some(
                                                mod_st.wl.tys.layouts[bexp as usize].fields[lfi].ty,
                                            );
                                        }
                                    }
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    // Check subsequent `return var_name;`
    for si in (after_idx + 1u32)..stmts.len() {
        if let Option::Some(st) = arena.stmts.get(stmts.at(si)) {
            if let StmtKind::Expr { expr, .. } = &st.kind {
                if let Option::Some(ex) = arena.exprs.get(*expr) {
                    if let ExprKind::Return(Option::Some(reid)) = &ex.kind {
                        if let Option::Some(rex) = arena.exprs.get(*reid) {
                            if let ExprKind::Path(tp) = &rex.kind {
                                if tp.segs.len() == 1usize
                                    && mono_path_seg_str(src, tp.segs[0usize].kind).as_str() == var_name
                                {
                                    return Option::Some(ctx.ret_ty);
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    Option::None
}

impl FnCtx {
    fn lower_block(
        &mut self,
        mod_st: &mut LowerModule,
        prog: &MonoProgram,
        blk_id: BlockId,
        expected_ty: Option<u32>,
        dst_opt: Option<u32>,
    ) -> LoweredVal with Alloc + div {
        let fidx = self.file_idx;
        let arena = prog.file_arena(fidx);
        let Option::Some(blk) = arena.blocks.get(blk_id) else {
            return LoweredVal::unit();
        };
        let stmts = blk.stmts;
        let tail = blk.tail;

        self.push_scope();
        let scope_frame_mark = self.frame_off;
        let mut diverged = false;
        for si in 0u32..stmts.len() {
            let sid = stmts.at(si);
            let Option::Some(st) = prog.file_arena(fidx).stmts.get(sid) else {
                continue;
            };
            match &st.kind {
                StmtKind::Empty
                | StmtKind::LocalItem(_)
                | StmtKind::GhostBlock(_)
                | StmtKind::GhostAssign { .. }
                | StmtKind::GhostExpr { .. }
                | StmtKind::Assert { .. } => {}
                StmtKind::Defer(db) => {
                    let top = self.defers.len() - 1usize;
                    self.defers.update(top, |ds| {
                        ds.push(*db);
                    });
                }
                StmtKind::Let { is_ghost, pat, ty, init, else_block } => {
                    if !*is_ghost {
                        let exp_ty: Option<u32> = match *ty {
                            Option::Some(tid) => Option::Some(resolve_type_ast(
                                prog,
                                &mut mod_st.wl.tys,
                                fidx,
                                tid,
                                self.self_ty,
                                &self.ty_subst,
                                &self.const_subst,
                            )),
                            Option::None => {
                                let mut hint: Option<u32> = Option::None;
                                if let Option::Some(p) = prog.file_arena(fidx).pats.get(*pat) {
                                    if let PatKind::Ident { name, .. } = &p.kind {
                                        let nm = mono_span_ident(prog.file_src(fidx), *name);
                                        hint = peek_let_hint(
                                            self,
                                            mod_st,
                                            prog,
                                            nm.as_str(),
                                            stmts,
                                            si,
                                            tail,
                                            expected_ty,
                                        );
                                    }
                                }
                                hint
                            }
                        };
                        // Special case: `let f = |...| -> R { ... };` — preserve exact closure return type
                        let mut fast_done = false;
                        if else_block.is_none() {
                            let init_is_cl = match prog.file_arena(fidx).exprs.get(*init) {
                                Option::Some(iex) => match &iex.kind { ExprKind::Closure { .. } => true, _ => false },
                                Option::None => false,
                            };
                            if init_is_cl {
                                if let Option::Some(p) = prog.file_arena(fidx).pats.get(*pat) {
                                    if let PatKind::Ident { name, subpat: Option::None, .. } = &p.kind {
                                        let nm = mono_span_ident(prog.file_src(fidx), *name);
                                        let empty_h: Vec<u32> = Vec::new();
                                        let (fv, cl_ret_ty) = lower_closure_to_fat(self, mod_st, prog, *init, &empty_h, Option::None);
                                        let home_slot = self.alloc_ty_slot(mod_st, prog, fv.ty);
                                        self.emit_copy_val_to_slot(mod_st, prog, fv, home_slot);
                                        self.bind_local_closure(nm, fv.ty, home_slot, cl_ret_ty);
                                        fast_done = true;
                                    }
                                }
                            }
                        }
                        // Fast zero-copy path for simple `let x: T = init;` with no else block
                        if !fast_done && else_block.is_none() {
                            if let Option::Some(et) = exp_ty {
                                if let Option::Some(p) = prog.file_arena(fidx).pats.get(*pat) {
                                    if let PatKind::Ident { name, subpat: Option::None, .. } = &p.kind {
                                        let nm = mono_span_ident(prog.file_src(fidx), *name);
                                        let home_slot = self.alloc_ty_slot(mod_st, prog, et);
                                        let tmp_mark = self.frame_off;
                                        let iv = lower_expr(self, mod_st, prog, *init, Option::Some(et), Option::Some(home_slot));
                                        if iv.is_never {
                                            diverged = true;
                                        } else {
                                            let cv = self.coerce_val(mod_st, prog, iv, et, Option::Some(home_slot));
                                            self.emit_copy_val_to_slot(mod_st, prog, cv, home_slot);
                                        }
                                        self.restore_temp_frame(tmp_mark);
                                        self.bind_local(nm, et, home_slot, false);
                                        fast_done = true;
                                    }
                                }
                            }
                        }
                        if !fast_done {
                            let before_init = self.frame_off;
                            let iv = lower_expr(self, mod_st, prog, *init, exp_ty, Option::None);
                            if iv.is_never {
                                diverged = true;
                            } else {
                                let cv = match exp_ty {
                                    Option::Some(et) => self.coerce_val(mod_st, prog, iv, et, Option::None),
                                    Option::None => iv,
                                };
                                let mut bound_direct = false;
                                if else_block.is_none() && !cv.is_ptr && !cv.is_lval && cv.slot >= before_init && cv.slot >= OUT_AREA {
                                    if let Option::Some(p) = prog.file_arena(fidx).pats.get(*pat) {
                                        if let PatKind::Ident { name, subpat: Option::None, .. } = &p.kind {
                                            let nm = mono_span_ident(prog.file_src(fidx), *name);
                                            if !nm.is_empty() && nm.as_str() != "_" {
                                                self.bind_local(nm, cv.ty, cv.slot, false);
                                                bound_direct = true;
                                            }
                                        }
                                    }
                                }
                                if !bound_direct {
                                    let mut fails: Vec<usize> = Vec::new();
                                    emit_pat_match(self, mod_st, prog, *pat, cv, 0u8, &mut fails);
                                    if let Option::Some(eb) = *else_block {
                                        let ok_ph = self.code.emit_b_ph();
                                        let fail_w = self.code.cur_word();
                                        for fi in 0usize..fails.len() {
                                            self.code.patch_b(fails[fi], fail_w);
                                        }
                                        let _ = self.lower_block(mod_st, prog, eb, Option::None, Option::None);
                                        let ok_w = self.code.cur_word();
                                        self.code.patch_b(ok_ph, ok_w);
                                    }
                                }
                            }
                        }
                    }
                }
                StmtKind::Assign { lhs, op, rhs } => {
                    let saved_f = self.frame_off;
                    lower_assign_stmt(self, mod_st, prog, *lhs, *op, *rhs);
                    self.restore_temp_frame(saved_f);
                }
                StmtKind::Expr { expr, .. } => {
                    let saved_f = self.frame_off;
                    let ev = lower_expr(self, mod_st, prog, *expr, Option::None, Option::None);
                    if ev.is_never {
                        diverged = true;
                    }
                    self.restore_temp_frame(saved_f);
                }
            }
            if diverged {
                break;
            }
        }

        let res: LoweredVal = if diverged {
            LoweredVal::never()
        } else {
            match tail {
                Option::Some(tid) => lower_expr(self, mod_st, prog, tid, expected_ty, dst_opt),
                Option::None => LoweredVal::unit(),
            }
        };

        // Run defers before popping scope
        if !res.is_never {
            self.emit_defers_for_top(mod_st, prog);
        }

        // Safely reclaim scope stack space if `res` is either unit/never, already in `dst_opt < scope_frame_mark`,
        // or copied out to a slot before popping!
        let can_reset = res.is_never
            || mod_st.wl.tys.size_of(prog, res.ty) == 0u32
            || (!res.is_ptr && res.slot < scope_frame_mark)
            || match dst_opt {
                Option::Some(d) => d < scope_frame_mark,
                Option::None => false,
            };
        if !res.is_never && can_reset {
            if let Option::Some(d) = dst_opt {
                if d < scope_frame_mark && mod_st.wl.tys.size_of(prog, res.ty) > 0u32 {
                    self.emit_copy_val_to_slot(mod_st, prog, res, d);
                    self.pop_scope_restore_frame();
                    return LoweredVal {
                        ty: res.ty,
                        slot: d,
                        is_lval: false,
                        is_ptr: false,
                        is_never: false,
                    };
                }
            }
            self.pop_scope_restore_frame();
            return res;
        }
        self.pop_scope_no_frame_reset();
        res
    }
}

fn lower_assign_stmt(
    ctx: &mut FnCtx,
    mod_st: &mut LowerModule,
    prog: &MonoProgram,
    lhs_id: ExprId,
    op: AssignOp,
    rhs_id: ExprId,
) with Alloc + div {
    let lhs_v = lower_expr(ctx, mod_st, prog, lhs_id, Option::None, Option::None);
    if lhs_v.is_never {
        return;
    }
    let lsz = mod_st.wl.tys.size_of(prog, lhs_v.ty);
    match op {
        AssignOp::Assign => {
            if !lhs_v.is_ptr {
                let rhs_v = lower_expr(ctx, mod_st, prog, rhs_id, Option::Some(lhs_v.ty), Option::Some(lhs_v.slot));
                if !rhs_v.is_never {
                    let cv = ctx.coerce_val(mod_st, prog, rhs_v, lhs_v.ty, Option::Some(lhs_v.slot));
                    ctx.emit_copy_val_to_slot(mod_st, prog, cv, lhs_v.slot);
                }
            } else {
                // Save lhs pointer in a fresh slot in case rhs clobbers regs
                let ptr_s = ctx.alloc_slot(8u32, 8u32);
                ctx.code.emit_load_off(W::W64, 9u32, 31u32, lhs_v.slot);
                ctx.code.emit_store_off(W::W64, 9u32, 31u32, ptr_s);
                let rhs_v = lower_expr(ctx, mod_st, prog, rhs_id, Option::Some(lhs_v.ty), Option::None);
                if !rhs_v.is_never {
                    let cv = ctx.coerce_val(mod_st, prog, rhs_v, lhs_v.ty, Option::None);
                    ctx.code.emit_load_off(W::W64, 13u32, 31u32, ptr_s);
                    ctx.emit_copy_val_to_ptr(mod_st, prog, cv, 13u32);
                }
            }
        }
        _ => {
            let bop = match op {
                AssignOp::AddAssign => BinOp::Add,
                AssignOp::SubAssign => BinOp::Sub,
                AssignOp::MulAssign => BinOp::Mul,
                AssignOp::DivAssign => BinOp::Div,
                AssignOp::RemAssign => BinOp::Rem,
                AssignOp::BitAndAssign => BinOp::BitAnd,
                AssignOp::BitOrAssign => BinOp::BitOr,
                AssignOp::BitXorAssign => BinOp::BitXor,
                AssignOp::ShlAssign => BinOp::Shl,
                AssignOp::ShrAssign => BinOp::Shr,
                AssignOp::Assign => BinOp::Add,
            };
            let rhs_exp = match bop {
                BinOp::Shl | BinOp::Shr => Option::Some(TY_U32),
                _ => Option::Some(lhs_v.ty),
            };
            let rhs_v = lower_expr(ctx, mod_st, prog, rhs_id, rhs_exp, Option::None);
            if rhs_v.is_never {
                return;
            }
            ctx.emit_load_scalar(mod_st, prog, rhs_v, 10u32);
            ctx.emit_load_scalar(mod_st, prog, lhs_v, 9u32);
            emit_scalar_binop(&mut ctx.code, &mod_st.wl.tys, lhs_v.ty, bop, 9u32, 9u32, 10u32);
            if lsz > 0u32 {
                let w = scalar_w_for_size(lsz);
                if lhs_v.is_ptr {
                    ctx.code.emit_load_off(W::W64, 16u32, 31u32, lhs_v.slot);
                    ctx.code.emit_store_off(w, 9u32, 16u32, 0u32);
                } else {
                    ctx.code.emit_store_off(w, 9u32, 31u32, lhs_v.slot);
                }
            }
        }
    }
}

/// Evaluates a condition expression (`bool`, `CondLet`, or `a && b` chains with `CondLet`),
/// appending uniform unconditional `b` mismatch branches to `fail_patches`.
fn emit_cond_false_jumps(
    ctx: &mut FnCtx,
    mod_st: &mut LowerModule,
    prog: &MonoProgram,
    cond_id: ExprId,
    fail_patches: &mut Vec<usize>,
) with Alloc + div {
    let fidx = ctx.file_idx;
    let Option::Some(ex) = prog.file_arena(fidx).exprs.get(cond_id) else {
        return;
    };
    match &ex.kind {
        ExprKind::CondLet { pat, scrutinee } => {
            let sv = lower_expr(ctx, mod_st, prog, *scrutinee, Option::None, Option::None);
            if sv.is_never {
                return;
            }
            emit_pat_match(ctx, mod_st, prog, *pat, sv, 0u8, fail_patches);
        }
        ExprKind::Binary { op: BinOp::And, lhs, rhs } => {
            emit_cond_false_jumps(ctx, mod_st, prog, *lhs, fail_patches);
            emit_cond_false_jumps(ctx, mod_st, prog, *rhs, fail_patches);
        }
        _ => {
            let cv = lower_expr(ctx, mod_st, prog, cond_id, Option::Some(TY_BOOL), Option::None);
            if cv.is_never {
                return;
            }
            ctx.emit_load_scalar(mod_st, prog, cv, 9u32);
            let ok_ph = ctx.code.emit_cbz_ph(W::W32, true, 9u32); // cbnz w9, ok
            fail_patches.push(ctx.code.emit_b_ph());
            let ok_w = ctx.code.cur_word();
            ctx.code.patch_cbz(ok_ph, W::W32, true, 9u32, ok_w);
        }
    }
}

// ---- Call, MethodCall, Closure Hint & Field Helpers -------------------------------------------------

/// Extracts closure parameter type hints and optional return type-param name from a callee `FnItem`
/// whose parameter `param_pos` (non-ghost, non-self index) has type `F` bounded by `FnOnce/FnMut/Fn(P0, ..) -> R`.
fn extract_closure_hints_from_fn(
    mod_st: &mut LowerModule,
    prog: &MonoProgram,
    callee_fidx: usize,
    f: &FnItem,
    param_pos: usize,
    callee_self_ty: Option<u32>,
    callee_ty_subst: &Vec<(String, u32)>,
    callee_const_subst: &Vec<(String, u64)>,
) -> (Vec<u32>, String, String, Option<u32>, Option<TypeId>) with Alloc + div {
    let csrc = prog.file_src(callee_fidx);
    let carena = prog.file_arena(callee_fidx);
    let mut param_hints: Vec<u32> = Vec::new();
    let mut f_param_name = String::new();
    let mut r_param_name = String::new();
    let mut ret_hint: Option<u32> = Option::None;
    let mut fs_ret_tid: Option<TypeId> = Option::None;

    // Locate the `param_pos`-th non-ghost value parameter
    let mut cur: usize = 0usize;
    let mut p_ty_id_opt: Option<TypeId> = Option::None;
    for pi in 0usize..f.params.params.len() {
        if f.params.params[pi].is_ghost {
            continue;
        }
        if cur == param_pos {
            p_ty_id_opt = Option::Some(f.params.params[pi].ty);
            break;
        }
        cur += 1usize;
    }
    let Option::Some(p_tid) = p_ty_id_opt else {
        return (param_hints, f_param_name, r_param_name, ret_hint, fs_ret_tid);
    };
    let Option::Some(p_ty) = carena.types.get(p_tid) else {
        return (param_hints, f_param_name, r_param_name, ret_hint, fs_ret_tid);
    };
    if let compiler::front::parse::TypeKind::Path { path, .. } = &p_ty.kind {
        if path.segs.len() == 1usize {
            f_param_name = mono_path_seg_str(csrc, path.segs[0usize].kind);
        }
    }
    if f_param_name.is_empty() {
        return (param_hints, f_param_name, r_param_name, ret_hint, fs_ret_tid);
    }

    // Find `GenericParamAst::Type { name == f_param_name, bounds }`
    for gi in 0usize..f.generics.len() {
        if let GenericParamAst::Type { name, bounds, .. } = &f.generics[gi] {
            if mono_span_ident(csrc, *name).as_str() == f_param_name.as_str() {
                for bi in 0usize..bounds.len() {
                    if let compiler::front::parse::BoundAst::Trait { fn_sugar: Option::Some(fs), .. } = &bounds[bi] {
                        for si in 0usize..fs.params.len() {
                            let pt = resolve_type_ast(
                                prog,
                                &mut mod_st.wl.tys,
                                callee_fidx,
                                fs.params[si],
                                callee_self_ty,
                                callee_ty_subst,
                                callee_const_subst,
                            );
                            param_hints.push(pt);
                        }
                        if let Option::Some(rtid) = fs.ret {
                            fs_ret_tid = Option::Some(rtid);
                            if let Option::Some(r_ast) = carena.types.get(rtid) {
                                if let compiler::front::parse::TypeKind::Path { path: rp, .. } = &r_ast.kind {
                                    if rp.segs.len() == 1usize {
                                        let rnm = mono_path_seg_str(csrc, rp.segs[0usize].kind);
                                        let mut is_gp = false;
                                        for gk in 0usize..f.generics.len() {
                                            if let GenericParamAst::Type { name: gn, .. } = &f.generics[gk] {
                                                if mono_span_ident(csrc, *gn).as_str() == rnm.as_str() {
                                                    is_gp = true;
                                                    break;
                                                }
                                            }
                                        }
                                        if is_gp {
                                            r_param_name = rnm;
                                        }
                                    }
                                }
                            }
                            if r_param_name.is_empty() {
                                if !MonoWorklist::type_ast_has_unbound_ty_param(prog, callee_fidx, rtid, &f.generics, 0u32) {
                                    ret_hint = Option::Some(resolve_type_ast(
                                        prog,
                                        &mut mod_st.wl.tys,
                                        callee_fidx,
                                        rtid,
                                        callee_self_ty,
                                        callee_ty_subst,
                                        callee_const_subst,
                                    ));
                                }
                            } else if let Option::Some(bound_r) = lookup_ty_subst(callee_ty_subst, r_param_name.as_str()) {
                                ret_hint = Option::Some(bound_r);
                            }
                        }
                        break;
                    }
                }
                break;
            }
        }
    }
    (param_hints, f_param_name, r_param_name, ret_hint, fs_ret_tid)
}

/// Resolves the return type of calling a local closure variable `var_name(args...)` inside the current function.
fn lookup_local_closure_ret_ty(
    ctx: &FnCtx,
    mod_st: &mut LowerModule,
    prog: &MonoProgram,
    var_name: &str,
    expected_ty: Option<u32>,
) -> u32 with Alloc + div {
    if let Option::Some(rt) = ctx.lookup_local_closure_ret(var_name) {
        return rt;
    }
    let fidx = ctx.file_idx;
    let src = prog.file_src(fidx);
    let arena = prog.file_arena(fidx);
    if let Option::Some(it) = arena.items.get(ctx.item_id) {
        let mut f_opt: Option<&FnItem> = Option::None;
        match ctx.impl_member_idx {
            Option::None => {
                if let ItemKind::Fn(f) = &it.kind {
                    f_opt = Option::Some(f);
                }
            }
            Option::Some(mi) => {
                if let ItemKind::Impl(imp) = &it.kind {
                    if mi < imp.members.len() {
                        if let ImplMemberKind::Fn(f) = &imp.members[mi].kind {
                            f_opt = Option::Some(f);
                        }
                    }
                }
            }
        }
        if let Option::Some(f) = f_opt {
            // Find parameter matching `var_name`
            let mut non_g: usize = 0usize;
            for pi in 0usize..f.params.params.len() {
                if f.params.params[pi].is_ghost {
                    continue;
                }
                if let Option::Some(p) = arena.pats.get(f.params.params[pi].pat) {
                    if let PatKind::Ident { name, .. } = &p.kind {
                        if mono_span_ident(src, *name).as_str() == var_name {
                            let (_, _, r_nm, r_hint, _) = extract_closure_hints_from_fn(
                                mod_st,
                                prog,
                                fidx,
                                f,
                                non_g,
                                ctx.self_ty,
                                &ctx.ty_subst,
                                &ctx.const_subst,
                            );
                            if let Option::Some(rh) = r_hint {
                                return rh;
                            }
                            if !r_nm.is_empty() {
                                if let Option::Some(rt) = lookup_ty_subst(&ctx.ty_subst, r_nm.as_str()) {
                                    return rt;
                                }
                            }
                        }
                    }
                }
                non_g += 1usize;
            }
        }
    }
    match expected_ty {
        Option::Some(et) => et,
        Option::None => TY_UNIT,
    }
}

fn has_any_closure_arg(arena: &AstArena, args: &Vec<ExprId>) -> bool {
    for i in 0usize..args.len() {
        if let Option::Some(ex) = arena.exprs.get(args[i]) {
            if let ExprKind::Closure { .. } = &ex.kind {
                return true;
            }
        }
    }
    false
}

/// Applies `deref_steps` auto-deref operations + `auto_ref` (`0=val, 1=&, 2=&mut`) to `recv_val`.
fn adapt_method_receiver(
    ctx: &mut FnCtx,
    mod_st: &mut LowerModule,
    prog: &MonoProgram,
    mut val: LoweredVal,
    deref_steps: u32,
    auto_ref: u8,
) -> LoweredVal with Alloc + div {
    let mut step: u32 = 0u32;
    while step < deref_steps
        decreases deref_steps - step
    {
        let mut next_val_opt: Option<LoweredVal> = Option::None;
        let cur_ty = val.ty;
        match mod_st.wl.tys.get(cur_ty) {
            MonoTy::Ref(inner) | MonoTy::MutRef(inner) => {
                next_val_opt = Option::Some(deref_val_once(ctx, val, *inner));
            }
            MonoTy::Array(elem, n) => {
                let sl_slot = ctx.alloc_slot(16u32, 8u32);
                ctx.emit_addr_of_val(val, 9u32);
                ctx.code.emit_store_off(W::W64, 9u32, 31u32, sl_slot);
                ctx.code.emit_mov_imm64_val(10u32, *n);
                ctx.code.emit_store_off(W::W64, 10u32, 31u32, sl_slot + 8u32);
                let elem_ty = *elem;
                next_val_opt = Option::Some(LoweredVal {
                    ty: mod_st.wl.tys.intern(MonoTy::Slice(elem_ty)),
                    slot: sl_slot,
                    is_lval: false,
                    is_ptr: false,
                    is_never: false,
                });
            }
            MonoTy::Struct { name, targs, .. } => {
                let sname = name.clone();
                let first_targ: u32 = if targs.len() > 0usize { targs[0usize] } else { TY_U8 };
                if sname.as_str() == "Vec" {
                    let sl_ty = mod_st.wl.tys.intern(MonoTy::Slice(first_targ));
                    let ref_v_ty = mod_st.wl.tys.intern(MonoTy::Ref(cur_ty));
                    let ps = ctx.alloc_slot(8u32, 8u32);
                    ctx.emit_addr_of_val(val, 9u32);
                    ctx.code.emit_store_off(W::W64, 9u32, 31u32, ps);
                    let rv = LoweredVal { ty: ref_v_ty, slot: ps, is_lval: false, is_ptr: false, is_never: false };
                    next_val_opt = Option::Some(ctx.coerce_val(mod_st, prog, rv, sl_ty, Option::None));
                } else if sname.as_str() == "String" {
                    let ref_s_ty = mod_st.wl.tys.intern(MonoTy::Ref(cur_ty));
                    let ps = ctx.alloc_slot(8u32, 8u32);
                    ctx.emit_addr_of_val(val, 9u32);
                    ctx.code.emit_store_off(W::W64, 9u32, 31u32, ps);
                    let rv = LoweredVal { ty: ref_s_ty, slot: ps, is_lval: false, is_ptr: false, is_never: false };
                    next_val_opt = Option::Some(ctx.coerce_val(mod_st, prog, rv, TY_STR, Option::None));
                } else if sname.as_str() == "Box" {
                    mod_st.wl.tys.ensure_layout(prog, cur_ty);
                    let mut ptr_off: u32 = 0u32;
                    for fi in 0usize..mod_st.wl.tys.layouts[cur_ty as usize].fields.len() {
                        if mod_st.wl.tys.layouts[cur_ty as usize].fields[fi].name.as_str() == "ptr" {
                            ptr_off = mod_st.wl.tys.layouts[cur_ty as usize].fields[fi].offset;
                        }
                    }
                    let ps = ctx.alloc_slot(8u32, 8u32);
                    ctx.emit_addr_of_val(val, 9u32);
                    ctx.code.emit_load_off(W::W64, 9u32, 9u32, ptr_off);
                    ctx.code.emit_store_off(W::W64, 9u32, 31u32, ps);
                    next_val_opt = Option::Some(LoweredVal {
                        ty: first_targ,
                        slot: ps,
                        is_lval: true,
                        is_ptr: true,
                        is_never: false,
                    });
                }
            }
            _ => {}
        }
        match next_val_opt {
            Option::Some(nv) => val = nv,
            Option::None => break,
        }
        step += 1u32;
    }

    if auto_ref == 0u8 || mod_st.wl.tys.is_fat_slice(val.ty) {
        return val;
    }
    let ref_ty = if auto_ref == 2u8 {
        mod_st.wl.tys.intern(MonoTy::MutRef(val.ty))
    } else {
        mod_st.wl.tys.intern(MonoTy::Ref(val.ty))
    };
    let ps = ctx.alloc_slot(8u32, 8u32);
    ctx.emit_addr_of_val(val, 9u32);
    ctx.code.emit_store_off(W::W64, 9u32, 31u32, ps);
    LoweredVal { ty: ref_ty, slot: ps, is_lval: false, is_ptr: false, is_never: false }
}

/// Checks if a single expression AST is small (`cost <= max_cost`) and safe to inline directly
/// (no `return`/`break`/`continue`/loops/`handle`/`?`/closures/mutations).
fn expr_inline_cost(arena: &AstArena, eid: ExprId, max_cost: u32) -> u32 with div {
    if max_cost == 0u32 {
        return 100u32;
    }
    let Option::Some(ex) = arena.exprs.get(eid) else {
        return 100u32;
    };
    match &ex.kind {
        ExprKind::Lit(_) | ExprKind::Path(_) => 1u32,
        ExprKind::Array(elems) => if elems.len() == 0usize { 1u32 } else { 100u32 },
        ExprKind::Cast { expr, .. } => 1u32 + expr_inline_cost(arena, *expr, max_cost - 1u32),
        ExprKind::Unary { op, operand } => match op {
            UnOp::RefMut => 100u32,
            _ => 1u32 + expr_inline_cost(arena, *operand, max_cost - 1u32),
        },
        ExprKind::Binary { lhs, rhs, .. } => {
            let c1 = expr_inline_cost(arena, *lhs, max_cost - 1u32);
            if c1 >= max_cost { return 100u32; }
            let c2 = expr_inline_cost(arena, *rhs, max_cost - c1);
            1u32 + c1 + c2
        }
        ExprKind::Field { base, .. } | ExprKind::TupleIndex { base, .. } => {
            1u32 + expr_inline_cost(arena, *base, max_cost - 1u32)
        }
        ExprKind::Index { base, index } => {
            let c1 = expr_inline_cost(arena, *base, max_cost - 1u32);
            if c1 >= max_cost { return 100u32; }
            let c2 = expr_inline_cost(arena, *index, max_cost - c1);
            2u32 + c1 + c2
        }
        ExprKind::Call { callee, args } => {
            let mut cost = 1u32 + expr_inline_cost(arena, *callee, max_cost - 1u32);
            for i in 0usize..args.len() {
                if args[i].is_ghost { continue; }
                if cost >= max_cost { return 100u32; }
                cost += expr_inline_cost(arena, args[i].expr, max_cost - cost);
            }
            cost
        }
        ExprKind::MethodCall { receiver, args, .. } => {
            let mut cost = 1u32 + expr_inline_cost(arena, *receiver, max_cost - 1u32);
            for i in 0usize..args.len() {
                if args[i].is_ghost { continue; }
                if cost >= max_cost { return 100u32; }
                cost += expr_inline_cost(arena, args[i].expr, max_cost - cost);
            }
            cost
        }
        ExprKind::StructLit { fields, base, .. } => {
            if base.is_some() { return 100u32; }
            let mut cost = 1u32;
            for i in 0usize..fields.len() {
                if let FieldInitAst::Field { is_ghost, value, .. } = &fields[i] {
                    if *is_ghost { continue; }
                    if cost >= max_cost { return 100u32; }
                    if let Option::Some(ve) = *value {
                        cost += expr_inline_cost(arena, ve, max_cost - cost);
                    } else {
                        cost += 1u32;
                    }
                }
            }
            cost
        }
        ExprKind::Tuple(args) => {
            let mut cost = 1u32;
            for i in 0usize..args.len() {
                if args[i].is_ghost { continue; }
                if cost >= max_cost { return 100u32; }
                cost += expr_inline_cost(arena, args[i].expr, max_cost - cost);
            }
            cost
        }
        ExprKind::Block(bid) => {
            let Option::Some(blk) = arena.blocks.get(*bid) else { return 100u32; };
            for si in 0u32..blk.stmts.len() {
                let Option::Some(st) = arena.stmts.get(blk.stmts.at(si)) else { return 100u32; };
                match &st.kind {
                    StmtKind::Empty
                    | StmtKind::LocalItem(_)
                    | StmtKind::GhostBlock(_)
                    | StmtKind::GhostAssign { .. }
                    | StmtKind::GhostExpr { .. }
                    | StmtKind::Assert { .. }
                    | StmtKind::Let { is_ghost: true, .. } => {}
                    _ => return 100u32,
                }
            }
            match blk.tail {
                Option::Some(te) => expr_inline_cost(arena, te, max_cost),
                Option::None => 1u32,
            }
        }
        ExprKind::If { cond, then_block, else_expr } => {
            let c0 = expr_inline_cost(arena, *cond, max_cost - 1u32);
            if c0 >= max_cost { return 100u32; }
            let Option::Some(tb) = arena.blocks.get(*then_block) else { return 100u32; };
            let mut tb_stmt_e: Option<ExprId> = Option::None;
            let mut tb_rt: u32 = 0u32;
            for si in 0u32..tb.stmts.len() {
                let Option::Some(st) = arena.stmts.get(tb.stmts.at(si)) else { return 100u32; };
                match &st.kind {
                    StmtKind::Empty
                    | StmtKind::LocalItem(_)
                    | StmtKind::GhostBlock(_)
                    | StmtKind::GhostAssign { .. }
                    | StmtKind::GhostExpr { .. }
                    | StmtKind::Assert { .. }
                    | StmtKind::Let { is_ghost: true, .. } => {}
                    StmtKind::Expr { expr, .. } => {
                        tb_rt += 1u32;
                        tb_stmt_e = Option::Some(*expr);
                    }
                    _ => return 100u32,
                }
            }
            let c1 = if tb_rt == 0u32 {
                match tb.tail {
                    Option::Some(te) => expr_inline_cost(arena, te, max_cost - c0),
                    Option::None => 1u32,
                }
            } else if tb_rt == 1u32 && tb.tail.is_none() {
                match tb_stmt_e {
                    Option::Some(se) => expr_inline_cost(arena, se, max_cost - c0),
                    Option::None => 1u32,
                }
            } else {
                return 100u32;
            };
            if c0 + c1 >= max_cost { return 100u32; }
            let c2 = match *else_expr {
                Option::Some(ee) => expr_inline_cost(arena, ee, max_cost - c0 - c1),
                Option::None => 1u32,
            };
            2u32 + c0 + c1 + c2
        }
        ExprKind::Match { scrutinee, arms } => {
            if arms.len() > 2u32 { return 100u32; }
            let mut cost = 2u32 + expr_inline_cost(arena, *scrutinee, max_cost - 1u32);
            for ai in 0u32..arms.len() {
                let Option::Some(MatchArm::Arm { guard, body: ArmBody::Expr(be), .. }) = arena.arms.get(arms.at(ai)) else {
                    return 100u32;
                };
                if guard.is_some() || cost >= max_cost { return 100u32; }
                cost += expr_inline_cost(arena, *be, max_cost - cost);
            }
            cost
        }
        _ => 100u32,
    }
}

/// Emits `dst_reg = ptr_reg + idx_reg * esz` (or `-` when `is_sub`) inline using shift when `esz` is pow2.
/// Keeping `dst_reg != ptr_reg` for `esz == 1` preserves `ptr_reg` & `idx_reg` so Pass 2a fuses `[ptr, idx]`.
fn emit_inline_ptr_offset(
    code: &mut CodeBuf,
    dst_reg: u32,
    ptr_reg: u32,
    idx_reg: u32,
    esz: u32,
    is_sub: bool,
) with Alloc {
    if esz == 0u32 {
        if dst_reg != ptr_reg {
            code.emit_mov_reg_val(W::W64, dst_reg, ptr_reg);
        }
        return;
    }
    if esz == 1u32 {
        let op = if is_sub { Bin::Sub } else { Bin::Add };
        code.push_res(encode_alu_reg(W::W64, op, false, dst_reg, ptr_reg, idx_reg), "inptr: add1");
        return;
    }
    let sh: u32 = if esz == 2u32 { 1u32 }
        else if esz == 4u32 { 2u32 }
        else if esz == 8u32 { 3u32 }
        else if esz == 16u32 { 4u32 }
        else if esz == 32u32 { 5u32 }
        else if esz == 64u32 { 6u32 }
        else { 0u32 };
    if sh > 0u32 {
        code.push_res(encode_lsl_imm(W::W64, 14u32, idx_reg, sh), "inptr: lsl");
        let op = if is_sub { Bin::Sub } else { Bin::Add };
        code.push_res(encode_alu_reg(W::W64, op, false, dst_reg, ptr_reg, 14u32), "inptr: addsh");
    } else {
        code.emit_mov_imm64_val(14u32, esz as u64);
        code.push_res(encode_madd_msub(W::W64, is_sub, dst_reg, idx_reg, 14u32, ptr_reg), "inptr: madd");
    }
}

/// Inlines hot `#[prim("...")]` operations directly into the caller (zero `bl`, zero stack frame).
fn try_inline_prim_call(
    ctx: &mut FnCtx,
    mod_st: &mut LowerModule,
    prog: &MonoProgram,
    inst_idx: usize,
    arg_vals: &[LoweredVal],
    dst_opt: Option<u32>,
) -> Option<LoweredVal> with Alloc + div {
    let rty = mod_st.wl.insts[inst_idx].ret_ty;
    let self_ty_opt = mod_st.wl.insts[inst_idx].self_ty;
    let cfidx = mod_st.wl.insts[inst_idx].file_idx;
    let mod_path = prog.file_mod_path(cfidx);
    // Inline `#[derive(Copy)]` and POD `#[derive(Clone)]` (`!has_drop`, `sz <= 64B`) directly as a bitwise load!
    if (mod_st.wl.insts[inst_idx].is_derived_copy || mod_st.wl.insts[inst_idx].is_derived_clone)
        && arg_vals.len() >= 1usize
    {
        let is_cp = mod_st.wl.insts[inst_idx].is_derived_copy;
        let st = match self_ty_opt { Option::Some(t) => t, Option::None => rty };
        mod_st.wl.tys.ensure_layout(prog, st);
        let sz = mod_st.wl.tys.layouts[st as usize].size;
        let has_drop = mod_st.wl.tys.layouts[st as usize].has_drop;
        if (is_cp || !has_drop) && sz <= 64u32 {
            if sz == 0u32 {
                return Option::Some(LoweredVal { ty: rty, slot: 0u32, is_lval: false, is_ptr: false, is_never: false });
            }
            let dst = match dst_opt { Option::Some(d) => d, Option::None => ctx.alloc_ty_slot(mod_st, prog, rty) };
            ctx.emit_load_scalar(mod_st, prog, arg_vals[0usize], 12u32);
            ctx.code.emit_memcpy_const(31u32, dst, 12u32, 0u32, sz);
            return Option::Some(LoweredVal { ty: rty, slot: dst, is_lval: false, is_ptr: false, is_never: false });
        }
        return Option::None;
    }
    if mod_st.wl.insts[inst_idx].prim_tag.is_empty() {
        // Also inline hot `lang::ptr` & `#[ext_op]` 1-instruction primitives
        let ciid = mod_st.wl.insts[inst_idx].item_id;
        let cmember = mod_st.wl.insts[inst_idx].impl_member_idx;
        let csrc = prog.file_src(cfidx);
        let carena = prog.file_arena(cfidx);
        let mut fn_name = String::new();
        let mut ex_a = ExtraFnAttrs { ext_op: String::new(), syscall: String::new() };
        if let Option::Some(cit) = carena.items.get(ciid) {
            match cmember {
                Option::None => {
                    ex_a = parse_extra_fn_attrs(csrc, carena, cit.meta.attrs);
                    if let ItemKind::Fn(f) = &cit.kind {
                        fn_name = mono_decl_ident(csrc, f.name);
                    }
                }
                Option::Some(mi) => {
                    if let ItemKind::Impl(imp) = &cit.kind {
                        if mi < imp.members.len() {
                            ex_a = parse_extra_fn_attrs(csrc, carena, imp.members[mi].meta.attrs);
                            if let ImplMemberKind::Fn(f) = &imp.members[mi].kind {
                                fn_name = mono_decl_ident(csrc, f.name);
                            }
                        }
                    }
                }
            }
        }
        if !ex_a.ext_op.is_empty() {
            let eo = ex_a.ext_op.as_str();
            if (eo == "ptr_as_ref_at_def" || eo == "ptr_sub_def") && arg_vals.len() >= 2usize {
                let t = match lookup_ty_subst(&mod_st.wl.insts[inst_idx].ty_subst, "T") {
                    Option::Some(x) => x,
                    Option::None => TY_U8,
                };
                let esz = mod_st.wl.tys.size_of(prog, t);
                let dst = match dst_opt { Option::Some(d) => d, Option::None => ctx.alloc_slot(8u32, 8u32) };
                ctx.emit_load_scalar(mod_st, prog, arg_vals[0usize], 12u32);
                if esz > 0u32 {
                    ctx.emit_load_scalar(mod_st, prog, arg_vals[1usize], 10u32);
                    emit_inline_ptr_offset(&mut ctx.code, 9u32, 12u32, 10u32, esz, eo == "ptr_sub_def");
                } else {
                    ctx.code.emit_mov_reg_val(W::W64, 9u32, 12u32);
                }
                ctx.emit_store_scalar_slot(mod_st, prog, rty, 9u32, dst);
                return Option::Some(LoweredVal { ty: rty, slot: dst, is_lval: false, is_ptr: false, is_never: false });
            }
            if eo == "size_of_def" || eo == "align_of_def" {
                let t = match lookup_ty_subst(&mod_st.wl.insts[inst_idx].ty_subst, "T") {
                    Option::Some(x) => x,
                    Option::None => TY_UNIT,
                };
                let v: u64 = if eo == "size_of_def" {
                    mod_st.wl.tys.size_of(prog, t) as u64
                } else {
                    mod_st.wl.tys.align_of(prog, t) as u64
                };
                let dst = match dst_opt { Option::Some(d) => d, Option::None => ctx.alloc_slot(8u32, 8u32) };
                ctx.code.emit_mov_imm64_val(9u32, v);
                ctx.emit_store_scalar_slot(mod_st, prog, TY_USIZE, 9u32, dst);
                return Option::Some(LoweredVal { ty: TY_USIZE, slot: dst, is_lval: false, is_ptr: false, is_never: false });
            }
            if eo == "str_as_ptr_def" && arg_vals.len() >= 1usize {
                let dst = match dst_opt { Option::Some(d) => d, Option::None => ctx.alloc_slot(8u32, 8u32) };
                let av = arg_vals[0usize];
                if mod_st.wl.tys.is_fat_slice(av.ty) {
                    if av.is_ptr {
                        ctx.code.emit_load_off(W::W64, 12u32, 31u32, av.slot);
                        ctx.code.emit_load_off(W::W64, 9u32, 12u32, 0u32);
                    } else {
                        ctx.code.emit_load_off(W::W64, 9u32, 31u32, av.slot);
                    }
                } else {
                    ctx.emit_load_scalar(mod_st, prog, av, 12u32);
                    ctx.code.emit_load_off(W::W64, 9u32, 12u32, 0u32);
                }
                ctx.emit_store_scalar_slot(mod_st, prog, rty, 9u32, dst);
                return Option::Some(LoweredVal { ty: rty, slot: dst, is_lval: false, is_ptr: false, is_never: false });
            }
            if eo == "clz64_def" && arg_vals.len() >= 1usize {
                let dst = match dst_opt { Option::Some(d) => d, Option::None => ctx.alloc_slot(8u32, 8u32) };
                ctx.emit_load_scalar(mod_st, prog, arg_vals[0usize], 9u32);
                ctx.code.push_res(encode_bit_data1(W::W64, true, 9u32, 9u32), "inclz64");
                ctx.emit_store_scalar_slot(mod_st, prog, rty, 9u32, dst);
                return Option::Some(LoweredVal { ty: rty, slot: dst, is_lval: false, is_ptr: false, is_never: false });
            }
            if eo == "rbit64_def" && arg_vals.len() >= 1usize {
                let dst = match dst_opt { Option::Some(d) => d, Option::None => ctx.alloc_slot(8u32, 8u32) };
                ctx.emit_load_scalar(mod_st, prog, arg_vals[0usize], 9u32);
                ctx.code.push_res(encode_bit_data1(W::W64, false, 9u32, 9u32), "inrbit64");
                ctx.emit_store_scalar_slot(mod_st, prog, rty, 9u32, dst);
                return Option::Some(LoweredVal { ty: rty, slot: dst, is_lval: false, is_ptr: false, is_never: false });
            }
            if (eo == "from_utf8_proved_def" || eo == "array_from_ref_def") && arg_vals.len() >= 1usize {
                let av = arg_vals[0usize];
                if dst_opt.is_none() {
                    return Option::Some(LoweredVal { ty: rty, slot: av.slot, is_lval: false, is_ptr: av.is_ptr, is_never: false });
                }
                let dst = match dst_opt { Option::Some(d) => d, Option::None => ctx.alloc_ty_slot(mod_st, prog, rty) };
                ctx.emit_copy_val_to_slot(mod_st, prog, av, dst);
                return Option::Some(LoweredVal { ty: rty, slot: dst, is_lval: false, is_ptr: false, is_never: false });
            }
            return Option::None;
        }
        if mod_path == "std::str" && fn_name.as_str() == "from_utf8_proved" && arg_vals.len() >= 1usize {
            let av = arg_vals[0usize];
            if dst_opt.is_none() {
                return Option::Some(LoweredVal { ty: rty, slot: av.slot, is_lval: false, is_ptr: av.is_ptr, is_never: false });
            }
            let dst = match dst_opt { Option::Some(d) => d, Option::None => ctx.alloc_slot(16u32, 8u32) };
            ctx.emit_copy_val_to_slot(mod_st, prog, av, dst);
            return Option::Some(LoweredVal { ty: rty, slot: dst, is_lval: false, is_ptr: false, is_never: false });
        }
        if mod_path == "lang::array" && fn_name.as_str() == "as_slice" && arg_vals.len() >= 1usize {
            let mut count: u64 = 0u64;
            if let Option::Some(st) = self_ty_opt {
                if let MonoTy::Array(_, n) = mod_st.wl.tys.get(st) {
                    count = *n;
                }
            }
            if let Option::Some(n) = lookup_const_subst(&mod_st.wl.insts[inst_idx].const_subst, "N") {
                count = n;
            }
            let dst = match dst_opt { Option::Some(d) => d, Option::None => ctx.alloc_slot(16u32, 8u32) };
            ctx.emit_load_scalar(mod_st, prog, arg_vals[0usize], 9u32);
            ctx.code.emit_mov_imm64_val(10u32, count);
            ctx.code.emit_store_off(W::W64, 9u32, 31u32, dst);
            ctx.code.emit_store_off(W::W64, 10u32, 31u32, dst + 8u32);
            return Option::Some(LoweredVal { ty: rty, slot: dst, is_lval: false, is_ptr: false, is_never: false });
        }
        if mod_path == "lang::ptr" {
            let fn_s = fn_name.as_str();
            if (fn_s == "cast" || fn_s == "cast_mut" || fn_s == "cast_const" || fn_s == "as_ref")
                && arg_vals.len() >= 1usize
            {
                if dst_opt.is_none() && !arg_vals[0usize].is_ptr {
                    return Option::Some(LoweredVal { ty: rty, slot: arg_vals[0usize].slot, is_lval: false, is_ptr: false, is_never: false });
                }
                let dst = match dst_opt { Option::Some(d) => d, Option::None => ctx.alloc_slot(8u32, 8u32) };
                ctx.emit_load_scalar(mod_st, prog, arg_vals[0usize], 9u32);
                ctx.emit_store_scalar_slot(mod_st, prog, rty, 9u32, dst);
                return Option::Some(LoweredVal { ty: rty, slot: dst, is_lval: false, is_ptr: false, is_never: false });
            }
            if fn_s == "add" && arg_vals.len() >= 2usize {
                let mut elem_ty: u32 = TY_U8;
                if let Option::Some(st) = self_ty_opt {
                    if let Option::Some(inner) = mod_st.wl.tys.deref_inner(st) {
                        elem_ty = inner;
                    }
                }
                if let Option::Some(t) = lookup_ty_subst(&mod_st.wl.insts[inst_idx].ty_subst, "T") {
                    elem_ty = t;
                }
                let esz = mod_st.wl.tys.size_of(prog, elem_ty);
                let dst = match dst_opt { Option::Some(d) => d, Option::None => ctx.alloc_slot(8u32, 8u32) };
                ctx.emit_load_scalar(mod_st, prog, arg_vals[0usize], 12u32);
                if esz > 0u32 {
                    ctx.emit_load_scalar(mod_st, prog, arg_vals[1usize], 10u32);
                    emit_inline_ptr_offset(&mut ctx.code, 9u32, 12u32, 10u32, esz, false);
                } else {
                    ctx.code.emit_mov_reg_val(W::W64, 9u32, 12u32);
                }
                ctx.emit_store_scalar_slot(mod_st, prog, rty, 9u32, dst);
                return Option::Some(LoweredVal { ty: rty, slot: dst, is_lval: false, is_ptr: false, is_never: false });
            }
            if fn_s == "write" && arg_vals.len() >= 2usize {
                let mut elem_ty: u32 = TY_U8;
                if let Option::Some(st) = self_ty_opt {
                    if let Option::Some(inner) = mod_st.wl.tys.deref_inner(st) {
                        elem_ty = inner;
                    }
                }
                let esz = mod_st.wl.tys.size_of(prog, elem_ty);
                if esz > 0u32 {
                    ctx.emit_load_scalar(mod_st, prog, arg_vals[0usize], 13u32);
                    ctx.emit_copy_val_to_ptr(mod_st, prog, arg_vals[1usize], 13u32);
                }
                return Option::Some(LoweredVal::unit());
            }
            if fn_s == "read" && arg_vals.len() >= 1usize {
                let mut elem_ty: u32 = TY_U8;
                if let Option::Some(st) = self_ty_opt {
                    if let Option::Some(inner) = mod_st.wl.tys.deref_inner(st) {
                        elem_ty = inner;
                    }
                }
                let esz = mod_st.wl.tys.size_of(prog, elem_ty);
                if esz == 0u32 {
                    return Option::Some(LoweredVal { ty: rty, slot: 0u32, is_lval: false, is_ptr: false, is_never: false });
                }
                let dst = match dst_opt { Option::Some(d) => d, Option::None => ctx.alloc_ty_slot(mod_st, prog, rty) };
                ctx.emit_load_scalar(mod_st, prog, arg_vals[0usize], 12u32);
                ctx.code.emit_memcpy_const(31u32, dst, 12u32, 0u32, esz);
                return Option::Some(LoweredVal { ty: rty, slot: dst, is_lval: false, is_ptr: false, is_never: false });
            }
            if fn_s == "null" || fn_s == "null_mut" {
                let dst = match dst_opt { Option::Some(d) => d, Option::None => ctx.alloc_slot(8u32, 8u32) };
                ctx.code.emit_mov_imm64_val(9u32, 0u64);
                ctx.emit_store_scalar_slot(mod_st, prog, rty, 9u32, dst);
                return Option::Some(LoweredVal { ty: rty, slot: dst, is_lval: false, is_ptr: false, is_never: false });
            }
            if fn_s == "dangling" || fn_s == "dangling_mut" {
                let t = match lookup_ty_subst(&mod_st.wl.insts[inst_idx].ty_subst, "T") {
                    Option::Some(x) => x,
                    Option::None => TY_U8,
                };
                let al = mod_st.wl.tys.align_of(prog, t);
                let align_v: u64 = if al > 0u32 { al as u64 } else { 1u64 };
                let dst = match dst_opt { Option::Some(d) => d, Option::None => ctx.alloc_slot(8u32, 8u32) };
                ctx.code.emit_mov_imm64_val(9u32, align_v);
                ctx.emit_store_scalar_slot(mod_st, prog, rty, 9u32, dst);
                return Option::Some(LoweredVal { ty: rty, slot: dst, is_lval: false, is_ptr: false, is_never: false });
            }
        }
        return Option::None;
    }
    let ptag = mod_st.wl.insts[inst_idx].prim_tag.clone();
    if ptag.as_str() == "unreachable" {
        ctx.code.push(0xd420_0020u32);
        return Option::Some(LoweredVal::never());
    }
    let (ty_p, op) = parse_prim_split(ptag.as_str());

    // 1. Token ops (`tok.slice_of` 2-arg = fat slice `{ptr, len}`; 3-arg = `with_mut_slice_raw`; others zero-sized no-ops)
    if ty_p.as_str() == "tok" {
        let n_params = mod_st.wl.insts[inst_idx].param_tys.len();
        if op.as_str() == "slice_of" {
            if n_params == 2usize && arg_vals.len() >= 2usize {
                let dst = match dst_opt { Option::Some(d) => d, Option::None => ctx.alloc_slot(16u32, 8u32) };
                ctx.emit_load_scalar(mod_st, prog, arg_vals[0usize], 9u32);
                ctx.emit_load_scalar(mod_st, prog, arg_vals[1usize], 10u32);
                ctx.code.emit_store_off(W::W64, 9u32, 31u32, dst);
                ctx.code.emit_store_off(W::W64, 10u32, 31u32, dst + 8u32);
                return Option::Some(LoweredVal { ty: rty, slot: dst, is_lval: false, is_ptr: false, is_never: false });
            }
            return Option::None;
        }
        if mod_st.wl.tys.size_of(prog, rty) == 0u32 {
            return Option::Some(LoweredVal::unit());
        }
        return Option::None;
    }

    // 2. `mem.size_of` / `mem.align_of`
    if ty_p.as_str() == "mem" {
        let mut t = TY_UNIT;
        if let Option::Some(x) = lookup_ty_subst(&mod_st.wl.insts[inst_idx].ty_subst, "T") {
            t = x;
        }
        if op.as_str() == "size_of" || op.as_str() == "align_of" {
            let v: u64 = if op.as_str() == "size_of" {
                mod_st.wl.tys.size_of(prog, t) as u64
            } else {
                mod_st.wl.tys.align_of(prog, t) as u64
            };
            let dst = match dst_opt { Option::Some(d) => d, Option::None => ctx.alloc_slot(8u32, 8u32) };
            ctx.code.emit_mov_imm64_val(9u32, v);
            ctx.emit_store_scalar_slot(mod_st, prog, TY_USIZE, 9u32, dst);
            return Option::Some(LoweredVal { ty: TY_USIZE, slot: dst, is_lval: false, is_ptr: false, is_never: false });
        }
        return Option::None;
    }

    // 3. `ptr.*` inline fast paths
    if ty_p.as_str() == "ptr" {
        let mut elem_ty: u32 = TY_U8;
        if let Option::Some(st) = self_ty_opt {
            if let Option::Some(inner) = mod_st.wl.tys.deref_inner(st) {
                elem_ty = inner;
            }
        }
        if let Option::Some(t) = lookup_ty_subst(&mod_st.wl.insts[inst_idx].ty_subst, "T") {
            elem_ty = t;
        }
        let esz = mod_st.wl.tys.size_of(prog, elem_ty);
        let eal = mod_st.wl.tys.align_of(prog, elem_ty);

        if (op.as_str() == "cast" || op.as_str() == "cast_const" || op.as_str() == "cast_mut" || op.as_str() == "addr")
            && arg_vals.len() >= 1usize
        {
            if dst_opt.is_none() && !arg_vals[0usize].is_ptr {
                return Option::Some(LoweredVal {
                    ty: rty,
                    slot: arg_vals[0usize].slot,
                    is_lval: false,
                    is_ptr: false,
                    is_never: false,
                });
            }
            let dst = match dst_opt { Option::Some(d) => d, Option::None => ctx.alloc_slot(8u32, 8u32) };
            ctx.emit_load_scalar(mod_st, prog, arg_vals[0usize], 9u32);
            ctx.emit_store_scalar_slot(mod_st, prog, rty, 9u32, dst);
            return Option::Some(LoweredVal { ty: rty, slot: dst, is_lval: false, is_ptr: false, is_never: false });
        }
        if op.as_str() == "is_null" && arg_vals.len() >= 1usize {
            let dst = match dst_opt { Option::Some(d) => d, Option::None => ctx.alloc_slot(1u32, 1u32) };
            ctx.emit_load_scalar(mod_st, prog, arg_vals[0usize], 9u32);
            ctx.code.emit_cmp_imm(W::W64, 9u32, 0u32);
            ctx.code.emit_cset(9u32, A64CondX::Eq);
            ctx.emit_store_scalar_slot(mod_st, prog, TY_BOOL, 9u32, dst);
            return Option::Some(LoweredVal { ty: TY_BOOL, slot: dst, is_lval: false, is_ptr: false, is_never: false });
        }
        if op.as_str() == "dangling" || op.as_str() == "dangling_mut" {
            let dst = match dst_opt { Option::Some(d) => d, Option::None => ctx.alloc_slot(8u32, 8u32) };
            let align_v: u64 = if eal > 0u32 { eal as u64 } else { 1u64 };
            ctx.code.emit_mov_imm64_val(9u32, align_v);
            ctx.emit_store_scalar_slot(mod_st, prog, rty, 9u32, dst);
            return Option::Some(LoweredVal { ty: rty, slot: dst, is_lval: false, is_ptr: false, is_never: false });
        }
        if (op.as_str() == "add" || op.as_str() == "sub" || op.as_str() == "as_ref_at" || op.as_str() == "as_mut_at")
            && arg_vals.len() >= 2usize
        {
            let dst = match dst_opt { Option::Some(d) => d, Option::None => ctx.alloc_slot(8u32, 8u32) };
            ctx.emit_load_scalar(mod_st, prog, arg_vals[0usize], 12u32);
            if esz > 0u32 {
                ctx.emit_load_scalar(mod_st, prog, arg_vals[1usize], 10u32);
                emit_inline_ptr_offset(&mut ctx.code, 9u32, 12u32, 10u32, esz, op.as_str() == "sub");
            } else {
                ctx.code.emit_mov_reg_val(W::W64, 9u32, 12u32);
            }
            ctx.emit_store_scalar_slot(mod_st, prog, rty, 9u32, dst);
            return Option::Some(LoweredVal { ty: rty, slot: dst, is_lval: false, is_ptr: false, is_never: false });
        }
        if (op.as_str() == "read" || op.as_str() == "load") && arg_vals.len() >= 1usize {
            if esz == 0u32 {
                return Option::Some(LoweredVal { ty: rty, slot: 0u32, is_lval: false, is_ptr: false, is_never: false });
            }
            let dst = match dst_opt { Option::Some(d) => d, Option::None => ctx.alloc_ty_slot(mod_st, prog, rty) };
            ctx.emit_load_scalar(mod_st, prog, arg_vals[0usize], 12u32);
            ctx.code.emit_memcpy_const(31u32, dst, 12u32, 0u32, esz);
            return Option::Some(LoweredVal { ty: rty, slot: dst, is_lval: false, is_ptr: false, is_never: false });
        }
        if (op.as_str() == "read_at" || op.as_str() == "take_at") && arg_vals.len() >= 2usize {
            if esz == 0u32 {
                return Option::Some(LoweredVal { ty: rty, slot: 0u32, is_lval: false, is_ptr: false, is_never: false });
            }
            let dst = match dst_opt { Option::Some(d) => d, Option::None => ctx.alloc_ty_slot(mod_st, prog, rty) };
            ctx.emit_load_scalar(mod_st, prog, arg_vals[0usize], 13u32);
            ctx.emit_load_scalar(mod_st, prog, arg_vals[1usize], 10u32);
            emit_inline_ptr_offset(&mut ctx.code, 12u32, 13u32, 10u32, esz, false);
            ctx.code.emit_memcpy_const(31u32, dst, 12u32, 0u32, esz);
            return Option::Some(LoweredVal { ty: rty, slot: dst, is_lval: false, is_ptr: false, is_never: false });
        }
        if (op.as_str() == "write" || op.as_str() == "store") && arg_vals.len() >= 2usize {
            if esz > 0u32 {
                ctx.emit_load_scalar(mod_st, prog, arg_vals[0usize], 13u32);
                ctx.emit_copy_val_to_ptr(mod_st, prog, arg_vals[1usize], 13u32);
            }
            return Option::Some(LoweredVal::unit());
        }
        if op.as_str() == "write_at" && arg_vals.len() >= 3usize {
            if esz > 0u32 {
                ctx.emit_load_scalar(mod_st, prog, arg_vals[0usize], 12u32);
                ctx.emit_load_scalar(mod_st, prog, arg_vals[1usize], 10u32);
                emit_inline_ptr_offset(&mut ctx.code, 13u32, 12u32, 10u32, esz, false);
                ctx.emit_copy_val_to_ptr(mod_st, prog, arg_vals[2usize], 13u32);
            }
            return Option::Some(LoweredVal::unit());
        }
        return Option::None;
    }

    // 4. `slice.*` / `str.*` inline fast paths
    if (ty_p.as_str() == "slice" || ty_p.as_str() == "str") && arg_vals.len() >= 1usize {
        if op.as_str() == "len" || op.as_str() == "as_ptr" || op.as_str() == "as_mut_ptr" {
            let field_off: u32 = if op.as_str() == "len" { 8u32 } else { 0u32 };
            let dst = match dst_opt { Option::Some(d) => d, Option::None => ctx.alloc_slot(8u32, 8u32) };
            let av = arg_vals[0usize];
            if mod_st.wl.tys.is_fat_slice(av.ty) {
                if av.is_ptr {
                    ctx.code.emit_load_off(W::W64, 12u32, 31u32, av.slot);
                    ctx.code.emit_load_off(W::W64, 9u32, 12u32, field_off);
                } else {
                    ctx.code.emit_load_off(W::W64, 9u32, 31u32, av.slot + field_off);
                }
            } else {
                ctx.emit_load_scalar(mod_st, prog, av, 12u32);
                ctx.code.emit_load_off(W::W64, 9u32, 12u32, field_off);
            }
            ctx.emit_store_scalar_slot(mod_st, prog, rty, 9u32, dst);
            return Option::Some(LoweredVal { ty: rty, slot: dst, is_lval: false, is_ptr: false, is_never: false });
        }
        if ty_p.as_str() == "str" && op.as_str() == "as_bytes" {
            let av = arg_vals[0usize];
            if mod_st.wl.tys.is_fat_slice(av.ty) && dst_opt.is_none() {
                return Option::Some(LoweredVal { ty: rty, slot: av.slot, is_lval: false, is_ptr: av.is_ptr, is_never: false });
            }
            let dst = match dst_opt { Option::Some(d) => d, Option::None => ctx.alloc_slot(16u32, 8u32) };
            if mod_st.wl.tys.is_fat_slice(av.ty) {
                ctx.emit_copy_val_to_slot(mod_st, prog, av, dst);
            } else {
                ctx.emit_load_scalar(mod_st, prog, av, 12u32);
                ctx.code.emit_memcpy_const(31u32, dst, 12u32, 0u32, 16u32);
            }
            return Option::Some(LoweredVal { ty: rty, slot: dst, is_lval: false, is_ptr: false, is_never: false });
        }
        if ty_p.as_str() == "slice" && op.as_str() == "from_raw_parts" && arg_vals.len() >= 2usize {
            let dst = match dst_opt { Option::Some(d) => d, Option::None => ctx.alloc_slot(16u32, 8u32) };
            ctx.emit_load_scalar(mod_st, prog, arg_vals[0usize], 9u32);
            ctx.emit_load_scalar(mod_st, prog, arg_vals[1usize], 10u32);
            ctx.code.emit_store_off(W::W64, 9u32, 31u32, dst);
            ctx.code.emit_store_off(W::W64, 10u32, 31u32, dst + 8u32);
            return Option::Some(LoweredVal { ty: rty, slot: dst, is_lval: false, is_ptr: false, is_never: false });
        }
        if ty_p.as_str() == "slice" && (op.as_str() == "index_chk" || op.as_str() == "get_unchecked") && arg_vals.len() >= 2usize {
            let elem_ty = match self_ty_opt {
                Option::Some(st) => match mod_st.wl.tys.get(st) {
                    MonoTy::Slice(e) | MonoTy::MutSlice(e) => *e,
                    _ => match lookup_ty_subst(&mod_st.wl.insts[inst_idx].ty_subst, "T") {
                        Option::Some(e) => e,
                        Option::None => TY_U8,
                    },
                },
                Option::None => match lookup_ty_subst(&mod_st.wl.insts[inst_idx].ty_subst, "T") {
                    Option::Some(e) => e,
                    Option::None => TY_U8,
                },
            };
            let esz = mod_st.wl.tys.size_of(prog, elem_ty);
            let dst = match dst_opt { Option::Some(d) => d, Option::None => ctx.alloc_slot(8u32, 8u32) };
            let av = arg_vals[0usize];
            if mod_st.wl.tys.is_fat_slice(av.ty) {
                if av.is_ptr {
                    ctx.code.emit_load_off(W::W64, 12u32, 31u32, av.slot);
                    ctx.code.emit_load_off(W::W64, 9u32, 12u32, 0u32);
                } else {
                    ctx.code.emit_load_off(W::W64, 9u32, 31u32, av.slot);
                }
            } else {
                ctx.emit_load_scalar(mod_st, prog, av, 12u32);
                ctx.code.emit_load_off(W::W64, 9u32, 12u32, 0u32);
            }
            if esz > 0u32 {
                ctx.emit_load_scalar(mod_st, prog, arg_vals[1usize], 10u32);
                emit_inline_ptr_offset(&mut ctx.code, 11u32, 9u32, 10u32, esz, false);
                ctx.emit_store_scalar_slot(mod_st, prog, rty, 11u32, dst);
            } else {
                ctx.emit_store_scalar_slot(mod_st, prog, rty, 9u32, dst);
            }
            return Option::Some(LoweredVal { ty: rty, slot: dst, is_lval: false, is_ptr: false, is_never: false });
        }
        return Option::None;
    }

    // 4b. `array.*` inline fast paths (`len`, `index_chk`)
    if ty_p.as_str() == "array" {
        let mut elem_ty: u32 = TY_U8;
        let mut count: u64 = 0u64;
        if let Option::Some(st) = self_ty_opt {
            if let MonoTy::Array(e, n) = mod_st.wl.tys.get(st) {
                elem_ty = *e;
                count = *n;
            }
        }
        if let Option::Some(t) = lookup_ty_subst(&mod_st.wl.insts[inst_idx].ty_subst, "T") {
            elem_ty = t;
        }
        if let Option::Some(n) = lookup_const_subst(&mod_st.wl.insts[inst_idx].const_subst, "N") {
            count = n;
        }
        if op.as_str() == "len" {
            let dst = match dst_opt { Option::Some(d) => d, Option::None => ctx.alloc_slot(8u32, 8u32) };
            ctx.code.emit_mov_imm64_val(9u32, count);
            ctx.emit_store_scalar_slot(mod_st, prog, TY_USIZE, 9u32, dst);
            return Option::Some(LoweredVal { ty: TY_USIZE, slot: dst, is_lval: false, is_ptr: false, is_never: false });
        }
        if op.as_str() == "index_chk" && arg_vals.len() >= 2usize {
            let esz = mod_st.wl.tys.size_of(prog, elem_ty);
            let dst = match dst_opt { Option::Some(d) => d, Option::None => ctx.alloc_slot(8u32, 8u32) };
            ctx.emit_load_scalar(mod_st, prog, arg_vals[0usize], 9u32);
            if esz > 0u32 {
                ctx.emit_load_scalar(mod_st, prog, arg_vals[1usize], 10u32);
                emit_inline_ptr_offset(&mut ctx.code, 11u32, 9u32, 10u32, esz, false);
                ctx.emit_store_scalar_slot(mod_st, prog, rty, 11u32, dst);
            } else {
                ctx.emit_store_scalar_slot(mod_st, prog, rty, 9u32, dst);
            }
            return Option::Some(LoweredVal { ty: rty, slot: dst, is_lval: false, is_ptr: false, is_never: false });
        }
        return Option::None;
    }

    // 5. `int.*` inline fast paths (casts, arithmetic, shifts, bitops, comparisons)
    if let Option::Some(ity) = prim_prefix_to_ty(ty_p.as_str()) {
        let os = op.as_str();
        if (os == "widen"
            || os == "narrow"
            || os == "truncate"
            || os == "cast_signed"
            || os == "cast_unsigned"
            || os == "wrap_to_u8"
            || os == "wrap_to_u32"
            || os == "wrap_to_u64")
            && arg_vals.len() >= 1usize
        {
            let src_ty = if mod_st.wl.insts[inst_idx].param_tys.len() > 0usize {
                mod_st.wl.insts[inst_idx].param_tys[0usize]
            } else {
                ity
            };
            let dst = match dst_opt { Option::Some(d) => d, Option::None => ctx.alloc_ty_slot(mod_st, prog, rty) };
            ctx.emit_load_scalar(mod_st, prog, arg_vals[0usize], 9u32);
            emit_scalar_cast(&mut ctx.code, &mod_st.wl.tys, src_ty, rty, 9u32);
            ctx.emit_store_scalar_slot(mod_st, prog, rty, 9u32, dst);
            return Option::Some(LoweredVal { ty: rty, slot: dst, is_lval: false, is_ptr: false, is_never: false });
        }
        if (os == "wrapping_neg" || os == "neg_chk" || os == "bitnot" || os == "not") && arg_vals.len() >= 1usize {
            let dst = match dst_opt { Option::Some(d) => d, Option::None => ctx.alloc_ty_slot(mod_st, prog, rty) };
            ctx.emit_load_scalar(mod_st, prog, arg_vals[0usize], 9u32);
            if os == "not" {
                ctx.code.emit_cmp_imm(W::W32, 9u32, 0u32);
                ctx.code.emit_cset(9u32, A64CondX::Eq);
            } else if os == "bitnot" {
                let w = alu_w_for_ty(&mod_st.wl.tys, ity);
                ctx.code.push_res(encode_movn(w, 10u32, 0u16, 0u32), "inbitnot: movn");
                ctx.code.push_res(encode_alu_reg(w, Bin::Xor, false, 9u32, 9u32, 10u32), "inbitnot: eor");
                emit_norm_scalar(&mut ctx.code, &mod_st.wl.tys, ity, 9u32);
            } else {
                let w = alu_w_for_ty(&mod_st.wl.tys, ity);
                ctx.code.push_res(encode_alu_reg(w, Bin::Sub, false, 9u32, 31u32, 9u32), "inneg: sub");
                emit_norm_scalar(&mut ctx.code, &mod_st.wl.tys, ity, 9u32);
            }
            ctx.emit_store_scalar_slot(mod_st, prog, rty, 9u32, dst);
            return Option::Some(LoweredVal { ty: rty, slot: dst, is_lval: false, is_ptr: false, is_never: false });
        }
        if arg_vals.len() >= 2usize {
            let bop_opt: Option<BinOp> = if os == "wrapping_add" || os == "add_chk" {
                Option::Some(BinOp::Add)
            } else if os == "wrapping_sub" || os == "sub_chk" {
                Option::Some(BinOp::Sub)
            } else if os == "wrapping_mul" || os == "mul_chk" {
                Option::Some(BinOp::Mul)
            } else if os == "wrapping_shl" || os == "shl_chk" {
                Option::Some(BinOp::Shl)
            } else if os == "wrapping_shr" || os == "shr_chk" {
                Option::Some(BinOp::Shr)
            } else if os == "bitand" {
                Option::Some(BinOp::BitAnd)
            } else if os == "bitor" {
                Option::Some(BinOp::BitOr)
            } else if os == "bitxor" {
                Option::Some(BinOp::BitXor)
            } else if os == "eq" {
                Option::Some(BinOp::Eq)
            } else if os == "ne" {
                Option::Some(BinOp::Ne)
            } else if os == "lt" {
                Option::Some(BinOp::Lt)
            } else if os == "le" {
                Option::Some(BinOp::Le)
            } else {
                Option::None
            };
            if let Option::Some(bop) = bop_opt {
                let dst = match dst_opt { Option::Some(d) => d, Option::None => ctx.alloc_ty_slot(mod_st, prog, rty) };
                ctx.emit_load_scalar(mod_st, prog, arg_vals[1usize], 10u32);
                ctx.emit_load_scalar(mod_st, prog, arg_vals[0usize], 9u32);
                emit_scalar_binop(&mut ctx.code, &mod_st.wl.tys, ity, bop, 9u32, 9u32, 10u32);
                ctx.emit_store_scalar_slot(mod_st, prog, rty, 9u32, dst);
                return Option::Some(LoweredVal { ty: rty, slot: dst, is_lval: false, is_ptr: false, is_never: false });
            }
        }
    }

    Option::None
}

/// Attempts to inline a small, non-recursive, single-expression function/method directly into `ctx`.
fn try_inline_small_fn(
    ctx: &mut FnCtx,
    mod_st: &mut LowerModule,
    prog: &MonoProgram,
    inst_idx: usize,
    arg_vals: &[LoweredVal],
    dst_opt: Option<u32>,
) -> Option<LoweredVal> with Alloc + div {
    if ctx.inline_depth >= 5u32 {
        return Option::None;
    }
    if !mod_st.wl.insts[inst_idx].prim_tag.is_empty()
        || !mod_st.wl.insts[inst_idx].ffi_tag.is_empty()
        || mod_st.wl.insts[inst_idx].is_derived_eq
        || mod_st.wl.insts[inst_idx].is_derived_clone
        || mod_st.wl.insts[inst_idx].is_derived_copy
        || mod_st.wl.insts[inst_idx].is_derived_hash
        || mod_st.wl.insts[inst_idx].is_derived_ord
        || mod_st.wl.insts[inst_idx].is_derived_default
    {
        return Option::None;
    }
    let cfidx = mod_st.wl.insts[inst_idx].file_idx;
    let ciid = mod_st.wl.insts[inst_idx].item_id;
    let cmember = mod_st.wl.insts[inst_idx].impl_member_idx;
    // Prevent direct self-recursion
    if cfidx == ctx.file_idx && ciid.raw == ctx.item_id.raw && cmember == ctx.impl_member_idx {
        return Option::None;
    }
    let cmod = prog.file_mod_path(cfidx);
    if cmod == "lang::ptr" || cmod == "lang::array" || cmod == "lang::slice" || cmod == "lang::tok" {
        return Option::None;
    }

    let csrc = prog.file_src(cfidx);
    let carena = prog.file_arena(cfidx);
    let Option::Some(cit) = carena.items.get(ciid) else {
        return Option::None;
    };
    let f_opt: Option<&FnItem> = match cmember {
        Option::None => match &cit.kind { ItemKind::Fn(f) => Option::Some(f), _ => Option::None },
        Option::Some(mi) => match &cit.kind {
            ItemKind::Impl(imp) => {
                if mi < imp.members.len() {
                    match &imp.members[mi].kind { ImplMemberKind::Fn(f) => Option::Some(f), _ => Option::None }
                } else {
                    Option::None
                }
            }
            _ => Option::None,
        },
    };
    let Option::Some(f) = f_opt else {
        return Option::None;
    };
    let cfn_name = mono_decl_ident(csrc, f.name);
    if (cmod == "lang::option" && (cfn_name.as_str() == "take" || cfn_name.as_str() == "replace"))
        || (cmod == "std::ptr" && (cfn_name.as_str() == "move_nonoverlapping" || cfn_name.as_str() == "copy_nonoverlapping"))
        || (cmod == "std::str" && cfn_name.as_str() == "from_utf8_proved")
    {
        return Option::None;
    }
    // Skip `#[ext_op]` / `#[syscall]` functions
    let attrs_rng = match cmember {
        Option::None => cit.meta.attrs,
        Option::Some(mi) => match &cit.kind {
            ItemKind::Impl(imp) => imp.members[mi].meta.attrs,
            _ => cit.meta.attrs,
        },
    };
    let ex_a = parse_extra_fn_attrs(csrc, carena, attrs_rng);
    if !ex_a.ext_op.is_empty() || !ex_a.syscall.is_empty() {
        return Option::None;
    }
    let Option::Some(body_bid) = f.body else {
        return Option::None;
    };
    let Option::Some(blk) = carena.blocks.get(body_bid) else {
        return Option::None;
    };
    // Skip ghost statements; accept:
    //  (a) 0 runtime stmts + tail (cost <= 16 / 13 / 7),
    //  (b) 1 unit `StmtKind::Expr` with no tail,
    //  (c) 1..=2 tiny `StmtKind::Let` (simple ident/wild) + tail (`np <= 3, rsz <= 8, cost <= 18, depth < 4`), OR
    //  (d) 2..=3 tiny `Expr`/`Assign` stmts with unit return, <= 2 scalar (<=8B) params, cost <= 22, depth < 2!
    let mut single_stmt_expr: Option<ExprId> = Option::None;
    let mut rt_stmt_cnt: u32 = 0u32;
    let mut stmt_cost_sum: u32 = 0u32;
    let mut has_assign_stmt = false;
    let mut has_let_stmt = false;
    for si in 0u32..blk.stmts.len() {
        let Option::Some(st) = carena.stmts.get(blk.stmts.at(si)) else {
            return Option::None;
        };
        match &st.kind {
            StmtKind::Empty
            | StmtKind::LocalItem(_)
            | StmtKind::GhostBlock(_)
            | StmtKind::GhostAssign { .. }
            | StmtKind::GhostExpr { .. }
            | StmtKind::Assert { .. } => {}
            StmtKind::Let { is_ghost: true, .. } => {}
            StmtKind::Let { is_ghost: false, pat, init, else_block, .. } => {
                if else_block.is_some() {
                    return Option::None;
                }
                let Option::Some(lpn) = carena.pats.get(*pat) else {
                    return Option::None;
                };
                match &lpn.kind {
                    PatKind::Wild | PatKind::Ident { subpat: Option::None, .. } => {}
                    _ => return Option::None,
                }
                rt_stmt_cnt += 1u32;
                has_let_stmt = true;
                if rt_stmt_cnt > 2u32 {
                    return Option::None;
                }
                stmt_cost_sum += 1u32 + expr_inline_cost(carena, *init, 14u32);
                if stmt_cost_sum > 16u32 {
                    return Option::None;
                }
            }
            StmtKind::Expr { expr, .. } => {
                rt_stmt_cnt += 1u32;
                if rt_stmt_cnt == 1u32 {
                    single_stmt_expr = Option::Some(*expr);
                }
                if rt_stmt_cnt > 3u32 {
                    return Option::None;
                }
                stmt_cost_sum += expr_inline_cost(carena, *expr, 24u32);
                if stmt_cost_sum > 22u32 {
                    return Option::None;
                }
            }
            StmtKind::Assign { lhs, rhs, .. } => {
                rt_stmt_cnt += 1u32;
                has_assign_stmt = true;
                if rt_stmt_cnt > 3u32 {
                    return Option::None;
                }
                stmt_cost_sum += 1u32 + expr_inline_cost(carena, *lhs, 12u32) + expr_inline_cost(carena, *rhs, 12u32);
                if stmt_cost_sum > 22u32 {
                    return Option::None;
                }
            }
            _ => return Option::None,
        }
    }
    let mut use_unit_block_inline = false;
    let tail_eid: ExprId = if rt_stmt_cnt == 0u32 {
        match blk.tail {
            Option::Some(e) => e,
            Option::None => return Option::None,
        }
    } else if has_let_stmt
        && !has_assign_stmt
        && rt_stmt_cnt <= 2u32
        && ctx.inline_depth < 4u32
        && mod_st.wl.insts[inst_idx].param_tys.len() <= 3usize
        && mod_st.wl.tys.size_of(prog, mod_st.wl.insts[inst_idx].ret_ty) <= 8u32
    {
        match blk.tail {
            Option::Some(te) => {
                let tc = expr_inline_cost(carena, te, 18u32);
                if stmt_cost_sum + tc > 18u32 {
                    return Option::None;
                }
                use_unit_block_inline = true;
                te
            }
            Option::None => return Option::None,
        }
    } else if rt_stmt_cnt == 1u32 && !has_assign_stmt && !has_let_stmt && blk.tail.is_none() && mod_st.wl.tys.size_of(prog, mod_st.wl.insts[inst_idx].ret_ty) == 0u32 {
        match single_stmt_expr {
            Option::Some(e) => e,
            Option::None => return Option::None,
        }
    } else if rt_stmt_cnt >= 1u32
        && rt_stmt_cnt <= 3u32
        && !has_let_stmt
        && blk.tail.is_none()
        && ctx.inline_depth < 2u32
        && mod_st.wl.tys.size_of(prog, mod_st.wl.insts[inst_idx].ret_ty) == 0u32
        && mod_st.wl.insts[inst_idx].param_tys.len() <= 2usize
        && stmt_cost_sum <= 22u32
    {
        let mut all_small_p = true;
        for pi in 0usize..mod_st.wl.insts[inst_idx].param_tys.len() {
            if mod_st.wl.tys.size_of(prog, mod_st.wl.insts[inst_idx].param_tys[pi]) > 8u32 {
                all_small_p = false;
                break;
            }
        }
        if !all_small_p {
            return Option::None;
        }
        use_unit_block_inline = true;
        match single_stmt_expr {
            Option::Some(e) => e,
            Option::None => ExprId { raw: 0u32 },
        }
    } else {
        return Option::None;
    };
    if !use_unit_block_inline {
        let np_i = mod_st.wl.insts[inst_idx].param_tys.len();
        let rsz_i = mod_st.wl.tys.size_of(prog, mod_st.wl.insts[inst_idx].ret_ty);
        let max_inline_cost: u32 = if np_i <= 2usize && rsz_i <= 16u32 {
            16u32
        } else if np_i <= 4usize && rsz_i <= 16u32 {
            13u32
        } else {
            7u32
        };
        if expr_inline_cost(carena, tail_eid, max_inline_cost + 2u32) > max_inline_cost {
            return Option::None;
        }
    }

    // Collect simple parameter names (`self` + `PatKind::Ident`/`PatKind::Wild` only)
    let mut param_names: Vec<String> = Vec::with_capacity(arg_vals.len());
    if let Option::Some(sp) = f.params.self_param {
        if !sp.is_ghost {
            param_names.push(String::from_str("self"));
        }
    }
    for pi in 0usize..f.params.params.len() {
        if f.params.params[pi].is_ghost {
            continue;
        }
        let Option::Some(pn) = carena.pats.get(f.params.params[pi].pat) else {
            return Option::None;
        };
        match &pn.kind {
            PatKind::Wild => param_names.push(String::new()),
            PatKind::Ident { name, subpat: Option::None, .. } => {
                param_names.push(mono_span_ident(csrc, *name));
            }
            _ => return Option::None,
        }
    }
    if param_names.len() != arg_vals.len() || param_names.len() != mod_st.wl.insts[inst_idx].param_tys.len() {
        return Option::None;
    }

    let rty = mod_st.wl.insts[inst_idx].ret_ty;
    let rsz = mod_st.wl.tys.size_of(prog, rty);
    let mut ptys: Vec<u32> = Vec::with_capacity(param_names.len());
    for i in 0usize..param_names.len() {
        ptys.push(mod_st.wl.insts[inst_idx].param_tys[i]);
    }
    let cself = mod_st.wl.insts[inst_idx].self_ty;
    let csub = clone_ty_sub(&mod_st.wl.insts[inst_idx].ty_subst);
    let ccsub = clone_const_sub(&mod_st.wl.insts[inst_idx].const_subst);

    // Coerce args in caller context BEFORE swapping context
    let mut coerced: Vec<LoweredVal> = Vec::with_capacity(arg_vals.len());
    for i in 0usize..arg_vals.len() {
        coerced.push(ctx.coerce_val(mod_st, prog, arg_vals[i], ptys[i], Option::None));
    }
    let out_slot_opt: Option<u32> = if rsz > 0u32 {
        match dst_opt {
            Option::Some(d) => Option::Some(d),
            Option::None => Option::Some(ctx.alloc_ty_slot(mod_st, prog, rty)),
        }
    } else {
        Option::None
    };

    // Save caller context & isolate inlined scope via `local_floor`
    let saved_fidx = ctx.file_idx;
    let saved_iid = ctx.item_id;
    let saved_imem = ctx.impl_member_idx;
    let saved_self = ctx.self_ty;
    let saved_tsub = std::mem::replace(&mut ctx.ty_subst, csub);
    let saved_csub = std::mem::replace(&mut ctx.const_subst, ccsub);
    let saved_floor = ctx.local_floor;

    ctx.file_idx = cfidx;
    ctx.item_id = ciid;
    ctx.impl_member_idx = cmember;
    ctx.self_ty = cself;
    ctx.inline_depth += 1u32;
    ctx.push_scope();
    ctx.local_floor = ctx.locals.len();

    for i in 0usize..param_names.len() {
        if !param_names[i].is_empty() {
            ctx.bind_local(param_names[i].clone(), ptys[i], coerced[i].slot, coerced[i].is_ptr);
        }
    }

    let raw_res = if use_unit_block_inline {
        ctx.lower_block(mod_st, prog, body_bid, Option::Some(rty), out_slot_opt)
    } else {
        lower_expr(ctx, mod_st, prog, tail_eid, Option::Some(rty), out_slot_opt)
    };
    let final_res = if raw_res.is_never {
        LoweredVal::never()
    } else if let Option::Some(os) = out_slot_opt {
        let cv = ctx.coerce_val(mod_st, prog, raw_res, rty, Option::Some(os));
        ctx.emit_copy_val_to_slot(mod_st, prog, cv, os);
        LoweredVal { ty: rty, slot: os, is_lval: false, is_ptr: false, is_never: false }
    } else {
        LoweredVal { ty: rty, slot: 0u32, is_lval: false, is_ptr: false, is_never: false }
    };

    ctx.local_floor = saved_floor;
    ctx.pop_scope_restore_frame();
    ctx.inline_depth -= 1u32;
    ctx.file_idx = saved_fidx;
    ctx.item_id = saved_iid;
    ctx.impl_member_idx = saved_imem;
    ctx.self_ty = saved_self;
    ctx.ty_subst = saved_tsub;
    ctx.const_subst = saved_csub;

    Option::Some(final_res)
}

/// Emits a direct call to `inst_idx`, inlining `#[prim]` ops and tiny single-expr leaf functions first.
fn emit_direct_or_inline_call(
    ctx: &mut FnCtx,
    mod_st: &mut LowerModule,
    prog: &MonoProgram,
    inst_idx: usize,
    arg_vals: &[LoweredVal],
    dst_opt: Option<u32>,
) -> LoweredVal with Alloc + div {
    if let Option::Some(pv) = try_inline_prim_call(ctx, mod_st, prog, inst_idx, arg_vals, dst_opt) {
        return pv;
    }
    if !ctx.record_layouts {
        if let Option::Some(iv) = try_inline_small_fn(ctx, mod_st, prog, inst_idx, arg_vals, dst_opt) {
            return iv;
        }
    }
    let cfid = mod_st.wl.insts[inst_idx].fid;
    let rty = mod_st.wl.insts[inst_idx].ret_ty;
    let mut ptys: Vec<u32> = Vec::with_capacity(mod_st.wl.insts[inst_idx].param_tys.len());
    for pi in 0usize..mod_st.wl.insts[inst_idx].param_tys.len() {
        ptys.push(mod_st.wl.insts[inst_idx].param_tys[pi]);
    }
    ctx.emit_abi_call(
        mod_st,
        prog,
        Option::Some(Callee::Direct(cfid)),
        Option::None,
        ptys.as_slice(),
        arg_vals,
        rty,
        dst_opt,
    )
}

/// Lowers `recv.method(args...)`, handling auto-deref, auto-ref, `#[derive]`, and closure arguments.
fn lower_method_call_expr(
    ctx: &mut FnCtx,
    mod_st: &mut LowerModule,
    prog: &MonoProgram,
    receiver: ExprId,
    method_sp: Span,
    turbofish: &Option<Vec<GenericArgAst>>,
    raw_args: &Vec<ArgAst>,
    expected_ty: Option<u32>,
    dst_opt: Option<u32>,
) -> LoweredVal with Alloc + div {
    let fidx = ctx.file_idx;
    let src = prog.file_src(fidx);
    let arena = prog.file_arena(fidx);
    let method_name = mono_span_ident(src, method_sp);

    let recv_val = lower_expr(ctx, mod_st, prog, receiver, Option::None, Option::None);
    if recv_val.is_never {
        return LoweredVal::never();
    }

    let mut non_g_args: Vec<ExprId> = Vec::with_capacity(raw_args.len());
    for i in 0usize..raw_args.len() {
        if !raw_args[i].is_ghost {
            non_g_args.push(raw_args[i].expr);
        }
    }

    // Fast path: `slice.as_slice()` on an already-fat slice is identity
    if method_name.as_str() == "as_slice"
        && non_g_args.len() == 0usize
        && mod_st.wl.tys.is_fat_slice(recv_val.ty)
    {
        return recv_val;
    }

    let has_cl = has_any_closure_arg(arena, &non_g_args);
    let mut arg_vals: Vec<LoweredVal> = Vec::with_capacity(non_g_args.len());
    let mut arg_tys: Vec<u32> = Vec::with_capacity(non_g_args.len());

    if !has_cl {
        let arg_hints = if non_g_args.len() > 0usize {
            mod_st.wl.peek_method_arg_hints(prog, recv_val.ty, method_name.as_str(), non_g_args.len())
        } else {
            Vec::new()
        };
        for i in 0usize..non_g_args.len() {
            let ah = if i < arg_hints.len() { arg_hints[i] } else { Option::None };
            let av = lower_expr(ctx, mod_st, prog, non_g_args[i], ah, Option::None);
            if av.is_never {
                return LoweredVal::never();
            }
            arg_tys.push(av.ty);
            arg_vals.push(av);
        }
        // Try inner type `T` before thin `&T`/`&mut T` so `a.eq(b)` on `&u8` and `s.clone()` on
        // `&String` dispatch to `u8::eq` / `String::clone` rather than blanket `impl Eq/Clone for &T`.
        let mut eff_recv = recv_val;
        let mut rm_opt: Option<ResolvedMethod> = Option::None;
        if let Option::Some(inner_t) = mod_st.wl.tys.deref_inner(recv_val.ty) {
            let is_thin_ref = match mod_st.wl.tys.get(recv_val.ty) {
                MonoTy::Ref(_) | MonoTy::MutRef(_) => true,
                _ => false,
            };
            if is_thin_ref {
                let try_inner = mod_st.wl.resolve_method_call(
                    prog,
                    fidx,
                    inner_t,
                    method_name.as_str(),
                    turbofish,
                    ctx.self_ty,
                    &ctx.ty_subst,
                    &ctx.const_subst,
                    &arg_tys,
                );
                if try_inner.is_some() {
                    eff_recv = deref_val_once(ctx, recv_val, inner_t);
                    rm_opt = try_inner;
                }
            }
        }
        if rm_opt.is_none() {
            rm_opt = mod_st.wl.resolve_method_call(
                prog,
                fidx,
                recv_val.ty,
                method_name.as_str(),
                turbofish,
                ctx.self_ty,
                &ctx.ty_subst,
                &ctx.const_subst,
                &arg_tys,
            );
        }
        let Option::Some(rm) = rm_opt else {
            let mut msg = String::from_str("a64_lower: unresolved method .");
            msg.push_str(method_name.as_str());
            msg.push_str(" on ");
            msg.push_str(mod_st.wl.tys.type_key(recv_val.ty).as_str());
            if let Option::Some(in_t) = mod_st.wl.tys.deref_inner(recv_val.ty) {
                msg.push_str("[inner=");
                msg.push_str(mod_st.wl.tys.type_key(in_t).as_str());
                msg.push_str("]");
            }
            msg.push_str(" in ");
            msg.push_str(prog.file_mod_path(fidx));
            ctx.code.set_err(msg.as_str());
            return LoweredVal::unit();
        };
        let adapted_recv = adapt_method_receiver(ctx, mod_st, prog, eff_recv, rm.deref_steps, rm.auto_ref);
        let inst_idx = mod_st.wl.refine_inst_with_expected_ret(prog, rm.inst_idx, expected_ty);
        let mut all_args: Vec<LoweredVal> = Vec::with_capacity(arg_vals.len() + 1usize);
        all_args.push(adapted_recv);
        for ai in 0usize..arg_vals.len() {
            all_args.push(arg_vals[ai]);
        }
        return emit_direct_or_inline_call(ctx, mod_st, prog, inst_idx, all_args.as_slice(), dst_opt);
    }

    // Closure-carrying method call (e.g., `vec.update(i, |x| ...)`, `slice.split_at_mut(m, |a, b| ...)`)
    // Pass 1: lower non-closure args, use `closure_ty` as placeholder for closure args
    let mut is_cl_arg: Vec<bool> = Vec::with_capacity(non_g_args.len());
    for i in 0usize..non_g_args.len() {
        let is_c = match arena.exprs.get(non_g_args[i]) {
            Option::Some(ex) => match &ex.kind { ExprKind::Closure { .. } => true, _ => false },
            Option::None => false,
        };
        is_cl_arg.push(is_c);
        if is_c {
            arg_tys.push(mod_st.closure_ty);
            arg_vals.push(LoweredVal::unit());
        } else {
            let av = lower_expr(ctx, mod_st, prog, non_g_args[i], Option::None, Option::None);
            if av.is_never {
                return LoweredVal::never();
            }
            arg_tys.push(av.ty);
            arg_vals.push(av);
        }
    }

    // Probe method candidate to learn `impl_loc`, `concrete_self`, and base `ty_subst`
    let probe_rm_opt = mod_st.wl.resolve_method_call(
        prog,
        fidx,
        recv_val.ty,
        method_name.as_str(),
        turbofish,
        ctx.self_ty,
        &ctx.ty_subst,
        &ctx.const_subst,
        &arg_tys,
    );
    let Option::Some(probe_rm) = probe_rm_opt else {
        ctx.code.set_err("a64_lower: unresolved closure-taking method");
        return LoweredVal::unit();
    };
    let p_idx = probe_rm.inst_idx;
    let cfidx = mod_st.wl.insts[p_idx].file_idx;
    let ciid = mod_st.wl.insts[p_idx].item_id;
    let cmember = mod_st.wl.insts[p_idx].impl_member_idx;
    let cself = mod_st.wl.insts[p_idx].self_ty;
    let mut csub = clone_ty_sub(&mod_st.wl.insts[p_idx].ty_subst);
    let mut ccsub = clone_const_sub(&mod_st.wl.insts[p_idx].const_subst);

    // Pass 2: lower each closure arg using param hints from callee `FnItem`, and bind `R` into `csub`!
    for i in 0usize..non_g_args.len() {
        if !is_cl_arg[i] {
            continue;
        }
        let mut hints: Vec<u32> = Vec::new();
        let mut f_nm = String::new();
        let mut r_nm = String::new();
        let mut r_hint: Option<u32> = expected_ty;
        let mut fs_ret_tid: Option<TypeId> = Option::None;
        if let Option::Some(cit) = prog.file_arena(cfidx).items.get(ciid) {
            if let Option::Some(mi) = cmember {
                if let ItemKind::Impl(imp) = &cit.kind {
                    if mi < imp.members.len() {
                        if let ImplMemberKind::Fn(f) = &imp.members[mi].kind {
                            let (h, fnm, rnm, rh, rtid_opt) = extract_closure_hints_from_fn(
                                mod_st,
                                prog,
                                cfidx,
                                f,
                                i,
                                cself,
                                &csub,
                                &ccsub,
                            );
                            hints = h;
                            f_nm = fnm;
                            r_nm = rnm;
                            fs_ret_tid = rtid_opt;
                            if rh.is_some() {
                                r_hint = rh;
                            }
                        }
                    }
                }
            }
        }
        let (fat_v, cl_ret_ty) = lower_closure_to_fat(ctx, mod_st, prog, non_g_args[i], &hints, r_hint);
        arg_vals.update(i, |slot| {
            *slot = fat_v;
        });
        if !f_nm.is_empty() {
            let mut found = false;
            for si in 0usize..csub.len() {
                if csub[si].0.as_str() == f_nm.as_str() {
                    csub.update(si, |p| { p.1 = mod_st.closure_ty; });
                    found = true;
                }
            }
            if !found {
                csub.push((f_nm, mod_st.closure_ty));
            }
        }
        if !r_nm.is_empty() {
            let mut found = false;
            for si in 0usize..csub.len() {
                if csub[si].0.as_str() == r_nm.as_str() {
                    csub.update(si, |p| { p.1 = cl_ret_ty; });
                    found = true;
                }
            }
            if !found {
                csub.push((r_nm, cl_ret_ty));
            }
        } else if let Option::Some(rtid) = fs_ret_tid {
            if let Option::Some(cit) = prog.file_arena(cfidx).items.get(ciid) {
                if let Option::Some(mi) = cmember {
                    if let ItemKind::Impl(imp) = &cit.kind {
                        if mi < imp.members.len() {
                            if let ImplMemberKind::Fn(f) = &imp.members[mi].kind {
                                unify_type_ast_with_mono(
                                    prog, &mut mod_st.wl.tys, cfidx, &f.generics, rtid, cl_ret_ty, &mut csub, &mut ccsub,
                                );
                            }
                        }
                    }
                }
            }
        }
    }

    // Instantiate final monomorphized method with updated `(F, R)` substitutions!
    let final_idx = mod_st.wl.ensure_mono_fn(
        prog,
        cfidx,
        ciid,
        cmember,
        cself,
        &csub,
        &ccsub,
        Option::None,
    );
    let adapted_recv = adapt_method_receiver(ctx, mod_st, prog, recv_val, probe_rm.deref_steps, probe_rm.auto_ref);
    let cfid = mod_st.wl.insts[final_idx].fid;
    let rty = mod_st.wl.insts[final_idx].ret_ty;
    let mut ptys: Vec<u32> = Vec::with_capacity(mod_st.wl.insts[final_idx].param_tys.len());
    for pi in 0usize..mod_st.wl.insts[final_idx].param_tys.len() {
        ptys.push(mod_st.wl.insts[final_idx].param_tys[pi]);
    }
    let mut all_args: Vec<LoweredVal> = Vec::with_capacity(arg_vals.len() + 1usize);
    all_args.push(adapted_recv);
    for ai in 0usize..arg_vals.len() {
        all_args.push(arg_vals[ai]);
    }
    ctx.emit_abi_call(
        mod_st,
        prog,
        Option::Some(Callee::Direct(cfid)),
        Option::None,
        ptys.as_slice(),
        all_args.as_slice(),
        rty,
        dst_opt,
    )
}

/// Lowers an enum tuple variant constructor `Enum::Var(args...)` directly into `dst_opt`.
fn lower_enum_tuple_ctor(
    ctx: &mut FnCtx,
    mod_st: &mut LowerModule,
    prog: &MonoProgram,
    enum_ty: u32,
    variant_idx: usize,
    args: &Vec<ExprId>,
    dst_opt: Option<u32>,
) -> LoweredVal with Alloc + div {
    mod_st.wl.tys.ensure_layout(prog, enum_ty);
    let dst = match dst_opt {
        Option::Some(d) => d,
        Option::None => ctx.alloc_ty_slot(mod_st, prog, enum_ty),
    };
    let discr = mod_st.wl.tys.layouts[enum_ty as usize].variants[variant_idx].discr;
    ctx.code.emit_mov_imm64_val(9u32, discr);
    ctx.code.emit_store_off(enum_tag_store_w(&mod_st.wl.tys, enum_ty, variant_idx), 9u32, 31u32, dst);

    let mut fi: usize = 0usize;
    let n_vfields = mod_st.wl.tys.layouts[enum_ty as usize].variants[variant_idx].fields.len();
    for ai in 0usize..args.len() {
        while fi < n_vfields
            && mod_st.wl.tys.layouts[enum_ty as usize].variants[variant_idx].fields[fi].is_ghost
            decreases n_vfields - fi
        {
            fi += 1usize;
        }
        if fi >= n_vfields {
            break;
        }
        let foff = mod_st.wl.tys.layouts[enum_ty as usize].variants[variant_idx].fields[fi].offset;
        let fty = mod_st.wl.tys.layouts[enum_ty as usize].variants[variant_idx].fields[fi].ty;
        let av = lower_expr(ctx, mod_st, prog, args[ai], Option::Some(fty), Option::Some(dst + foff));
        if av.is_never {
            return LoweredVal::never();
        }
        let cv = ctx.coerce_val(mod_st, prog, av, fty, Option::Some(dst + foff));
        ctx.emit_copy_val_to_slot(mod_st, prog, cv, dst + foff);
        fi += 1usize;
    }
    LoweredVal { ty: enum_ty, slot: dst, is_lval: false, is_ptr: false, is_never: false }
}

/// Checks if `expected_ty` is an enum whose name matches the prefix of `tp` (`Enum::Var` or `Var`).
fn try_match_expected_enum_ctor(
    mod_st: &mut LowerModule,
    prog: &MonoProgram,
    fidx: usize,
    tp: &TypePathAst,
    expected_ty: Option<u32>,
) -> Option<(u32, usize)> with Alloc + div {
    let Option::Some(exp) = expected_ty else {
        return Option::None;
    };
    let mut exp_name = String::new();
    if let MonoTy::Enum { name, .. } = mod_st.wl.tys.get(exp) {
        exp_name = name.clone();
    } else {
        return Option::None;
    }
    let src = prog.file_src(fidx);
    let nsegs = tp.segs.len();
    if nsegs == 0usize {
        return Option::None;
    }
    let var_name = mono_path_seg_str(src, tp.segs[nsegs - 1usize].kind);
    let mut matches_enum = false;
    if nsegs == 1usize {
        matches_enum = true;
    } else {
        let prev = mono_path_seg_str(src, tp.segs[nsegs - 2usize].kind);
        if prev.as_str() == exp_name.as_str() || prev.as_str() == "Self" {
            matches_enum = true;
        }
    }
    if !matches_enum {
        return Option::None;
    }
    mod_st.wl.tys.ensure_layout(prog, exp);
    for vi in 0usize..mod_st.wl.tys.layouts[exp as usize].variants.len() {
        if mod_st.wl.tys.layouts[exp as usize].variants[vi].name.as_str() == var_name.as_str() {
            return Option::Some((exp, vi));
        }
    }
    Option::None
}

/// Checks if `expected_ty` is a struct/enum whose name matches `tp`'s prefix (`Type::assoc_fn`).
fn try_match_expected_assoc_self(
    mod_st: &LowerModule,
    prog: &MonoProgram,
    fidx: usize,
    tp: &TypePathAst,
    expected_ty: Option<u32>,
) -> Option<(u32, String)> with Alloc {
    if tp.segs.len() < 2usize {
        return Option::None;
    }
    let Option::Some(exp) = expected_ty else {
        return Option::None;
    };
    let src = prog.file_src(fidx);
    let prev = mono_path_seg_str(src, tp.segs[tp.segs.len() - 2usize].kind);
    let fn_nm = mono_path_seg_str(src, tp.segs[tp.segs.len() - 1usize].kind);
    // Only apply when the prefix has no explicit turbofish args
    if tp.segs[tp.segs.len() - 2usize].args.is_some() {
        return Option::None;
    }
    match mod_st.wl.tys.get(exp) {
        MonoTy::Struct { name, .. } | MonoTy::Enum { name, .. } => {
            if name.as_str() == prev.as_str() {
                return Option::Some((exp, fn_nm));
            }
        }
        _ => {}
    }
    Option::None
}

/// Lowers `callee(args...)` (free fns, assoc fns, enum/tuple ctors, effects, and local closures!).
fn lower_call_expr(
    ctx: &mut FnCtx,
    mod_st: &mut LowerModule,
    prog: &MonoProgram,
    callee_id: ExprId,
    raw_args: &Vec<ArgAst>,
    expected_ty: Option<u32>,
    dst_opt: Option<u32>,
) -> LoweredVal with Alloc + div {
    let fidx = ctx.file_idx;
    let src = prog.file_src(fidx);
    let arena = prog.file_arena(fidx);

    let mut non_g_args: Vec<ExprId> = Vec::with_capacity(raw_args.len());
    for i in 0usize..raw_args.len() {
        if !raw_args[i].is_ghost {
            non_g_args.push(raw_args[i].expr);
        }
    }

    let Option::Some(cex) = arena.exprs.get(callee_id) else {
        return LoweredVal::unit();
    };
    let ExprKind::Path(tp) = &cex.kind else {
        ctx.code.set_err("a64_lower: non-path callee unsupported");
        return LoweredVal::unit();
    };
    if tp.segs.len() == 0usize {
        return LoweredVal::unit();
    }

    // 1. Local closure / fn-pointer variable call `f(args...)`
    if tp.segs.len() == 1usize {
        let nm = mono_path_seg_str(src, tp.segs[0usize].kind);
        if let Option::Some((lty, lslot, lptr)) = ctx.lookup_local(nm.as_str()) {
            let fn_val = LoweredVal { ty: lty, slot: lslot, is_lval: true, is_ptr: lptr, is_never: false };
            let mv = ctx.materialize_val(mod_st, prog, fn_val, Option::None);
            let fn_ptr_slot = mv.slot;
            let env_ptr_slot = mv.slot + 8u32;
            let cl_ret_ty = lookup_local_closure_ret_ty(ctx, mod_st, prog, nm.as_str(), expected_ty);
            let mut p_tys: Vec<u32> = Vec::with_capacity(non_g_args.len() + 1usize);
            let mut a_vals: Vec<LoweredVal> = Vec::with_capacity(non_g_args.len() + 1usize);
            p_tys.push(TY_U64);
            a_vals.push(LoweredVal { ty: TY_U64, slot: env_ptr_slot, is_lval: false, is_ptr: false, is_never: false });
            for i in 0usize..non_g_args.len() {
                let av = lower_expr(ctx, mod_st, prog, non_g_args[i], Option::None, Option::None);
                if av.is_never {
                    return LoweredVal::never();
                }
                p_tys.push(av.ty);
                a_vals.push(av);
            }
            return ctx.emit_abi_call(
                mod_st,
                prog,
                Option::None,
                Option::Some(fn_ptr_slot),
                p_tys.as_slice(),
                a_vals.as_slice(),
                cl_ret_ty,
                dst_opt,
            );
        }
    }

    // 2. Effect operations (`Alloc::*`, `Fail::fail`, `Diag::report`, `Steps::*`, etc.)
    let mut segs: Vec<String> = Vec::with_capacity(tp.segs.len());
    for si in 0usize..tp.segs.len() {
        segs.push(mono_path_seg_str(src, tp.segs[si].kind));
    }
    if let Option::Some(eff_v) = try_lower_effect_op_call(ctx, mod_st, prog, &segs, &non_g_args, expected_ty, dst_opt) {
        return eff_v;
    }

    // 3. Expected-type-guided Enum variant constructor (critical for `Result::Ok(v)` / `Option::Some(v)`!)
    if let Option::Some((ety, vidx)) = try_match_expected_enum_ctor(mod_st, prog, fidx, tp, expected_ty) {
        if !ty_is_incomplete(prog, mod_st, ety) || non_g_args.len() == 0usize {
            return lower_enum_tuple_ctor(ctx, mod_st, prog, ety, vidx, &non_g_args, dst_opt);
        }
    }

    // 4 & 5. Evaluate arguments ONCE, then try expected-type-guided associated fn (`Vec::new()`, etc.)
    // before falling back to general `resolve_path_call` (prevents double-evaluating side-effecting args!).
    let has_cl = has_any_closure_arg(arena, &non_g_args);
    let exp_assoc_opt = if !has_cl {
        try_match_expected_assoc_self(mod_st, prog, fidx, tp, expected_ty)
    } else {
        Option::None
    };
    let call_arg_hints: Vec<Option<u32>> = if !has_cl && non_g_args.len() > 0usize {
        match &exp_assoc_opt {
            Option::Some((eself, anm)) => {
                if ty_has_direct_targs_ready(prog, mod_st, *eself) {
                    mod_st.wl.peek_assoc_arg_hints(prog, *eself, anm.as_str(), non_g_args.len())
                } else {
                    Vec::new()
                }
            }
            Option::None => mod_st.wl.peek_free_fn_arg_hints(prog, fidx, tp, non_g_args.len(), &ctx.ty_subst),
        }
    } else {
        Vec::new()
    };
    let mut arg_vals: Vec<LoweredVal> = Vec::with_capacity(non_g_args.len());
    let mut arg_tys: Vec<u32> = Vec::with_capacity(non_g_args.len());
    let mut is_cl_arg: Vec<bool> = Vec::with_capacity(non_g_args.len());
    for i in 0usize..non_g_args.len() {
        let is_c = has_cl && match arena.exprs.get(non_g_args[i]) {
            Option::Some(ex) => match &ex.kind { ExprKind::Closure { .. } => true, _ => false },
            Option::None => false,
        };
        is_cl_arg.push(is_c);
        if is_c {
            arg_tys.push(mod_st.closure_ty);
            arg_vals.push(LoweredVal::unit());
        } else {
            let ah = if i < call_arg_hints.len() { call_arg_hints[i] } else { Option::None };
            let av = lower_expr(ctx, mod_st, prog, non_g_args[i], ah, Option::None);
            if av.is_never {
                return LoweredVal::never();
            }
            arg_tys.push(av.ty);
            arg_vals.push(av);
        }
    }

    if !has_cl {
        if let Option::Some((exp_self, assoc_nm)) = exp_assoc_opt {
            if ty_has_direct_targs_ready(prog, mod_st, exp_self) {
                if let Option::Some(raw_inst_idx) = mod_st.wl.resolve_assoc_fn(
                    prog,
                    fidx,
                    exp_self,
                    assoc_nm.as_str(),
                    &tp.segs[tp.segs.len() - 1usize].args,
                    ctx.self_ty,
                    &ctx.ty_subst,
                    &ctx.const_subst,
                    &arg_tys,
                ) {
                    let inst_idx = mod_st.wl.refine_inst_with_expected_ret(prog, raw_inst_idx, expected_ty);
                    return emit_direct_or_inline_call(ctx, mod_st, prog, inst_idx, arg_vals.as_slice(), dst_opt);
                }
            }
        }
    }

    let rc = mod_st.wl.resolve_path_call(
        prog,
        fidx,
        tp,
        ctx.self_ty,
        &ctx.ty_subst,
        &ctx.const_subst,
        &arg_tys,
    );
    match rc {
        ResolvedCall::Fn(mut inst_idx) => {
            if has_cl {
                let cfidx = mod_st.wl.insts[inst_idx].file_idx;
                let ciid = mod_st.wl.insts[inst_idx].item_id;
                let cmember = mod_st.wl.insts[inst_idx].impl_member_idx;
                let cself = mod_st.wl.insts[inst_idx].self_ty;
                let mut csub = clone_ty_sub(&mod_st.wl.insts[inst_idx].ty_subst);
                let ccsub = clone_const_sub(&mod_st.wl.insts[inst_idx].const_subst);
                for i in 0usize..non_g_args.len() {
                    if !is_cl_arg[i] {
                        continue;
                    }
                    let mut hints: Vec<u32> = Vec::new();
                    let mut f_nm = String::new();
                    let mut r_nm = String::new();
                    let mut r_hint: Option<u32> = expected_ty;
                    if let Option::Some(cit) = prog.file_arena(cfidx).items.get(ciid) {
                        let f_opt: Option<&FnItem> = match cmember {
                            Option::None => match &cit.kind { ItemKind::Fn(f) => Option::Some(f), _ => Option::None },
                            Option::Some(mi) => match &cit.kind {
                                ItemKind::Impl(imp) => {
                                    if mi < imp.members.len() {
                                        match &imp.members[mi].kind { ImplMemberKind::Fn(f) => Option::Some(f), _ => Option::None }
                                    } else {
                                        Option::None
                                    }
                                }
                                _ => Option::None,
                            },
                        };
                        if let Option::Some(f) = f_opt {
                            let (h, fnm, rnm, rh, _) = extract_closure_hints_from_fn(
                                mod_st, prog, cfidx, f, i, cself, &csub, &ccsub,
                            );
                            hints = h;
                            f_nm = fnm;
                            r_nm = rnm;
                            if rh.is_some() {
                                r_hint = rh;
                            }
                        }
                    }
                    let (fat_v, cl_ret_ty) = lower_closure_to_fat(ctx, mod_st, prog, non_g_args[i], &hints, r_hint);
                    arg_vals.update(i, |slot| { *slot = fat_v; });
                    if !f_nm.is_empty() {
                        let mut found = false;
                        for si in 0usize..csub.len() {
                            if csub[si].0.as_str() == f_nm.as_str() {
                                csub.update(si, |p| { p.1 = mod_st.closure_ty; });
                                found = true;
                            }
                        }
                        if !found { csub.push((f_nm, mod_st.closure_ty)); }
                    }
                    if !r_nm.is_empty() {
                        let mut found = false;
                        for si in 0usize..csub.len() {
                            if csub[si].0.as_str() == r_nm.as_str() {
                                csub.update(si, |p| { p.1 = cl_ret_ty; });
                                found = true;
                            }
                        }
                        if !found { csub.push((r_nm, cl_ret_ty)); }
                    }
                }
                inst_idx = mod_st.wl.ensure_mono_fn(prog, cfidx, ciid, cmember, cself, &csub, &ccsub, Option::None);
            }
            inst_idx = mod_st.wl.refine_inst_with_expected_ret(prog, inst_idx, expected_ty);
            if has_cl {
                let cfid = mod_st.wl.insts[inst_idx].fid;
                let rty = mod_st.wl.insts[inst_idx].ret_ty;
                let mut ptys: Vec<u32> = Vec::with_capacity(mod_st.wl.insts[inst_idx].param_tys.len());
                for pi in 0usize..mod_st.wl.insts[inst_idx].param_tys.len() {
                    ptys.push(mod_st.wl.insts[inst_idx].param_tys[pi]);
                }
                ctx.emit_abi_call(
                    mod_st,
                    prog,
                    Option::Some(Callee::Direct(cfid)),
                    Option::None,
                    ptys.as_slice(),
                    arg_vals.as_slice(),
                    rty,
                    dst_opt,
                )
            } else {
                emit_direct_or_inline_call(ctx, mod_st, prog, inst_idx, arg_vals.as_slice(), dst_opt)
            }
        }
        ResolvedCall::EnumVariant { enum_ty, variant_idx } => {
            // Args were already evaluated into `arg_vals`! Build variant directly from `arg_vals`
            mod_st.wl.tys.ensure_layout(prog, enum_ty);
            let dst = match dst_opt {
                Option::Some(d) => d,
                Option::None => ctx.alloc_ty_slot(mod_st, prog, enum_ty),
            };
            let discr = mod_st.wl.tys.layouts[enum_ty as usize].variants[variant_idx].discr;
            ctx.code.emit_mov_imm64_val(9u32, discr);
            ctx.code.emit_store_off(enum_tag_store_w(&mod_st.wl.tys, enum_ty, variant_idx), 9u32, 31u32, dst);
            let mut fi: usize = 0usize;
            let n_vf = mod_st.wl.tys.layouts[enum_ty as usize].variants[variant_idx].fields.len();
            for ai in 0usize..arg_vals.len() {
                while fi < n_vf
                    && mod_st.wl.tys.layouts[enum_ty as usize].variants[variant_idx].fields[fi].is_ghost
                    decreases n_vf - fi
                {
                    fi += 1usize;
                }
                if fi >= n_vf {
                    break;
                }
                let foff = mod_st.wl.tys.layouts[enum_ty as usize].variants[variant_idx].fields[fi].offset;
                let fty = mod_st.wl.tys.layouts[enum_ty as usize].variants[variant_idx].fields[fi].ty;
                let cv = ctx.coerce_val(mod_st, prog, arg_vals[ai], fty, Option::Some(dst + foff));
                ctx.emit_copy_val_to_slot(mod_st, prog, cv, dst + foff);
                fi += 1usize;
            }
            LoweredVal { ty: enum_ty, slot: dst, is_lval: false, is_ptr: false, is_never: false }
        }
        ResolvedCall::TupleStruct { struct_ty } => {
            let final_sty = match expected_ty {
                Option::Some(exp) => {
                    if mod_st.wl.tys.type_key(exp).as_str() == mod_st.wl.tys.type_key(struct_ty).as_str() {
                        exp
                    } else {
                        struct_ty
                    }
                }
                Option::None => struct_ty,
            };
            mod_st.wl.tys.ensure_layout(prog, final_sty);
            let dst = match dst_opt {
                Option::Some(d) => d,
                Option::None => ctx.alloc_ty_slot(mod_st, prog, final_sty),
            };
            let mut fi: usize = 0usize;
            let n_f = mod_st.wl.tys.layouts[final_sty as usize].fields.len();
            for ai in 0usize..arg_vals.len() {
                while fi < n_f && mod_st.wl.tys.layouts[final_sty as usize].fields[fi].is_ghost
                    decreases n_f - fi
                {
                    fi += 1usize;
                }
                if fi >= n_f {
                    break;
                }
                let foff = mod_st.wl.tys.layouts[final_sty as usize].fields[fi].offset;
                let fty = mod_st.wl.tys.layouts[final_sty as usize].fields[fi].ty;
                let cv = ctx.coerce_val(mod_st, prog, arg_vals[ai], fty, Option::Some(dst + foff));
                ctx.emit_copy_val_to_slot(mod_st, prog, cv, dst + foff);
                fi += 1usize;
            }
            LoweredVal { ty: final_sty, slot: dst, is_lval: false, is_ptr: false, is_never: false }
        }
        ResolvedCall::Unresolved => {
            let mut msg = String::from_str("a64_lower: unresolved call ");
            for si in 0usize..segs.len() {
                if si > 0usize { msg.push_str("::"); }
                msg.push_str(segs[si].as_str());
            }
            msg.push_str(" in ");
            msg.push_str(prog.file_mod_path(fidx));
            ctx.code.set_err(msg.as_str());
            LoweredVal::unit()
        }
    }
}

/// Lowers a `const` item's value expression in its defining file/subst context.
fn lower_const_value_in_ctx(
    ctx: &mut FnCtx,
    mod_st: &mut LowerModule,
    prog: &MonoProgram,
    c_fidx: usize,
    c_expr: ExprId,
    c_self_ty: Option<u32>,
    c_ty_id: u32,
    dst_opt: Option<u32>,
) -> LoweredVal with Alloc + div {
    // Fast path: constant scalar array `[T; N]` stored once in `rodata` (`__const`) instead of rebuilt on stack
    let mut ro_arr_elem_ty: Option<u32> = Option::None;
    let mut ro_arr_count: u64 = 0u64;
    if let MonoTy::Array(et, n) = mod_st.wl.tys.get(c_ty_id) {
        let (et_val, count) = (*et, *n);
        let esz = mod_st.wl.tys.size_of(prog, et_val);
        if et_val >= TY_BOOL && et_val <= TY_ISIZE && (esz == 1u32 || esz == 2u32 || esz == 4u32 || esz == 8u32) && count > 0u64 {
            ro_arr_elem_ty = Option::Some(et_val);
            ro_arr_count = count;
        }
    }
    if let Option::Some(et) = ro_arr_elem_ty {
        let carena = prog.file_arena(c_fidx);
        if let Option::Some(ce) = carena.exprs.get(c_expr) {
            if let ExprKind::Array(elems) = &ce.kind {
                if (elems.len() as u64) == ro_arr_count {
                    let esz = mod_st.wl.tys.size_of(prog, et);
                    let empty_c: Vec<(String, u64)> = Vec::new();
                    let mut bytes: Vec<u8> = Vec::with_capacity((ro_arr_count as usize) * (esz as usize));
                    let mut all_const = true;
                    for ei in 0usize..elems.len() {
                        if let Option::Some(v) = eval_const_expr_at(prog, c_fidx, elems[ei], et, c_self_ty, &empty_c) {
                            for bi in 0u32..esz {
                                bytes.push(u8::truncate(v >> (bi * 8u32)));
                            }
                        } else {
                            all_const = false;
                            break;
                        }
                    }
                    if all_const {
                        let total_sz = u32::truncate(bytes.len());
                        let ro_off = mod_st.intern_rodata(bytes);
                        ctx.code.emit_adrp_add(9u32, Callee::Extern(ExternId(EXT_RODATA)), ro_off.cast_signed());
                        if let Option::Some(dst) = dst_opt {
                            ctx.code.emit_memcpy_const(31u32, dst, 9u32, 0u32, total_sz);
                            return LoweredVal { ty: c_ty_id, slot: dst, is_lval: false, is_ptr: false, is_never: false };
                        }
                        let ps = ctx.alloc_slot(8u32, 8u32);
                        ctx.code.emit_store_off(W::W64, 9u32, 31u32, ps);
                        return LoweredVal { ty: c_ty_id, slot: ps, is_lval: false, is_ptr: true, is_never: false };
                    }
                }
            }
        }
    }

    let saved_fidx = ctx.file_idx;
    let saved_self = ctx.self_ty;
    let saved_ts = clone_ty_sub(&ctx.ty_subst);
    let saved_cs = clone_const_sub(&ctx.const_subst);

    ctx.file_idx = c_fidx;
    ctx.self_ty = c_self_ty;
    ctx.ty_subst = Vec::new();
    ctx.const_subst = Vec::new();

    let v = lower_expr(ctx, mod_st, prog, c_expr, Option::Some(c_ty_id), dst_opt);

    ctx.file_idx = saved_fidx;
    ctx.self_ty = saved_self;
    ctx.ty_subst = saved_ts;
    ctx.const_subst = saved_cs;
    v
}

// ---- Complete Expression Lowering (`lower_expr`) ----------------------------------------------------

fn int_suffix_to_ty(suf: IntSuffix, expected_ty: Option<u32>) -> u32 {
    match suf {
        IntSuffix::U8 => TY_U8,
        IntSuffix::U16 => TY_U16,
        IntSuffix::U32 => TY_U32,
        IntSuffix::U64 => TY_U64,
        IntSuffix::Usize => TY_USIZE,
        IntSuffix::I8 => TY_I8,
        IntSuffix::I16 => TY_I16,
        IntSuffix::I32 => TY_I32,
        IntSuffix::I64 => TY_I64,
        IntSuffix::Isize => TY_ISIZE,
        IntSuffix::None => match expected_ty {
            Option::Some(et) => {
                if et >= TY_U8 && et <= TY_ISIZE {
                    et
                } else {
                    TY_I32
                }
            }
            Option::None => TY_I32,
        },
    }
}

fn is_fieldless_enum(mod_st: &mut LowerModule, prog: &MonoProgram, ty_id: u32) -> bool with Alloc + div {
    mod_st.wl.tys.ensure_layout(prog, ty_id);
    if mod_st.wl.tys.layouts[ty_id as usize].tag_size == 0u32 {
        return false;
    }
    mod_st.wl.tys.layouts[ty_id as usize].size == 4u32
}

fn lower_expr(
    ctx: &mut FnCtx,
    mod_st: &mut LowerModule,
    prog: &MonoProgram,
    expr_id: ExprId,
    expected_ty: Option<u32>,
    dst_opt: Option<u32>,
) -> LoweredVal with Alloc + div {
    let fidx = ctx.file_idx;
    let src = prog.file_src(fidx);
    let arena = prog.file_arena(fidx);
    let Option::Some(ex) = arena.exprs.get(expr_id) else {
        return LoweredVal::unit();
    };

    match &ex.kind {
        ExprKind::Error
        | ExprKind::Quant { .. }
        | ExprKind::Calc { .. }
        | ExprKind::Induction { .. }
        | ExprKind::Quote { .. }
        | ExprKind::Splice(_)
        | ExprKind::ByExpr(_) => LoweredVal::unit(),

        ExprKind::Lit(lit) => match lit {
            LitAst::Bool(b) => {
                let s = match dst_opt { Option::Some(d) => d, Option::None => ctx.alloc_slot(1u32, 1u32) };
                ctx.code.emit_mov_imm64_val(9u32, if *b { 1u64 } else { 0u64 });
                ctx.emit_store_scalar_slot(mod_st, prog, TY_BOOL, 9u32, s);
                LoweredVal { ty: TY_BOOL, slot: s, is_lval: false, is_ptr: false, is_never: false }
            }
            LitAst::Char(c) => {
                let s = match dst_opt { Option::Some(d) => d, Option::None => ctx.alloc_slot(4u32, 4u32) };
                ctx.code.emit_mov_imm64_val(9u32, (*c as u32) as u64);
                ctx.emit_store_scalar_slot(mod_st, prog, TY_CHAR, 9u32, s);
                LoweredVal { ty: TY_CHAR, slot: s, is_lval: false, is_ptr: false, is_never: false }
            }
            LitAst::Byte(b) => {
                let s = match dst_opt { Option::Some(d) => d, Option::None => ctx.alloc_slot(1u32, 1u32) };
                ctx.code.emit_mov_imm64_val(9u32, *b as u64);
                ctx.emit_store_scalar_slot(mod_st, prog, TY_U8, 9u32, s);
                LoweredVal { ty: TY_U8, slot: s, is_lval: false, is_ptr: false, is_never: false }
            }
            LitAst::Int { neg, data } => {
                let ity = int_suffix_to_ty(data.suffix, expected_ty);
                let raw = match data.value_u64 { Option::Some(x) => x, Option::None => 0u64 };
                let v = if *neg { 0u64.wrapping_sub(raw) } else { raw };
                let s = match dst_opt {
                    Option::Some(d) => d,
                    Option::None => ctx.alloc_ty_slot(mod_st, prog, ity),
                };
                ctx.code.emit_mov_imm64_val(9u32, v);
                ctx.emit_store_scalar_slot(mod_st, prog, ity, 9u32, s);
                LoweredVal { ty: ity, slot: s, is_lval: false, is_ptr: false, is_never: false }
            }
            LitAst::Str(sp) | LitAst::RawStr { span: sp, .. } => {
                let bs = decode_str_lit_bytes(src, *sp);
                let blen = bs.len() as u64;
                let ro_off = mod_st.intern_rodata(bs);
                let s = match dst_opt { Option::Some(d) => d, Option::None => ctx.alloc_slot(16u32, 8u32) };
                ctx.code.emit_adrp_add(9u32, Callee::Extern(ExternId(EXT_RODATA)), ro_off.cast_signed());
                ctx.code.emit_mov_imm64_val(10u32, blen);
                ctx.code.emit_store_off(W::W64, 9u32, 31u32, s);
                ctx.code.emit_store_off(W::W64, 10u32, 31u32, s + 8u32);
                LoweredVal { ty: TY_STR, slot: s, is_lval: false, is_ptr: false, is_never: false }
            }
            LitAst::ByteStr(sp) => {
                let bs = decode_byte_str_lit_bytes(src, *sp);
                let blen = bs.len() as u64;
                let ro_off = mod_st.intern_rodata(bs);
                let sl_ty = mod_st.wl.tys.intern(MonoTy::Slice(TY_U8));
                let s = match dst_opt { Option::Some(d) => d, Option::None => ctx.alloc_slot(16u32, 8u32) };
                ctx.code.emit_adrp_add(9u32, Callee::Extern(ExternId(EXT_RODATA)), ro_off.cast_signed());
                ctx.code.emit_mov_imm64_val(10u32, blen);
                ctx.code.emit_store_off(W::W64, 9u32, 31u32, s);
                ctx.code.emit_store_off(W::W64, 10u32, 31u32, s + 8u32);
                LoweredVal { ty: sl_ty, slot: s, is_lval: false, is_ptr: false, is_never: false }
            }
            LitAst::FStr(_) => LoweredVal::unit(),
        },

        ExprKind::Path(tp) => {
            if tp.segs.len() == 0usize {
                return LoweredVal::unit();
            }
            // 1. Local variable or const generic parameter
            if tp.segs.len() == 1usize {
                let nm = mono_path_seg_str(src, tp.segs[0usize].kind);
                if let Option::Some((lty, lslot, lptr)) = ctx.lookup_local(nm.as_str()) {
                    return LoweredVal { ty: lty, slot: lslot, is_lval: true, is_ptr: lptr, is_never: false };
                }
                if let Option::Some(cv) = lookup_const_subst(&ctx.const_subst, nm.as_str()) {
                    let ity = match expected_ty {
                        Option::Some(et) => if mod_st.wl.tys.is_int(et) { et } else { TY_USIZE },
                        Option::None => TY_USIZE,
                    };
                    let s = match dst_opt {
                        Option::Some(d) => d,
                        Option::None => ctx.alloc_ty_slot(mod_st, prog, ity),
                    };
                    ctx.code.emit_mov_imm64_val(9u32, cv);
                    ctx.emit_store_scalar_slot(mod_st, prog, ity, 9u32, s);
                    return LoweredVal { ty: ity, slot: s, is_lval: false, is_ptr: false, is_never: false };
                }
            }

            // 2. Expected-type unit enum variant (e.g. `Option::None` -> concrete `Option<T>`)
            if let Option::Some((ety, vidx)) = try_match_expected_enum_ctor(mod_st, prog, fidx, tp, expected_ty) {
                let dst = match dst_opt {
                    Option::Some(d) => d,
                    Option::None => ctx.alloc_ty_slot(mod_st, prog, ety),
                };
                let discr = mod_st.wl.tys.layouts[ety as usize].variants[vidx].discr;
                ctx.code.emit_mov_imm64_val(9u32, discr);
                ctx.code.emit_store_off(enum_tag_store_w(&mod_st.wl.tys, ety, vidx), 9u32, 31u32, dst);
                let esz_u = mod_st.wl.tys.layouts[ety as usize].size;
                if esz_u > 8u32 && esz_u <= 16u32 {
                    ctx.code.emit_store_off(W::W64, 31u32, 31u32, dst + 8u32);
                }
                return LoweredVal { ty: ety, slot: dst, is_lval: false, is_ptr: false, is_never: false };
            }

            // 3. Resolved enum unit variant `Enum::Variant`
            if let Option::Some((ety, vidx)) =
                mod_st.wl.resolve_enum_variant(prog, fidx, tp, ctx.self_ty, &ctx.ty_subst, &ctx.const_subst)
            {
                let dst = match dst_opt {
                    Option::Some(d) => d,
                    Option::None => ctx.alloc_ty_slot(mod_st, prog, ety),
                };
                let discr = mod_st.wl.tys.layouts[ety as usize].variants[vidx].discr;
                ctx.code.emit_mov_imm64_val(9u32, discr);
                ctx.code.emit_store_off(enum_tag_store_w(&mod_st.wl.tys, ety, vidx), 9u32, 31u32, dst);
                let esz_u = mod_st.wl.tys.layouts[ety as usize].size;
                if esz_u > 8u32 && esz_u <= 16u32 {
                    ctx.code.emit_store_off(W::W64, 31u32, 31u32, dst + 8u32);
                }
                return LoweredVal { ty: ety, slot: dst, is_lval: false, is_ptr: false, is_never: false };
            }

            // 4. Module-level `const` or unit `struct`
            let mut segs: Vec<String> = Vec::with_capacity(tp.segs.len());
            for si in 0usize..tp.segs.len() {
                segs.push(mono_path_seg_str(src, tp.segs[si].kind));
            }
            if let Option::Some((cm, cn)) = prog.resolve_path_item_under(&ctx.ty_subst, fidx, &segs) {
                let fk = join_two(cm.as_str(), cn.as_str());
                if let Option::Some((cf, ci)) = prog.consts.get(&fk) {
                    if let Option::Some(cit) = prog.file_arena(*cf).items.get(*ci) {
                        if let ItemKind::Const(c) = &cit.kind {
                            let empty_t: Vec<(String, u32)> = Vec::new();
                            let empty_c: Vec<(String, u64)> = Vec::new();
                            let cty = resolve_type_ast(prog, &mut mod_st.wl.tys, *cf, c.ty, Option::None, &empty_t, &empty_c);
                            return lower_const_value_in_ctx(ctx, mod_st, prog, *cf, c.value, Option::None, cty, dst_opt);
                        }
                    }
                }
                if prog.structs.contains_key(&fk) {
                    if let Option::Some(st) = mod_st.wl.resolve_named_type(prog, fk.as_str(), Vec::new()) {
                        return LoweredVal { ty: st, slot: 0u32, is_lval: false, is_ptr: false, is_never: false };
                    }
                }
            }

            // 5. Associated const `Type::CONST` (e.g. `u32::MAX`, `ExprMode::NORMAL`, `Digest::ZERO`, `Self::MIN`)
            if tp.segs.len() >= 2usize {
                let cname = segs[segs.len() - 1usize].as_str();
                // Resolve prefix type
                let mut prefix_ty_opt: Option<u32> = Option::None;
                let mut generic = false;
                let head = segs[0usize].as_str();
                if tp.segs.len() == 2usize && head == "Self" {
                    prefix_ty_opt = ctx.self_ty;
                } else if tp.segs.len() == 2usize {
                    if let Option::Some(pt) = prim_prefix_to_ty(head) {
                        prefix_ty_opt = Option::Some(pt);
                    } else if let Option::Some(st) = lookup_ty_subst(&ctx.ty_subst, head) {
                        prefix_ty_opt = Option::Some(st);
                        generic = true;
                    }
                }
                if prefix_ty_opt.is_none() {
                    let mut psegs: Vec<String> = Vec::with_capacity(segs.len() - 1usize);
                    for si in 0usize..(segs.len() - 1usize) {
                        psegs.push(segs[si].clone());
                    }
                    if let Option::Some((dm, dn)) = prog.resolve_path_item(fidx, &psegs) {
                        let dfk = join_two(dm.as_str(), dn.as_str());
                        prefix_ty_opt = mod_st.wl.resolve_named_type(prog, dfk.as_str(), Vec::new());
                    }
                }
                if let Option::Some(pty) = prefix_ty_opt {
                    let tkey = mod_st.wl.tys.type_key(pty);
                    let ack = if generic { mono_join_three("#trait", tkey.as_str(), cname) } else { join_two(tkey.as_str(), cname) };
                    if let Option::Some((af, ai, ami)) = prog.assoc_consts.get(&ack) {
                        if *ami == usize::MAX {
                            ctx.code.set_err("a64_lower: two traits give this associated constant");
                        }
                        if let Option::Some(ait) = prog.file_arena(*af).items.get(*ai) {
                            if let ItemKind::Impl(imp) = &ait.kind {
                                if *ami < imp.members.len() {
                                    if let ImplMemberKind::AssocConstDef { ty, value, .. } = &imp.members[*ami].kind {
                                        let empty_t: Vec<(String, u32)> = Vec::new();
                                        let empty_c: Vec<(String, u64)> = Vec::new();
                                        let cty = resolve_type_ast(prog, &mut mod_st.wl.tys, *af, *ty, Option::Some(pty), &empty_t, &empty_c);
                                        return lower_const_value_in_ctx(ctx, mod_st, prog, *af, *value, Option::Some(pty), cty, dst_opt);
                                    }
                                }
                            }
                        }
                    }
                }
            }
            // 6. `LawRef` / `law` item reference (e.g. `law_ref(mul_pow2_is_shl)`)
            let mut law_ty_opt: Option<u32> = Option::None;
            if let Option::Some(et) = expected_ty {
                if is_law_ref_struct(mod_st, prog, et) {
                    law_ty_opt = Option::Some(et);
                }
            }
            if law_ty_opt.is_none() {
                let mut is_law_path = false;
                if segs.len() == 1usize {
                    let target_nm = segs[0usize].as_str();
                    let fitems = prog.files[fidx].items;
                    for ii in 0u32..fitems.len() {
                        if let Option::Some(it) = arena.items.get(fitems.at(ii)) {
                            if let ItemKind::Law(lw) = &it.kind {
                                if mono_decl_ident(src, lw.name).as_str() == target_nm {
                                    is_law_path = true;
                                    break;
                                }
                            }
                        }
                    }
                } else if segs.len() >= 2usize {
                    if let Option::Some(mp) = prog.law_module(fidx, &segs) {
                        if let Option::Some(lfidx_ref) = prog.mod_to_file.get(&mp) {
                            let lfidx = *lfidx_ref;
                            let target_nm = segs[segs.len() - 1usize].as_str();
                            let lsrc = prog.file_src(lfidx);
                            let larena = prog.file_arena(lfidx);
                            let litems = prog.files[lfidx].items;
                            for ii in 0u32..litems.len() {
                                if let Option::Some(it) = larena.items.get(litems.at(ii)) {
                                    if let ItemKind::Law(lw) = &it.kind {
                                        if mono_decl_ident(lsrc, lw.name).as_str() == target_nm {
                                            is_law_path = true;
                                            break;
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                if is_law_path {
                    if let Option::Some(pair) = prog.lang_items.get(&String::from_str("law_ref")) {
                        let lfk = join_two(pair.0.as_str(), pair.1.as_str());
                        law_ty_opt = mod_st.wl.resolve_named_type(prog, lfk.as_str(), Vec::new());
                    }
                }
            }
            if let Option::Some(lty) = law_ty_opt {
                let mut path_text = String::new();
                for si in 0usize..segs.len() {
                    if si > 0usize {
                        path_text.push_str("::");
                    }
                    path_text.push_str(segs[si].as_str());
                }
                let h = fnv1a_64(path_text.as_str()) | 1u64;
                let dst = match dst_opt {
                    Option::Some(d) => d,
                    Option::None => ctx.alloc_ty_slot(mod_st, prog, lty),
                };
                ctx.code.emit_mov_imm64_val(9u32, h);
                ctx.code.emit_store_off(W::W64, 9u32, 31u32, dst);
                return LoweredVal { ty: lty, slot: dst, is_lval: false, is_ptr: false, is_never: false };
            }
            LoweredVal::unit()
        }

        ExprKind::QualPath(qp) => {
            let sty = resolve_type_ast(
                prog,
                &mut mod_st.wl.tys,
                fidx,
                qp.self_ty,
                ctx.self_ty,
                &ctx.ty_subst,
                &ctx.const_subst,
            );
            if qp.segs.len() > 0usize {
                let cname = mono_path_seg_str(src, qp.segs[qp.segs.len() - 1usize].kind);
                let tkey = mod_st.wl.tys.type_key(sty);
                let ack = match &qp.as_trait {
                    Option::Some(tr) if tr.segs.len() > 0usize => {
                        let tn = mono_path_seg_str(src, tr.segs[tr.segs.len() - 1usize].kind);
                        mono_join_three(tn.as_str(), tkey.as_str(), cname.as_str())
                    }
                    _ => join_two(tkey.as_str(), cname.as_str()),
                };
                if let Option::Some((af, ai, ami)) = prog.assoc_consts.get(&ack) {
                    if *ami == usize::MAX {
                        ctx.code.set_err("a64_lower: two traits give this associated constant");
                    }
                    if let Option::Some(ait) = prog.file_arena(*af).items.get(*ai) {
                        if let ItemKind::Impl(imp) = &ait.kind {
                            if *ami < imp.members.len() {
                                if let ImplMemberKind::AssocConstDef { ty, value, .. } = &imp.members[*ami].kind {
                                    let empty_t: Vec<(String, u32)> = Vec::new();
                                    let empty_c: Vec<(String, u64)> = Vec::new();
                                    let cty = resolve_type_ast(prog, &mut mod_st.wl.tys, *af, *ty, Option::Some(sty), &empty_t, &empty_c);
                                    return lower_const_value_in_ctx(ctx, mod_st, prog, *af, *value, Option::Some(sty), cty, dst_opt);
                                }
                            }
                        }
                    }
                }
            }
            LoweredVal::unit()
        }

        ExprKind::Tuple(args) => {
            let mut non_g: Vec<ExprId> = Vec::with_capacity(args.len());
            for i in 0usize..args.len() {
                if !args[i].is_ghost {
                    non_g.push(args[i].expr);
                }
            }
            if non_g.len() == 0usize {
                return LoweredVal::unit();
            }
            // Collapse `(val, ghost tok)` when expected type is not a 1-tuple
            if non_g.len() == 1usize && args.len() > 1usize {
                return lower_expr(ctx, mod_st, prog, non_g[0usize], expected_ty, dst_opt);
            }
            // Extract expected element types if `expected_ty` is a Tuple
            let mut exp_elems: Vec<Option<u32>> = Vec::with_capacity(non_g.len());
            for i in 0usize..non_g.len() {
                let mut eopt: Option<u32> = Option::None;
                if let Option::Some(et) = expected_ty {
                    if let MonoTy::Tuple(ts) = mod_st.wl.tys.get(et) {
                        if i < ts.len() {
                            eopt = Option::Some(ts[i]);
                        }
                    }
                }
                exp_elems.push(eopt);
            }
            let mut vals: Vec<LoweredVal> = Vec::with_capacity(non_g.len());
            let mut elem_tys: Vec<u32> = Vec::with_capacity(non_g.len());
            for i in 0usize..non_g.len() {
                let v = lower_expr(ctx, mod_st, prog, non_g[i], exp_elems[i], Option::None);
                if v.is_never {
                    return LoweredVal::never();
                }
                let cv = match exp_elems[i] {
                    Option::Some(et) => ctx.coerce_val(mod_st, prog, v, et, Option::None),
                    Option::None => v,
                };
                elem_tys.push(cv.ty);
                vals.push(cv);
            }
            let tup_ty = mod_st.wl.tys.intern(MonoTy::Tuple(elem_tys));
            let dst = match dst_opt {
                Option::Some(d) => d,
                Option::None => ctx.alloc_ty_slot(mod_st, prog, tup_ty),
            };
            mod_st.wl.tys.ensure_layout(prog, tup_ty);
            for i in 0usize..vals.len() {
                let foff = mod_st.wl.tys.layouts[tup_ty as usize].fields[i].offset;
                ctx.emit_copy_val_to_slot(mod_st, prog, vals[i], dst + foff);
            }
            LoweredVal { ty: tup_ty, slot: dst, is_lval: false, is_ptr: false, is_never: false }
        }

        ExprKind::Array(es) => {
            let mut elem_hint: Option<u32> = Option::None;
            if let Option::Some(et) = expected_ty {
                match mod_st.wl.tys.get(et) {
                    MonoTy::Array(e, _) | MonoTy::Slice(e) | MonoTy::MutSlice(e) => {
                        elem_hint = Option::Some(*e);
                    }
                    _ => {}
                }
            }
            if es.len() == 0usize {
                let e = match elem_hint { Option::Some(x) => x, Option::None => TY_U8 };
                let aty = mod_st.wl.tys.intern(MonoTy::Array(e, 0u64));
                return LoweredVal { ty: aty, slot: 0u32, is_lval: false, is_ptr: false, is_never: false };
            }
            // Fast path: constant scalar array literal of >= 4 elements stored once in `rodata` (`__const`)
            if es.len() >= 4usize {
                let mut ro_ety_opt = elem_hint;
                if ro_ety_opt.is_none() {
                    if let Option::Some(e0) = arena.exprs.get(es[0usize]) {
                        if let ExprKind::Lit(LitAst::Int { data, .. }) = &e0.kind {
                            match data.suffix {
                                IntSuffix::None => {}
                                _ => { ro_ety_opt = Option::Some(int_suffix_to_ty(data.suffix, Option::None)); }
                            }
                        }
                    }
                }
                if let Option::Some(et) = ro_ety_opt {
                    let esz = mod_st.wl.tys.size_of(prog, et);
                    if et >= TY_BOOL && et <= TY_ISIZE && (esz == 1u32 || esz == 2u32 || esz == 4u32 || esz == 8u32) {
                        let mut bytes: Vec<u8> = Vec::with_capacity(es.len() * (esz as usize));
                        let mut all_const = true;
                        for i in 0usize..es.len() {
                            if let Option::Some(v) = eval_const_expr_at(prog, fidx, es[i], et, ctx.self_ty, &ctx.const_subst) {
                                for bi in 0u32..esz {
                                    bytes.push(u8::truncate(v >> (bi * 8u32)));
                                }
                            } else {
                                all_const = false;
                                break;
                            }
                        }
                        if all_const {
                            let aty = mod_st.wl.tys.intern(MonoTy::Array(et, es.len() as u64));
                            let total_sz = u32::truncate(bytes.len());
                            let ro_off = mod_st.intern_rodata(bytes);
                            ctx.code.emit_adrp_add(9u32, Callee::Extern(ExternId(EXT_RODATA)), ro_off.cast_signed());
                            if let Option::Some(dst) = dst_opt {
                                ctx.code.emit_memcpy_const(31u32, dst, 9u32, 0u32, total_sz);
                                return LoweredVal { ty: aty, slot: dst, is_lval: false, is_ptr: false, is_never: false };
                            }
                            let ps = ctx.alloc_slot(8u32, 8u32);
                            ctx.code.emit_store_off(W::W64, 9u32, 31u32, ps);
                            return LoweredVal { ty: aty, slot: ps, is_lval: false, is_ptr: true, is_never: false };
                        }
                    }
                }
            }
            let mut vals: Vec<LoweredVal> = Vec::with_capacity(es.len());
            for i in 0usize..es.len() {
                let v = lower_expr(ctx, mod_st, prog, es[i], elem_hint, Option::None);
                if v.is_never {
                    return LoweredVal::never();
                }
                if elem_hint.is_none() {
                    elem_hint = Option::Some(v.ty);
                }
                vals.push(v);
            }
            let ety = match elem_hint { Option::Some(x) => x, Option::None => TY_U8 };
            let aty = mod_st.wl.tys.intern(MonoTy::Array(ety, es.len() as u64));
            let esz = mod_st.wl.tys.size_of(prog, ety);
            let eal = mod_st.wl.tys.align_of(prog, ety);
            let stride = mono_align_up(esz, eal);
            let dst = match dst_opt {
                Option::Some(d) => d,
                Option::None => ctx.alloc_ty_slot(mod_st, prog, aty),
            };
            if esz == 4u32 && stride == 4u32 && (vals.len() & 1usize) == 0usize && (dst & 7u32) == 0u32 && vals.len() >= 4usize {
                // Pack adjacent 32-bit elements into 64-bit stores (eliminates Apple Silicon store-forwarding stalls!)
                let mut k: usize = 0usize;
                while k < vals.len()
                    decreases vals.len() - k
                {
                    let cv0 = ctx.coerce_val(mod_st, prog, vals[k], ety, Option::None);
                    let cv1 = ctx.coerce_val(mod_st, prog, vals[k + 1usize], ety, Option::None);
                    ctx.emit_load_scalar(mod_st, prog, cv0, 9u32);
                    ctx.emit_load_scalar(mod_st, prog, cv1, 10u32);
                    ctx.code.push(0xaa0a_812fu32); // orr x15, x9, x10, lsl #32
                    ctx.code.emit_store_off(W::W64, 15u32, 31u32, dst + u32::truncate(k) * 4u32);
                    k += 2usize;
                }
            } else {
                for i in 0usize..vals.len() {
                    let cv = ctx.coerce_val(mod_st, prog, vals[i], ety, Option::Some(dst + u32::truncate(i) * stride));
                    ctx.emit_copy_val_to_slot(mod_st, prog, cv, dst + u32::truncate(i) * stride);
                }
            }
            LoweredVal { ty: aty, slot: dst, is_lval: false, is_ptr: false, is_never: false }
        }

        ExprKind::Repeat { elem, count } => {
            let mut elem_hint: Option<u32> = Option::None;
            if let Option::Some(et) = expected_ty {
                if let MonoTy::Array(e, _) = mod_st.wl.tys.get(et) {
                    elem_hint = Option::Some(*e);
                }
            }
            let n = match eval_const_expr_at(prog, fidx, *count, TY_USIZE, ctx.self_ty, &ctx.const_subst) {
                Option::Some(v) => v,
                Option::None => {
                    mod_st.record_err("a64_lower: a repeat count that cannot be evaluated is not supported");
                    0u64
                }
            };
            // Fast path for constant zero repeat `[0; N]` (e.g. `[0u8; 32]`, `[0u32; 16]`, `[0u8; 4096]`):
            // inline `stp xzr, xzr` for `<= 128B` or `_memset` for `> 128B` (ZERO byte-by-byte loop!)
            let zero_at = match elem_hint { Option::Some(e) => e, Option::None => TY_UNIT };
            if let Option::Some(0u64) = eval_const_expr_at(prog, fidx, *elem, zero_at, ctx.self_ty, &ctx.const_subst) {
                let mut zero_ety_opt = elem_hint;
                if zero_ety_opt.is_none() {
                    if let Option::Some(ee) = arena.exprs.get(*elem) {
                        if let ExprKind::Lit(LitAst::Int { data, .. }) = &ee.kind {
                            match data.suffix {
                                IntSuffix::None => {}
                                _ => { zero_ety_opt = Option::Some(int_suffix_to_ty(data.suffix, Option::None)); }
                            }
                        } else if let ExprKind::Lit(LitAst::Bool(false)) = &ee.kind {
                            zero_ety_opt = Option::Some(TY_BOOL);
                        }
                    }
                }
                if let Option::Some(ety) = zero_ety_opt {
                    let aty = mod_st.wl.tys.intern(MonoTy::Array(ety, n));
                    let esz = mod_st.wl.tys.size_of(prog, ety);
                    let eal = mod_st.wl.tys.align_of(prog, ety);
                    let stride = mono_align_up(esz, eal);
                    let total_sz = stride * u32::truncate(n);
                    let dst = match dst_opt {
                        Option::Some(d) => d,
                        Option::None => ctx.alloc_ty_slot(mod_st, prog, aty),
                    };
                    if total_sz > 0u32 {
                        if total_sz <= 128u32 {
                            let mut zoff: u32 = 0u32;
                            if (dst & 7u32) == 0u32 {
                                while zoff + 16u32 <= total_sz && dst + zoff <= 496u32
                                    decreases total_sz - zoff
                                {
                                    let di = ((dst + zoff) / 8u32).cast_signed();
                                    ctx.code.push_res(encode_stp_ldp(false, 0u32, 31u32, 31u32, 31u32, di), "rep0: stp");
                                    zoff += 16u32;
                                }
                            }
                            while zoff + 8u32 <= total_sz
                                decreases total_sz - zoff
                            {
                                ctx.code.emit_store_off(W::W64, 31u32, 31u32, dst + zoff);
                                zoff += 8u32;
                            }
                            while zoff + 4u32 <= total_sz
                                decreases total_sz - zoff
                            {
                                ctx.code.emit_store_off(W::W32, 31u32, 31u32, dst + zoff);
                                zoff += 4u32;
                            }
                            while zoff < total_sz
                                decreases total_sz - zoff
                            {
                                ctx.code.emit_store_off(W::W8, 31u32, 31u32, dst + zoff);
                                zoff += 1u32;
                            }
                        } else {
                            ctx.code.emit_addr_off(0u32, 31u32, dst);
                            ctx.code.emit_mov_imm64_val(1u32, 0u64);
                            ctx.code.emit_mov_imm64_val(2u32, total_sz as u64);
                            ctx.code.emit_bl_ext(EXT_MEMSET);
                        }
                    }
                    return LoweredVal { ty: aty, slot: dst, is_lval: false, is_ptr: false, is_never: false };
                }
            }
            let ev = lower_expr(ctx, mod_st, prog, *elem, elem_hint, Option::None);
            if ev.is_never {
                return LoweredVal::never();
            }
            let ety = match elem_hint { Option::Some(x) => x, Option::None => ev.ty };
            let cv = ctx.coerce_val(mod_st, prog, ev, ety, Option::None);
            let mv = ctx.materialize_val(mod_st, prog, cv, Option::None);
            let aty = mod_st.wl.tys.intern(MonoTy::Array(ety, n));
            let esz = mod_st.wl.tys.size_of(prog, ety);
            let eal = mod_st.wl.tys.align_of(prog, ety);
            let stride = mono_align_up(esz, eal);
            let dst = match dst_opt {
                Option::Some(d) => d,
                Option::None => ctx.alloc_ty_slot(mod_st, prog, aty),
            };
            if n > 0u64 && esz > 0u32 {
                let idx_s = ctx.alloc_slot(8u32, 8u32);
                ctx.code.emit_store_off(W::W64, 31u32, 31u32, idx_s);
                let lp = ctx.code.cur_word();
                ctx.code.emit_load_off(W::W64, 9u32, 31u32, idx_s);
                ctx.code.emit_mov_imm64_val(10u32, n);
                ctx.code.emit_cmp_reg(W::W64, 9u32, 10u32);
                let exit_ph = ctx.code.emit_b_cond_ph(A64CondX::Cs);
                ctx.code.emit_addr_off(11u32, 31u32, dst);
                ctx.code.emit_mov_imm64_val(12u32, stride as u64);
                ctx.code.push_res(encode_madd_msub(W::W64, false, 11u32, 9u32, 12u32, 11u32), "rep: madd");
                ctx.code.emit_memcpy_const(11u32, 0u32, 31u32, mv.slot, esz);
                ctx.code.emit_load_off(W::W64, 9u32, 31u32, idx_s);
                ctx.code.push_res(encode_add_sub_imm(W::W64, false, false, 9u32, 9u32, 1u32, false), "rep: inc");
                ctx.code.emit_store_off(W::W64, 9u32, 31u32, idx_s);
                let b_ph = ctx.code.emit_b_ph();
                ctx.code.patch_b(b_ph, lp);
                let dw = ctx.code.cur_word();
                ctx.code.patch_b_cond(exit_ph, A64CondX::Cs, dw);
            }
            LoweredVal { ty: aty, slot: dst, is_lval: false, is_ptr: false, is_never: false }
        }

        ExprKind::StructLit { path, fields, base } => {
            // Check if this is an enum struct variant (`Enum::Var { f: v }`) or a record struct (`S { f: v }`)
            let mut enum_var_opt = try_match_expected_enum_ctor(mod_st, prog, fidx, path, expected_ty);
            if enum_var_opt.is_none() && path.segs.len() >= 2usize {
                enum_var_opt = mod_st.wl.resolve_enum_variant(
                    prog, fidx, path, ctx.self_ty, &ctx.ty_subst, &ctx.const_subst,
                );
            }
            if let Option::Some((ety, vidx)) = enum_var_opt {
                mod_st.wl.tys.ensure_layout(prog, ety);
                let dst = match dst_opt {
                    Option::Some(d) => d,
                    Option::None => ctx.alloc_ty_slot(mod_st, prog, ety),
                };
                let discr = mod_st.wl.tys.layouts[ety as usize].variants[vidx].discr;
                ctx.code.emit_mov_imm64_val(9u32, discr);
                ctx.code.emit_store_off(enum_tag_store_w(&mod_st.wl.tys, ety, vidx), 9u32, 31u32, dst);
                for fi in 0usize..fields.len() {
                    if let FieldInitAst::Field { is_ghost, name, value, .. } = &fields[fi] {
                        if *is_ghost {
                            continue;
                        }
                        let fnm = mono_span_ident(src, *name);
                        let n_vf = mod_st.wl.tys.layouts[ety as usize].variants[vidx].fields.len();
                        for lfi in 0usize..n_vf {
                            if mod_st.wl.tys.layouts[ety as usize].variants[vidx].fields[lfi].name.as_str()
                                == fnm.as_str()
                            {
                                let foff = mod_st.wl.tys.layouts[ety as usize].variants[vidx].fields[lfi].offset;
                                let fty = mod_st.wl.tys.layouts[ety as usize].variants[vidx].fields[lfi].ty;
                                let fv = match *value {
                                    Option::Some(veid) => {
                                        lower_expr(ctx, mod_st, prog, veid, Option::Some(fty), Option::Some(dst + foff))
                                    }
                                    Option::None => match ctx.lookup_local(fnm.as_str()) {
                                        Option::Some((lt, ls, lp)) => {
                                            LoweredVal { ty: lt, slot: ls, is_lval: true, is_ptr: lp, is_never: false }
                                        }
                                        Option::None => LoweredVal::unit(),
                                    },
                                };
                                if fv.is_never {
                                    return LoweredVal::never();
                                }
                                let cv = ctx.coerce_val(mod_st, prog, fv, fty, Option::Some(dst + foff));
                                ctx.emit_copy_val_to_slot(mod_st, prog, cv, dst + foff);
                                break;
                            }
                        }
                    }
                }
                return LoweredVal { ty: ety, slot: dst, is_lval: false, is_ptr: false, is_never: false };
            }

            // Record struct literal
            let mut sty: u32 = TY_UNIT;
            let mut resolved = false;
            if let Option::Some(exp) = expected_ty {
                if path.segs.len() > 0usize {
                    let last = mono_path_seg_str(src, path.segs[path.segs.len() - 1usize].kind);
                    if last.as_str() == "Self" {
                        sty = exp;
                        resolved = true;
                    } else if let MonoTy::Struct { name, .. } = mod_st.wl.tys.get(exp) {
                        if name.as_str() == last.as_str() {
                            sty = exp;
                            resolved = true;
                        }
                    }
                }
            }
            if !resolved && path.segs.len() == 1usize {
                let head = mono_path_seg_str(src, path.segs[0usize].kind);
                if head.as_str() == "Self" {
                    if let Option::Some(st) = ctx.self_ty {
                        sty = st;
                        resolved = true;
                    }
                }
            }
            if !resolved {
                if let Option::Some(rt) = mod_st.wl.resolve_type_prefix_of_path(
                    prog,
                    fidx,
                    path,
                    path.segs.len(),
                    ctx.self_ty,
                    &ctx.ty_subst,
                    &ctx.const_subst,
                ) {
                    sty = rt;
                    resolved = true;
                }
            }
            if !resolved {
                let mut segs: Vec<String> = Vec::with_capacity(path.segs.len());
                for si in 0usize..path.segs.len() {
                    segs.push(mono_path_seg_str(src, path.segs[si].kind));
                }
                if let Option::Some((dm, dn)) = prog.resolve_path_item_under(&ctx.ty_subst, fidx, &segs) {
                    let dfk = join_two(dm.as_str(), dn.as_str());
                    let mut targs: Vec<u32> = Vec::new();
                    if let Option::Some(gargs) = &path.segs[path.segs.len() - 1usize].args {
                        for gi in 0usize..gargs.len() {
                            if let GenericArgAst::TypeOrRow(tids, _) = &gargs[gi] {
                                if tids.len() == 1usize {
                                    targs.push(resolve_type_ast(
                                        prog,
                                        &mut mod_st.wl.tys,
                                        fidx,
                                        tids[0usize],
                                        ctx.self_ty,
                                        &ctx.ty_subst,
                                        &ctx.const_subst,
                                    ));
                                }
                            }
                        }
                    }
                    if let Option::Some(t) = mod_st.wl.resolve_named_type(prog, dfk.as_str(), targs) {
                        sty = t;
                    }
                }
            }
            if mod_st.wl.struct_needs_targ_infer(prog, sty) {
                let mut pre_vals: Vec<(String, LoweredVal)> = Vec::with_capacity(fields.len());
                let mut pre_tys: Vec<(String, u32)> = Vec::with_capacity(fields.len());
                for fi in 0usize..fields.len() {
                    if let FieldInitAst::Field { is_ghost, name, value, .. } = &fields[fi] {
                        if *is_ghost {
                            continue;
                        }
                        let fnm = mono_span_ident(src, *name);
                        let fv = match *value {
                            Option::Some(veid) => lower_expr(ctx, mod_st, prog, veid, Option::None, Option::None),
                            Option::None => match ctx.lookup_local(fnm.as_str()) {
                                Option::Some((lt, ls, lp)) => {
                                    LoweredVal { ty: lt, slot: ls, is_lval: true, is_ptr: lp, is_never: false }
                                }
                                Option::None => LoweredVal::unit(),
                            },
                        };
                        if fv.is_never {
                            return LoweredVal::never();
                        }
                        pre_tys.push((fnm.clone(), fv.ty));
                        pre_vals.push((fnm, fv));
                    }
                }
                sty = mod_st.wl.infer_struct_lit_ty(prog, sty, &pre_tys);
                mod_st.wl.tys.ensure_layout(prog, sty);
                let dst = match dst_opt {
                    Option::Some(d) => d,
                    Option::None => ctx.alloc_ty_slot(mod_st, prog, sty),
                };
                if let Option::Some(base_eid) = *base {
                    let bv = lower_expr(ctx, mod_st, prog, base_eid, Option::Some(sty), Option::Some(dst));
                    if bv.is_never {
                        return LoweredVal::never();
                    }
                    ctx.emit_copy_val_to_slot(mod_st, prog, bv, dst);
                }
                let n_f = mod_st.wl.tys.layouts[sty as usize].fields.len();
                for pi in 0usize..pre_vals.len() {
                    let fnm = pre_vals[pi].0.as_str();
                    let fv = pre_vals[pi].1;
                    for lfi in 0usize..n_f {
                        if mod_st.wl.tys.layouts[sty as usize].fields[lfi].name.as_str() == fnm {
                            let foff = mod_st.wl.tys.layouts[sty as usize].fields[lfi].offset;
                            let fty = mod_st.wl.tys.layouts[sty as usize].fields[lfi].ty;
                            let cv = ctx.coerce_val(mod_st, prog, fv, fty, Option::Some(dst + foff));
                            ctx.emit_copy_val_to_slot(mod_st, prog, cv, dst + foff);
                            break;
                        }
                    }
                }
                return LoweredVal { ty: sty, slot: dst, is_lval: false, is_ptr: false, is_never: false };
            }
            mod_st.wl.tys.ensure_layout(prog, sty);
            let dst = match dst_opt {
                Option::Some(d) => d,
                Option::None => ctx.alloc_ty_slot(mod_st, prog, sty),
            };
            // Copy `..base` first if present!
            if let Option::Some(base_eid) = *base {
                let bv = lower_expr(ctx, mod_st, prog, base_eid, Option::Some(sty), Option::Some(dst));
                if bv.is_never {
                    return LoweredVal::never();
                }
                ctx.emit_copy_val_to_slot(mod_st, prog, bv, dst);
            }
            let n_f = mod_st.wl.tys.layouts[sty as usize].fields.len();
            for fi in 0usize..fields.len() {
                if let FieldInitAst::Field { is_ghost, name, value, .. } = &fields[fi] {
                    if *is_ghost {
                        continue;
                    }
                    let fnm = mono_span_ident(src, *name);
                    for lfi in 0usize..n_f {
                        if mod_st.wl.tys.layouts[sty as usize].fields[lfi].name.as_str() == fnm.as_str() {
                            let foff = mod_st.wl.tys.layouts[sty as usize].fields[lfi].offset;
                            let fty = mod_st.wl.tys.layouts[sty as usize].fields[lfi].ty;
                            let fv = match *value {
                                Option::Some(veid) => {
                                    lower_expr(ctx, mod_st, prog, veid, Option::Some(fty), Option::Some(dst + foff))
                                }
                                Option::None => match ctx.lookup_local(fnm.as_str()) {
                                    Option::Some((lt, ls, lp)) => {
                                        LoweredVal { ty: lt, slot: ls, is_lval: true, is_ptr: lp, is_never: false }
                                    }
                                    Option::None => LoweredVal::unit(),
                                },
                            };
                            if fv.is_never {
                                return LoweredVal::never();
                            }
                            let cv = ctx.coerce_val(mod_st, prog, fv, fty, Option::Some(dst + foff));
                            ctx.emit_copy_val_to_slot(mod_st, prog, cv, dst + foff);
                            break;
                        }
                    }
                }
            }
            LoweredVal { ty: sty, slot: dst, is_lval: false, is_ptr: false, is_never: false }
        }

        ExprKind::Field { base, member, .. } => {
            let bv = lower_expr(ctx, mod_st, prog, *base, Option::None, Option::None);
            if bv.is_never {
                return LoweredVal::never();
            }
            let fnm = mono_span_ident(src, *member);
            let Option::Some((foff, fty, derefs)) = mod_st.wl.resolve_field_access(prog, bv.ty, fnm.as_str()) else {
                let mut msg = String::from_str("a64_lower: unknown field .");
                msg.push_str(fnm.as_str());
                msg.push_str(" on ");
                msg.push_str(mod_st.wl.tys.type_key(bv.ty).as_str());
                msg.push_str(" in ");
                msg.push_str(prog.file_mod_path(fidx));
                ctx.code.set_err(msg.as_str());
                return LoweredVal::unit();
            };
            let derefed = adapt_method_receiver(ctx, mod_st, prog, bv, derefs, 0u8);
            project_val_field(ctx, derefed, foff, fty)
        }

        ExprKind::TupleIndex { base, index, .. } => {
            let bv = lower_expr(ctx, mod_st, prog, *base, Option::None, Option::None);
            if bv.is_never {
                return LoweredVal::never();
            }
            let mut idx_s = String::new();
            mono_push_u32_dec(&mut idx_s, *index);
            let Option::Some((foff, fty, derefs)) = mod_st.wl.resolve_field_access(prog, bv.ty, idx_s.as_str()) else {
                ctx.code.set_err("a64_lower: unknown tuple index");
                return LoweredVal::unit();
            };
            let derefed = adapt_method_receiver(ctx, mod_st, prog, bv, derefs, 0u8);
            project_val_field(ctx, derefed, foff, fty)
        }

        ExprKind::Call { callee, args } => {
            lower_call_expr(ctx, mod_st, prog, *callee, args, expected_ty, dst_opt)
        }

        ExprKind::MethodCall { receiver, method, turbofish, args, .. } => {
            lower_method_call_expr(ctx, mod_st, prog, *receiver, *method, turbofish, args, expected_ty, dst_opt)
        }

        ExprKind::Index { base, index } => {
            // Fast path: compile-time constant index into a `const` scalar array (e.g. `TABLE[0usize]`)
            if let Option::Some(c_idx) = eval_const_expr_at(prog, fidx, *index, TY_USIZE, ctx.self_ty, &ctx.const_subst) {
                if let Option::Some(be) = arena.exprs.get(*base) {
                    if let ExprKind::Path(tp) = &be.kind {
                        let mut csegs: Vec<String> = Vec::with_capacity(tp.segs.len());
                        for si in 0usize..tp.segs.len() {
                            csegs.push(mono_path_seg_str(src, tp.segs[si].kind));
                        }
                        if let Option::Some((cm, cn)) = prog.resolve_path_item_under(&ctx.ty_subst, fidx, &csegs) {
                            let fk = join_two(cm.as_str(), cn.as_str());
                            if let Option::Some((cf, ci)) = prog.consts.get(&fk) {
                                if let Option::Some(cit) = prog.file_arena(*cf).items.get(*ci) {
                                    if let ItemKind::Const(c) = &cit.kind {
                                        let empty_t: Vec<(String, u32)> = Vec::new();
                                        let empty_c: Vec<(String, u64)> = Vec::new();
                                        let cty = resolve_type_ast(prog, &mut mod_st.wl.tys, *cf, c.ty, Option::None, &empty_t, &empty_c);
                                        let mut et_opt: Option<u32> = Option::None;
                                        if let MonoTy::Array(et, n) = mod_st.wl.tys.get(cty) {
                                            if c_idx < *n && *et >= TY_BOOL && *et <= TY_ISIZE {
                                                et_opt = Option::Some(*et);
                                            }
                                        }
                                        if let Option::Some(et) = et_opt {
                                            if let Option::Some(ce) = prog.file_arena(*cf).exprs.get(c.value) {
                                                if let ExprKind::Array(elems) = &ce.kind {
                                                    if (c_idx as usize) < elems.len() {
                                                        if let Option::Some(val) = eval_const_expr_at(prog, *cf, elems[c_idx as usize], et, Option::None, &empty_c) {
                                                            let dst = match dst_opt {
                                                                Option::Some(d) => d,
                                                                Option::None => ctx.alloc_ty_slot(mod_st, prog, et),
                                                            };
                                                            ctx.code.emit_mov_imm64_val(9u32, val);
                                                            ctx.emit_store_scalar_slot(mod_st, prog, et, 9u32, dst);
                                                            return LoweredVal { ty: et, slot: dst, is_lval: false, is_ptr: false, is_never: false };
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            let bv = lower_expr(ctx, mod_st, prog, *base, Option::None, Option::None);
            if bv.is_never {
                return LoweredVal::never();
            }
            // Peel thin Ref/MutRef off base
            let mut cur = bv;
            if let Option::Some(inner) = mod_st.wl.tys.deref_inner(cur.ty) {
                cur = deref_val_once(ctx, cur, inner);
            }
            let mut elem_ty: u32 = TY_U8;
            let mut arr_len: u64 = 0u64;
            let mut base_kind: u8 = 255u8; // 0 = slice, 1 = array, 2 = Vec, 255 = Index trait
            match mod_st.wl.tys.get(cur.ty) {
                MonoTy::Slice(e) | MonoTy::MutSlice(e) => {
                    elem_ty = *e;
                    base_kind = 0u8;
                }
                MonoTy::Str => {
                    elem_ty = TY_U8;
                    base_kind = 0u8;
                }
                MonoTy::Array(e, n) => {
                    elem_ty = *e;
                    arr_len = *n;
                    base_kind = 1u8;
                }
                MonoTy::Struct { name, targs, .. } => {
                    if name.as_str() == "Vec" && targs.len() > 0usize {
                        elem_ty = targs[0usize];
                        base_kind = 2u8;
                    }
                }
                _ => {}
            }

            // Direct range slicing: `x[a..b]`, `x[..b]`, `x[a..]`, `x[..]`, `x[a..=b]`, `x[..=b]`
            if base_kind != 255u8 {
                let mut direct_range: Option<(Option<ExprId>, Option<ExprId>, bool)> = Option::None;
                if let Option::Some(iex) = arena.exprs.get(*index) {
                    if let ExprKind::Range { lo, hi, inclusive } = &iex.kind {
                        direct_range = Option::Some((*lo, *hi, *inclusive));
                    }
                }
                if let Option::Some((rlo, rhi, rinc)) = direct_range {
                    let start_slot = ctx.alloc_slot(8u32, 8u32);
                    if let Option::Some(le) = rlo {
                        let lv = lower_expr(ctx, mod_st, prog, le, Option::Some(TY_USIZE), Option::None);
                        if lv.is_never {
                            return LoweredVal::never();
                        }
                        ctx.emit_load_scalar(mod_st, prog, lv, 9u32);
                        ctx.code.emit_store_off(W::W64, 9u32, 31u32, start_slot);
                    } else {
                        ctx.code.emit_store_off(W::W64, 31u32, 31u32, start_slot);
                    }
                    let end_slot = ctx.alloc_slot(8u32, 8u32);
                    let has_hi = rhi.is_some();
                    if let Option::Some(he) = rhi {
                        let hv = lower_expr(ctx, mod_st, prog, he, Option::Some(TY_USIZE), Option::None);
                        if hv.is_never {
                            return LoweredVal::never();
                        }
                        ctx.emit_load_scalar(mod_st, prog, hv, 9u32);
                        if rinc {
                            ctx.code.push_res(encode_add_sub_imm(W::W64, false, false, 9u32, 9u32, 1u32, false), "ridx: inc");
                        }
                        ctx.code.emit_store_off(W::W64, 9u32, 31u32, end_slot);
                    }

                    // Load base ptr into x9 (and base len into x12 if hi is None)
                    if base_kind == 0u8 {
                        ctx.emit_addr_of_val(cur, 10u32);
                        ctx.code.emit_load_off(W::W64, 9u32, 10u32, 0u32);
                        if !has_hi {
                            ctx.code.emit_load_off(W::W64, 12u32, 10u32, 8u32);
                        }
                    } else if base_kind == 1u8 {
                        ctx.emit_addr_of_val(cur, 9u32);
                        if !has_hi {
                            ctx.code.emit_mov_imm64_val(12u32, arr_len);
                        }
                    } else {
                        mod_st.wl.tys.ensure_layout(prog, cur.ty);
                        let mut ptr_off: u32 = 0u32;
                        let mut len_off: u32 = 16u32;
                        for fi in 0usize..mod_st.wl.tys.layouts[cur.ty as usize].fields.len() {
                            let fnm = mod_st.wl.tys.layouts[cur.ty as usize].fields[fi].name.as_str();
                            if fnm == "ptr" {
                                ptr_off = mod_st.wl.tys.layouts[cur.ty as usize].fields[fi].offset;
                            } else if fnm == "len" {
                                len_off = mod_st.wl.tys.layouts[cur.ty as usize].fields[fi].offset;
                            }
                        }
                        ctx.emit_addr_of_val(cur, 10u32);
                        ctx.code.emit_load_off(W::W64, 9u32, 10u32, ptr_off);
                        if !has_hi {
                            ctx.code.emit_load_off(W::W64, 12u32, 10u32, len_off);
                        }
                    }
                    ctx.code.emit_load_off(W::W64, 11u32, 31u32, start_slot);
                    if has_hi {
                        ctx.code.emit_load_off(W::W64, 12u32, 31u32, end_slot);
                    }
                    let esz = mod_st.wl.tys.size_of(prog, elem_ty);
                    let sl_ty = if cur.ty == TY_STR {
                        TY_STR
                    } else {
                        mod_st.wl.tys.intern(MonoTy::Slice(elem_ty))
                    };
                    let dst = match dst_opt {
                        Option::Some(d) => d,
                        Option::None => ctx.alloc_slot(16u32, 8u32),
                    };
                    if esz > 0u32 {
                        emit_inline_ptr_offset(&mut ctx.code, 9u32, 9u32, 11u32, esz, false);
                    }
                    ctx.code.push_res(encode_alu_reg(W::W64, Bin::Sub, false, 12u32, 12u32, 11u32), "ridx: len");
                    ctx.code.emit_store_off(W::W64, 9u32, 31u32, dst);
                    ctx.code.emit_store_off(W::W64, 12u32, 31u32, dst + 8u32);
                    return LoweredVal { ty: sl_ty, slot: dst, is_lval: false, is_ptr: false, is_never: false };
                }
            }

            let iv = lower_expr(ctx, mod_st, prog, *index, Option::Some(TY_USIZE), Option::None);
            if iv.is_never {
                return LoweredVal::never();
            }
            // Check if index is a Range<usize> value -> sub-slice!
            let mut is_range_idx = false;
            if let MonoTy::Struct { name, .. } = mod_st.wl.tys.get(iv.ty) {
                if name.as_str() == "Range" {
                    is_range_idx = true;
                }
            }

            if base_kind == 255u8 {
                // General `Index::index(&self, idx) -> &Output` dispatch (e.g., `Arena<T>[id]`, `Radix<T>[i]`)
                let mut idx_args: Vec<u32> = Vec::with_capacity(1usize);
                idx_args.push(iv.ty);
                if let Option::Some(rm) = mod_st.wl.resolve_method_call(
                    prog,
                    fidx,
                    cur.ty,
                    "index",
                    &Option::None,
                    ctx.self_ty,
                    &ctx.ty_subst,
                    &ctx.const_subst,
                    &idx_args,
                ) {
                    let adapted_recv = adapt_method_receiver(ctx, mod_st, prog, cur, rm.deref_steps, rm.auto_ref);
                    let mut call_args: Vec<LoweredVal> = Vec::with_capacity(2usize);
                    call_args.push(adapted_recv);
                    call_args.push(iv);
                    let ref_res = emit_direct_or_inline_call(
                        ctx,
                        mod_st,
                        prog,
                        rm.inst_idx,
                        call_args.as_slice(),
                        Option::None,
                    );
                    if let Option::Some(out_ty) = mod_st.wl.tys.deref_inner(ref_res.ty) {
                        return deref_val_once(ctx, ref_res, out_ty);
                    }
                    return ref_res;
                }
                let mut msg = String::from_str("a64_lower: unsupported index on ");
                msg.push_str(mod_st.wl.tys.type_key(cur.ty).as_str());
                ctx.code.set_err(msg.as_str());
                return LoweredVal::unit();
            }

            let esz = mod_st.wl.tys.size_of(prog, elem_ty);

            // Load base element pointer into x9
            if base_kind == 0u8 {
                ctx.emit_addr_of_val(cur, 9u32);
                ctx.code.emit_load_off(W::W64, 9u32, 9u32, 0u32); // slice.ptr
            } else if base_kind == 1u8 {
                ctx.emit_addr_of_val(cur, 9u32); // &array[0]
            } else {
                mod_st.wl.tys.ensure_layout(prog, cur.ty);
                let mut ptr_off: u32 = 0u32;
                for fi in 0usize..mod_st.wl.tys.layouts[cur.ty as usize].fields.len() {
                    if mod_st.wl.tys.layouts[cur.ty as usize].fields[fi].name.as_str() == "ptr" {
                        ptr_off = mod_st.wl.tys.layouts[cur.ty as usize].fields[fi].offset;
                    }
                }
                ctx.emit_addr_of_val(cur, 9u32);
                ctx.code.emit_load_off(W::W64, 9u32, 9u32, ptr_off);
            }

            if is_range_idx {
                let sl_ty = if cur.ty == TY_STR {
                    TY_STR
                } else {
                    mod_st.wl.tys.intern(MonoTy::Slice(elem_ty))
                };
                let dst = match dst_opt {
                    Option::Some(d) => d,
                    Option::None => ctx.alloc_slot(16u32, 8u32),
                };
                ctx.emit_addr_of_val(iv, 10u32);
                ctx.code.emit_load_off(W::W64, 11u32, 10u32, 0u32); // start
                ctx.code.emit_load_off(W::W64, 12u32, 10u32, 8u32); // end
                if esz > 0u32 {
                    ctx.code.emit_mov_imm64_val(13u32, esz as u64);
                    ctx.code.push_res(encode_madd_msub(W::W64, false, 9u32, 11u32, 13u32, 9u32), "ridx: ptr");
                }
                ctx.code.push_res(encode_alu_reg(W::W64, Bin::Sub, false, 12u32, 12u32, 11u32), "ridx: len");
                ctx.code.emit_store_off(W::W64, 9u32, 31u32, dst);
                ctx.code.emit_store_off(W::W64, 12u32, 31u32, dst + 8u32);
                return LoweredVal { ty: sl_ty, slot: dst, is_lval: false, is_ptr: false, is_never: false };
            }

            // Scalar index: compute `elem_ptr = x9 + idx * esz`
            ctx.emit_load_scalar(mod_st, prog, iv, 10u32);
            emit_inline_ptr_offset(&mut ctx.code, 11u32, 9u32, 10u32, esz, false);
            let ps = ctx.alloc_slot(8u32, 8u32);
            ctx.code.emit_store_off(W::W64, 11u32, 31u32, ps);
            LoweredVal { ty: elem_ty, slot: ps, is_lval: true, is_ptr: true, is_never: false }
        }

        ExprKind::Try(inner) => {
            let sv = lower_expr(ctx, mod_st, prog, *inner, Option::None, Option::None);
            if sv.is_never {
                return LoweredVal::never();
            }
            mod_st.wl.tys.ensure_layout(prog, sv.ty);
            let mut ok_idx: Option<usize> = Option::None;
            let mut err_idx: Option<usize> = Option::None;
            let n_vars = mod_st.wl.tys.layouts[sv.ty as usize].variants.len();
            for vi in 0usize..n_vars {
                let vn = mod_st.wl.tys.layouts[sv.ty as usize].variants[vi].name.as_str();
                if vn == "Ok" || vn == "Some" {
                    ok_idx = Option::Some(vi);
                } else if vn == "Err" || vn == "None" {
                    err_idx = Option::Some(vi);
                }
            }
            let (Option::Some(oi), Option::Some(ei)) = (ok_idx, err_idx) else {
                return sv;
            };
            let ok_discr = mod_st.wl.tys.layouts[sv.ty as usize].variants[oi].discr;
            let ok_ty = if mod_st.wl.tys.layouts[sv.ty as usize].variants[oi].fields.len() > 0usize {
                mod_st.wl.tys.layouts[sv.ty as usize].variants[oi].fields[0usize].ty
            } else {
                TY_UNIT
            };
            let ok_off = if mod_st.wl.tys.layouts[sv.ty as usize].variants[oi].fields.len() > 0usize {
                mod_st.wl.tys.layouts[sv.ty as usize].variants[oi].fields[0usize].offset
            } else {
                0u32
            };

            ctx.emit_addr_of_val(sv, 9u32);
            ctx.code.emit_load_off(W::W32, 10u32, 9u32, 0u32);
            ctx.code.emit_mov_imm64_val(11u32, ok_discr);
            ctx.code.emit_cmp_reg(W::W32, 10u32, 11u32);
            let ok_ph = ctx.code.emit_b_cond_ph(A64CondX::Eq);

            // Err/None path: construct `ctx.ret_ty`'s Err/None variant and return!
            mod_st.wl.tys.ensure_layout(prog, ctx.ret_ty);
            let ret_slot = ctx.alloc_ty_slot(mod_st, prog, ctx.ret_ty);
            let mut ret_err_discr: u64 = mod_st.wl.tys.layouts[sv.ty as usize].variants[ei].discr;
            let mut ret_err_off: u32 = 0u32;
            for rvi in 0usize..mod_st.wl.tys.layouts[ctx.ret_ty as usize].variants.len() {
                let rvn = mod_st.wl.tys.layouts[ctx.ret_ty as usize].variants[rvi].name.as_str();
                if rvn == "Err" || rvn == "None" {
                    ret_err_discr = mod_st.wl.tys.layouts[ctx.ret_ty as usize].variants[rvi].discr;
                    if mod_st.wl.tys.layouts[ctx.ret_ty as usize].variants[rvi].fields.len() > 0usize {
                        ret_err_off = mod_st.wl.tys.layouts[ctx.ret_ty as usize].variants[rvi].fields[0usize].offset;
                    }
                }
            }
            ctx.code.emit_mov_imm64_val(9u32, ret_err_discr);
            ctx.code.emit_store_off(W::W32, 9u32, 31u32, ret_slot);
            if mod_st.wl.tys.layouts[sv.ty as usize].variants[ei].fields.len() > 0usize {
                let err_off = mod_st.wl.tys.layouts[sv.ty as usize].variants[ei].fields[0usize].offset;
                let err_ty = mod_st.wl.tys.layouts[sv.ty as usize].variants[ei].fields[0usize].ty;
                let ev = project_val_field(ctx, sv, err_off, err_ty);
                ctx.emit_copy_val_to_slot(mod_st, prog, ev, ret_slot + ret_err_off);
            }
            ctx.emit_fail_pops_down_to(0usize);
            ctx.emit_defers_down_to(mod_st, prog, 0usize);
            ctx.emit_return_val(
                mod_st,
                prog,
                LoweredVal { ty: ctx.ret_ty, slot: ret_slot, is_lval: false, is_ptr: false, is_never: false },
            );

            // Ok/Some path
            let ok_w = ctx.code.cur_word();
            ctx.code.patch_b_cond(ok_ph, A64CondX::Eq, ok_w);
            if ok_ty == TY_UNIT {
                LoweredVal::unit()
            } else {
                let ov = project_val_field(ctx, sv, ok_off, ok_ty);
                ctx.materialize_val(mod_st, prog, ov, dst_opt)
            }
        }

        ExprKind::Unary { op, operand } => match op {
            UnOp::Neg => {
                let v = lower_expr(ctx, mod_st, prog, *operand, expected_ty, Option::None);
                if v.is_never {
                    return LoweredVal::never();
                }
                let dst = match dst_opt {
                    Option::Some(d) => d,
                    Option::None => ctx.alloc_ty_slot(mod_st, prog, v.ty),
                };
                ctx.emit_load_scalar(mod_st, prog, v, 9u32);
                let w = alu_w_for_ty(&mod_st.wl.tys, v.ty);
                ctx.code.push_res(encode_alu_reg(w, Bin::Sub, false, 9u32, 31u32, 9u32), "uneg: sub");
                emit_norm_scalar(&mut ctx.code, &mod_st.wl.tys, v.ty, 9u32);
                ctx.emit_store_scalar_slot(mod_st, prog, v.ty, 9u32, dst);
                LoweredVal { ty: v.ty, slot: dst, is_lval: false, is_ptr: false, is_never: false }
            }
            UnOp::Not => {
                let v = lower_expr(ctx, mod_st, prog, *operand, expected_ty, Option::None);
                if v.is_never {
                    return LoweredVal::never();
                }
                let dst = match dst_opt {
                    Option::Some(d) => d,
                    Option::None => ctx.alloc_ty_slot(mod_st, prog, v.ty),
                };
                ctx.emit_load_scalar(mod_st, prog, v, 9u32);
                if v.ty == TY_BOOL {
                    ctx.code.emit_cmp_imm(W::W32, 9u32, 0u32);
                    ctx.code.emit_cset(9u32, A64CondX::Eq);
                } else {
                    let w = alu_w_for_ty(&mod_st.wl.tys, v.ty);
                    ctx.code.push_res(encode_movn(w, 10u32, 0u16, 0u32), "unot: movn");
                    ctx.code.push_res(encode_alu_reg(w, Bin::Xor, false, 9u32, 9u32, 10u32), "unot: eor");
                    emit_norm_scalar(&mut ctx.code, &mod_st.wl.tys, v.ty, 9u32);
                }
                ctx.emit_store_scalar_slot(mod_st, prog, v.ty, 9u32, dst);
                LoweredVal { ty: v.ty, slot: dst, is_lval: false, is_ptr: false, is_never: false }
            }
            UnOp::Deref => {
                let v = lower_expr(ctx, mod_st, prog, *operand, Option::None, Option::None);
                if v.is_never {
                    return LoweredVal::never();
                }
                match mod_st.wl.tys.deref_inner(v.ty) {
                    Option::Some(inner) => deref_val_once(ctx, v, inner),
                    Option::None => {
                        // Box<T> deref
                        if let MonoTy::Struct { name, targs, .. } = mod_st.wl.tys.get(v.ty) {
                            if name.as_str() == "Box" && targs.len() > 0usize {
                                let inner = targs[0usize];
                                return adapt_method_receiver(ctx, mod_st, prog, v, 1u32, 0u8);
                            }
                        }
                        v
                    }
                }
            }
            UnOp::Ref | UnOp::RefMut => {
                let is_mut = match op { UnOp::RefMut => true, _ => false };
                let inner_exp: Option<u32> = match expected_ty {
                    Option::Some(et) => mod_st.wl.tys.deref_inner(et),
                    Option::None => Option::None,
                };
                let v = lower_expr(ctx, mod_st, prog, *operand, inner_exp, Option::None);
                if v.is_never {
                    return LoweredVal::never();
                }
                // `&slice` / `&str` stays fat slice when `expected_ty` is fat slice
                if mod_st.wl.tys.is_fat_slice(v.ty) {
                    if let Option::Some(et) = expected_ty {
                        if mod_st.wl.tys.is_fat_slice(et) {
                            return ctx.coerce_val(mod_st, prog, v, et, dst_opt);
                        }
                    }
                    // Still return fat slice for `&s` on `s: &str` unless explicit `&&str`
                    if expected_ty.is_none() {
                        return v;
                    }
                }
                // `&[T; N]` with expected `&[T]` -> construct fat slice directly
                if let MonoTy::Array(elem, count) = mod_st.wl.tys.get(v.ty) {
                    let e = *elem;
                    let n = *count;
                    if let Option::Some(et) = expected_ty {
                        if mod_st.wl.tys.is_fat_slice(et) {
                            let dst = match dst_opt {
                                Option::Some(d) => d,
                                Option::None => ctx.alloc_slot(16u32, 8u32),
                            };
                            if n == 0u64 {
                                ctx.code.emit_mov_imm64_val(9u32, 16u64);
                            } else {
                                ctx.emit_addr_of_val(v, 9u32);
                            }
                            ctx.code.emit_store_off(W::W64, 9u32, 31u32, dst);
                            ctx.code.emit_mov_imm64_val(10u32, n);
                            ctx.code.emit_store_off(W::W64, 10u32, 31u32, dst + 8u32);
                            return LoweredVal { ty: et, slot: dst, is_lval: false, is_ptr: false, is_never: false };
                        }
                    }
                    let _ = e;
                }
                let ref_ty = if is_mut {
                    mod_st.wl.tys.intern(MonoTy::MutRef(v.ty))
                } else {
                    mod_st.wl.tys.intern(MonoTy::Ref(v.ty))
                };
                let dst = match dst_opt {
                    Option::Some(d) => d,
                    Option::None => ctx.alloc_slot(8u32, 8u32),
                };
                ctx.emit_addr_of_val(v, 9u32);
                ctx.code.emit_store_off(W::W64, 9u32, 31u32, dst);
                LoweredVal { ty: ref_ty, slot: dst, is_lval: false, is_ptr: false, is_never: false }
            }
        },

        ExprKind::Binary { op, lhs, rhs } => {
            // Short-circuit `&&` and `||`
            if *op == BinOp::And {
                let dst = match dst_opt { Option::Some(d) => d, Option::None => ctx.alloc_slot(1u32, 1u32) };
                let lv = lower_expr(ctx, mod_st, prog, *lhs, Option::Some(TY_BOOL), Option::None);
                if lv.is_never {
                    return LoweredVal::never();
                }
                ctx.emit_load_scalar(mod_st, prog, lv, 9u32);
                let false_ph = ctx.code.emit_cbz_ph(W::W32, false, 9u32);
                let rv = lower_expr(ctx, mod_st, prog, *rhs, Option::Some(TY_BOOL), Option::None);
                if !rv.is_never {
                    ctx.emit_load_scalar(mod_st, prog, rv, 9u32);
                    ctx.emit_store_scalar_slot(mod_st, prog, TY_BOOL, 9u32, dst);
                }
                let end_ph = ctx.code.emit_b_ph();
                let fw = ctx.code.cur_word();
                ctx.code.patch_cbz(false_ph, W::W32, false, 9u32, fw);
                ctx.code.emit_mov_imm64_val(9u32, 0u64);
                ctx.emit_store_scalar_slot(mod_st, prog, TY_BOOL, 9u32, dst);
                let ew = ctx.code.cur_word();
                ctx.code.patch_b(end_ph, ew);
                return LoweredVal { ty: TY_BOOL, slot: dst, is_lval: false, is_ptr: false, is_never: false };
            }
            if *op == BinOp::Or {
                let dst = match dst_opt { Option::Some(d) => d, Option::None => ctx.alloc_slot(1u32, 1u32) };
                let lv = lower_expr(ctx, mod_st, prog, *lhs, Option::Some(TY_BOOL), Option::None);
                if lv.is_never {
                    return LoweredVal::never();
                }
                ctx.emit_load_scalar(mod_st, prog, lv, 9u32);
                let true_ph = ctx.code.emit_cbz_ph(W::W32, true, 9u32);
                let rv = lower_expr(ctx, mod_st, prog, *rhs, Option::Some(TY_BOOL), Option::None);
                if !rv.is_never {
                    ctx.emit_load_scalar(mod_st, prog, rv, 9u32);
                    ctx.emit_store_scalar_slot(mod_st, prog, TY_BOOL, 9u32, dst);
                }
                let end_ph = ctx.code.emit_b_ph();
                let tw = ctx.code.cur_word();
                ctx.code.patch_cbz(true_ph, W::W32, true, 9u32, tw);
                ctx.code.emit_mov_imm64_val(9u32, 1u64);
                ctx.emit_store_scalar_slot(mod_st, prog, TY_BOOL, 9u32, dst);
                let ew = ctx.code.cur_word();
                ctx.code.patch_b(end_ph, ew);
                return LoweredVal { ty: TY_BOOL, slot: dst, is_lval: false, is_ptr: false, is_never: false };
            }

            let is_cmp = match op {
                BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => true,
                _ => false,
            };
            let lhs_exp = if is_cmp { Option::None } else { expected_ty };
            let lv = lower_expr(ctx, mod_st, prog, *lhs, lhs_exp, Option::None);
            if lv.is_never {
                return LoweredVal::never();
            }
            // Fast path: `#[derive(Eq)]` enum compared directly against a 0-field unit variant!
            // Compares only the discriminant inline (3 insns, zero 56B temp, zero `bl _derive_eq`).
            if *op == BinOp::Eq || *op == BinOp::Ne {
                let mut rhs_peeled = *rhs;
                let mut cmp_base = lv;
                if let Option::Some(inner_l) = mod_st.wl.tys.deref_inner(lv.ty) {
                    if let Option::Some(re) = arena.exprs.get(*rhs) {
                        if let ExprKind::Unary { op: UnOp::Ref, operand } = &re.kind {
                            rhs_peeled = *operand;
                            cmp_base = deref_val_once(ctx, lv, inner_l);
                        }
                    }
                }
                if let MonoTy::Enum { mod_path: _, name: _, .. } = mod_st.wl.tys.get(cmp_base.ty) {
                    if !is_fieldless_enum(mod_st, prog, cmp_base.ty) {
                        if let Option::Some(re) = arena.exprs.get(rhs_peeled) {
                            if let ExprKind::Path(ep) = &re.kind {
                                if let Option::Some((v_ety, vi)) = mod_st.wl.resolve_enum_variant(
                                    prog,
                                    fidx,
                                    ep,
                                    ctx.self_ty,
                                    &ctx.ty_subst,
                                    &ctx.const_subst,
                                ) {
                                    if v_ety == cmp_base.ty {
                                        mod_st.wl.tys.ensure_layout(prog, v_ety);
                                        let is_unit_v = vi < mod_st.wl.tys.layouts[v_ety as usize].variants.len()
                                            && mod_st.wl.tys.layouts[v_ety as usize].variants[vi].fields.len() == 0usize
                                            && mod_st.wl.tys.layouts[v_ety as usize].variants[vi].payload_size == 0u32;
                                        let tsz = mod_st.wl.tys.layouts[v_ety as usize].tag_size;
                                        if is_unit_v && (tsz == 1u32 || tsz == 2u32 || tsz == 4u32) {
                                            let ref_ty = mod_st.wl.tys.intern(MonoTy::Ref(v_ety));
                                            let mut eq_args: Vec<u32> = Vec::with_capacity(1usize);
                                            eq_args.push(ref_ty);
                                            if let Option::Some(rm) = mod_st.wl.resolve_method_call(
                                                prog,
                                                fidx,
                                                v_ety,
                                                "eq",
                                                &Option::None,
                                                ctx.self_ty,
                                                &ctx.ty_subst,
                                                &ctx.const_subst,
                                                &eq_args,
                                            ) {
                                                if mod_st.wl.insts[rm.inst_idx].is_derived_eq {
                                                    let discr = u32::truncate(mod_st.wl.tys.layouts[v_ety as usize].variants[vi].discr);
                                                    let dst = match dst_opt { Option::Some(d) => d, Option::None => ctx.alloc_slot(1u32, 1u32) };
                                                    let tw = if tsz == 1u32 { W::W8 } else if tsz == 2u32 { W::W16 } else { W::W32 };
                                                    ctx.emit_addr_of_val(cmp_base, 9u32);
                                                    ctx.code.emit_load_off(tw, 9u32, 9u32, 0u32);
                                                    if discr < 4096u32 {
                                                        ctx.code.emit_cmp_imm(W::W32, 9u32, discr);
                                                    } else {
                                                        ctx.code.emit_mov_imm64_val(10u32, discr as u64);
                                                        ctx.code.emit_cmp_reg(W::W32, 9u32, 10u32);
                                                    }
                                                    ctx.code.emit_cset(9u32, if *op == BinOp::Eq { A64CondX::Eq } else { A64CondX::Ne });
                                                    ctx.emit_store_scalar_slot(mod_st, prog, TY_BOOL, 9u32, dst);
                                                    return LoweredVal { ty: TY_BOOL, slot: dst, is_lval: false, is_ptr: false, is_never: false };
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            let rhs_exp = match op {
                BinOp::Shl | BinOp::Shr => Option::Some(TY_U32),
                _ => Option::Some(lv.ty),
            };
            let rv = lower_expr(ctx, mod_st, prog, *rhs, rhs_exp, Option::None);
            if rv.is_never {
                return LoweredVal::never();
            }

            // Equality / inequality on non-scalars (`&str`, structs, enums, slices, refs)
            if *op == BinOp::Eq || *op == BinOp::Ne {
                // Unwrap `&T == &T`
                let mut a_val = lv;
                let mut b_val = rv;
                if let Option::Some(ia) = mod_st.wl.tys.deref_inner(a_val.ty) {
                    if let Option::Some(ib) = mod_st.wl.tys.deref_inner(b_val.ty) {
                        if ia == ib {
                            a_val = deref_val_once(ctx, a_val, ia);
                            b_val = deref_val_once(ctx, b_val, ib);
                        }
                    }
                }
                if a_val.ty == TY_STR {
                    let dst = match dst_opt { Option::Some(d) => d, Option::None => ctx.alloc_slot(1u32, 1u32) };
                    ctx.emit_addr_of_val(a_val, 9u32);
                    ctx.emit_addr_of_val(b_val, 10u32);
                    ctx.code.emit_load_off(W::W64, 11u32, 9u32, 8u32);
                    ctx.code.emit_load_off(W::W64, 12u32, 10u32, 8u32);
                    ctx.code.emit_cmp_reg(W::W64, 11u32, 12u32);
                    let ne_ph = ctx.code.emit_b_cond_ph(A64CondX::Ne);
                    let zero_ph = ctx.code.emit_cbz_ph(W::W64, false, 11u32);
                    ctx.code.emit_load_off(W::W64, 0u32, 9u32, 0u32);
                    ctx.code.emit_load_off(W::W64, 1u32, 10u32, 0u32);
                    ctx.code.emit_mov_reg_val(W::W64, 2u32, 11u32);
                    ctx.code.emit_bl_ext(EXT_MEMCMP);
                    ctx.code.emit_cmp_imm(W::W32, 0u32, 0u32);
                    ctx.code.emit_cset(9u32, if *op == BinOp::Eq { A64CondX::Eq } else { A64CondX::Ne });
                    let done1 = ctx.code.emit_b_ph();
                    let zw = ctx.code.cur_word();
                    ctx.code.patch_cbz(zero_ph, W::W64, false, 11u32, zw);
                    ctx.code.emit_mov_imm64_val(9u32, if *op == BinOp::Eq { 1u64 } else { 0u64 });
                    let done2 = ctx.code.emit_b_ph();
                    let new_w = ctx.code.cur_word();
                    ctx.code.patch_b_cond(ne_ph, A64CondX::Ne, new_w);
                    ctx.code.emit_mov_imm64_val(9u32, if *op == BinOp::Eq { 0u64 } else { 1u64 });
                    let end_w = ctx.code.cur_word();
                    ctx.code.patch_b(done1, end_w);
                    ctx.code.patch_b(done2, end_w);
                    ctx.emit_store_scalar_slot(mod_st, prog, TY_BOOL, 9u32, dst);
                    return LoweredVal { ty: TY_BOOL, slot: dst, is_lval: false, is_ptr: false, is_never: false };
                }
                let is_simple_scalar = mod_st.wl.tys.is_int(a_val.ty)
                    || a_val.ty == TY_BOOL
                    || a_val.ty == TY_CHAR
                    || mod_st.wl.tys.is_ref_or_ptr(a_val.ty)
                    || is_fieldless_enum(mod_st, prog, a_val.ty);
                if !is_simple_scalar {
                    let ref_ty = mod_st.wl.tys.intern(MonoTy::Ref(a_val.ty));
                    let mut eq_args: Vec<u32> = Vec::with_capacity(1usize);
                    eq_args.push(ref_ty);
                    if let Option::Some(rm) = mod_st.wl.resolve_method_call(
                        prog,
                        fidx,
                        a_val.ty,
                        "eq",
                        &Option::None,
                        ctx.self_ty,
                        &ctx.ty_subst,
                        &ctx.const_subst,
                        &eq_args,
                    ) {
                        let pa = adapt_method_receiver(ctx, mod_st, prog, a_val, rm.deref_steps, rm.auto_ref);
                        let pb = adapt_method_receiver(ctx, mod_st, prog, b_val, rm.deref_steps, 1u8);
                        let mut call_args: Vec<LoweredVal> = Vec::with_capacity(2usize);
                        call_args.push(pa);
                        call_args.push(pb);
                        let eq_res = emit_direct_or_inline_call(
                            ctx,
                            mod_st,
                            prog,
                            rm.inst_idx,
                            call_args.as_slice(),
                            dst_opt,
                        );
                        if *op == BinOp::Ne {
                            ctx.emit_load_scalar(mod_st, prog, eq_res, 9u32);
                            ctx.code.emit_cmp_imm(W::W32, 9u32, 0u32);
                            ctx.code.emit_cset(9u32, A64CondX::Eq);
                            ctx.emit_store_scalar_slot(mod_st, prog, TY_BOOL, 9u32, eq_res.slot);
                        }
                        return eq_res;
                    }
                }
            }

            // Ordering comparisons (`<`, `<=`, `>`, `>=`) on non-scalars via `Ord::cmp`
            if *op == BinOp::Lt || *op == BinOp::Le || *op == BinOp::Gt || *op == BinOp::Ge {
                let mut a_val = lv;
                let mut b_val = rv;
                if let Option::Some(ia) = mod_st.wl.tys.deref_inner(a_val.ty) {
                    if let Option::Some(ib) = mod_st.wl.tys.deref_inner(b_val.ty) {
                        if ia == ib {
                            a_val = deref_val_once(ctx, a_val, ia);
                            b_val = deref_val_once(ctx, b_val, ib);
                        }
                    }
                }
                let is_simple_scalar = mod_st.wl.tys.is_int(a_val.ty)
                    || a_val.ty == TY_BOOL
                    || a_val.ty == TY_CHAR
                    || mod_st.wl.tys.is_ref_or_ptr(a_val.ty)
                    || is_fieldless_enum(mod_st, prog, a_val.ty);
                if !is_simple_scalar {
                    let ref_ty = mod_st.wl.tys.intern(MonoTy::Ref(a_val.ty));
                    let mut cmp_args: Vec<u32> = Vec::with_capacity(1usize);
                    cmp_args.push(ref_ty);
                    if let Option::Some(rm) = mod_st.wl.resolve_method_call(
                        prog,
                        fidx,
                        a_val.ty,
                        "cmp",
                        &Option::None,
                        ctx.self_ty,
                        &ctx.ty_subst,
                        &ctx.const_subst,
                        &cmp_args,
                    ) {
                        let pa = adapt_method_receiver(ctx, mod_st, prog, a_val, rm.deref_steps, rm.auto_ref);
                        let pb = adapt_method_receiver(ctx, mod_st, prog, b_val, rm.deref_steps, 1u8);
                        let mut call_args: Vec<LoweredVal> = Vec::with_capacity(2usize);
                        call_args.push(pa);
                        call_args.push(pb);
                        let cmp_res = emit_direct_or_inline_call(
                            ctx,
                            mod_st,
                            prog,
                            rm.inst_idx,
                            call_args.as_slice(),
                            Option::None,
                        );
                        let dst = match dst_opt { Option::Some(d) => d, Option::None => ctx.alloc_slot(1u32, 1u32) };
                        ctx.emit_load_scalar(mod_st, prog, cmp_res, 9u32);
                        // Ordering: Less = 0, Equal = 1, Greater = 2
                        if *op == BinOp::Lt {
                            ctx.code.emit_cmp_imm(W::W32, 9u32, 0u32);
                            ctx.code.emit_cset(9u32, A64CondX::Eq);
                        } else if *op == BinOp::Le {
                            ctx.code.emit_cmp_imm(W::W32, 9u32, 2u32);
                            ctx.code.emit_cset(9u32, A64CondX::Ne);
                        } else if *op == BinOp::Gt {
                            ctx.code.emit_cmp_imm(W::W32, 9u32, 2u32);
                            ctx.code.emit_cset(9u32, A64CondX::Eq);
                        } else {
                            ctx.code.emit_cmp_imm(W::W32, 9u32, 0u32);
                            ctx.code.emit_cset(9u32, A64CondX::Ne);
                        }
                        ctx.emit_store_scalar_slot(mod_st, prog, TY_BOOL, 9u32, dst);
                        return LoweredVal { ty: TY_BOOL, slot: dst, is_lval: false, is_ptr: false, is_never: false };
                    }
                }
            }

            // Standard scalar binary op (load rhs -> x10 first so immediately-prior x9 forwards cleanly!)
            let res_ty = if is_cmp { TY_BOOL } else { lv.ty };
            let dst = match dst_opt {
                Option::Some(d) => d,
                Option::None => ctx.alloc_ty_slot(mod_st, prog, res_ty),
            };
            ctx.emit_load_scalar(mod_st, prog, rv, 10u32);
            ctx.emit_load_scalar(mod_st, prog, lv, 9u32);
            let cmp_ty = if is_fieldless_enum(mod_st, prog, lv.ty) { TY_U32 } else { lv.ty };
            emit_scalar_binop(&mut ctx.code, &mod_st.wl.tys, cmp_ty, *op, 9u32, 9u32, 10u32);
            ctx.emit_store_scalar_slot(mod_st, prog, res_ty, 9u32, dst);
            LoweredVal { ty: res_ty, slot: dst, is_lval: false, is_ptr: false, is_never: false }
        }

        ExprKind::Cast { expr, target } => {
            let v = lower_expr(ctx, mod_st, prog, *expr, Option::None, Option::None);
            if v.is_never {
                return LoweredVal::never();
            }
            let to_ty = match a64_cast_target(prog, ctx.file_idx, &target.segs) {
                Option::Some(pt) => pt,
                Option::None => {
                    mod_st.record_err("a64_lower: cast to a type alias is not supported; name the primitive type");
                    v.ty
                }
            };
            let dst = match dst_opt {
                Option::Some(d) => d,
                Option::None => ctx.alloc_ty_slot(mod_st, prog, to_ty),
            };
            let from_ty = if is_fieldless_enum(mod_st, prog, v.ty) { TY_U32 } else { v.ty };
            ctx.emit_load_scalar(mod_st, prog, v, 9u32);
            emit_scalar_cast(&mut ctx.code, &mod_st.wl.tys, from_ty, to_ty, 9u32);
            ctx.emit_store_scalar_slot(mod_st, prog, to_ty, 9u32, dst);
            LoweredVal { ty: to_ty, slot: dst, is_lval: false, is_ptr: false, is_never: false }
        }

        ExprKind::Range { lo, hi, inclusive } => {
            let mut elem_ty = TY_USIZE;
            let lo_v = match *lo {
                Option::Some(le) => {
                    let v = lower_expr(ctx, mod_st, prog, le, Option::Some(TY_USIZE), Option::None);
                    elem_ty = v.ty;
                    v
                }
                Option::None => LoweredVal::unit(),
            };
            let hi_v = match *hi {
                Option::Some(he) => lower_expr(ctx, mod_st, prog, he, Option::Some(elem_ty), Option::None),
                Option::None => LoweredVal::unit(),
            };
            let rname = if *inclusive { "lang::range::RangeInclusive" } else { "lang::range::Range" };
            let mut targs: Vec<u32> = Vec::with_capacity(1usize);
            targs.push(elem_ty);
            let rty = match mod_st.wl.resolve_named_type(prog, rname, targs) {
                Option::Some(t) => t,
                Option::None => {
                    let mut ts: Vec<u32> = Vec::with_capacity(2usize);
                    ts.push(elem_ty);
                    ts.push(elem_ty);
                    mod_st.wl.tys.intern(MonoTy::Tuple(ts))
                }
            };
            let dst = match dst_opt {
                Option::Some(d) => d,
                Option::None => ctx.alloc_ty_slot(mod_st, prog, rty),
            };
            mod_st.wl.tys.ensure_layout(prog, rty);
            if mod_st.wl.tys.layouts[rty as usize].fields.len() >= 2usize {
                let off0 = mod_st.wl.tys.layouts[rty as usize].fields[0usize].offset;
                let off1 = mod_st.wl.tys.layouts[rty as usize].fields[1usize].offset;
                if lo.is_some() {
                    ctx.emit_copy_val_to_slot(mod_st, prog, lo_v, dst + off0);
                } else {
                    ctx.emit_store_scalar_slot(mod_st, prog, elem_ty, 31u32, dst + off0);
                }
                if hi.is_some() {
                    ctx.emit_copy_val_to_slot(mod_st, prog, hi_v, dst + off1);
                } else {
                    ctx.emit_store_scalar_slot(mod_st, prog, elem_ty, 31u32, dst + off1);
                }
            }
            LoweredVal { ty: rty, slot: dst, is_lval: false, is_ptr: false, is_never: false }
        }

        ExprKind::Return(opt) => {
            let rv = match *opt {
                Option::Some(reid) => lower_expr(ctx, mod_st, prog, reid, Option::Some(ctx.ret_ty), Option::None),
                Option::None => LoweredVal::unit(),
            };
            if !rv.is_never {
                ctx.emit_fail_pops_down_to(0usize);
                ctx.emit_defers_down_to(mod_st, prog, 0usize);
                ctx.emit_return_val(mod_st, prog, rv);
            }
            LoweredVal::never()
        }

        ExprKind::Resume(opt) => {
            if let Option::Some(reid) = *opt {
                let rv = lower_expr(ctx, mod_st, prog, reid, Option::Some(ctx.ret_ty), Option::None);
                if !rv.is_never && ctx.is_eff_handler && mod_st.wl.tys.size_of(prog, ctx.ret_ty) > 0u32 {
                    let cv = ctx.coerce_val(mod_st, prog, rv, ctx.ret_ty, Option::None);
                    ctx.code.emit_load_off(W::W64, 13u32, 31u32, ctx.eff_ret_ptr_slot);
                    ctx.emit_copy_val_to_ptr(mod_st, prog, cv, 13u32);
                }
            }
            ctx.ret_patches.push(ctx.code.emit_b_ph());
            LoweredVal::never()
        }

        ExprKind::Break { label, value } => {
            let target_lbl = match *label {
                Option::Some(sp) => mono_span_ident(src, sp),
                Option::None => String::new(),
            };
            let mut lidx_opt: Option<usize> = Option::None;
            let mut i = ctx.loops.len();
            while i > 0usize
                decreases i
            {
                i -= 1usize;
                if target_lbl.is_empty() || ctx.loops[i].label.as_str() == target_lbl.as_str() {
                    lidx_opt = Option::Some(i);
                    break;
                }
            }
            if let Option::Some(li) = lidx_opt {
                let l_res_slot = ctx.loops[li].res_slot;
                let l_res_ty = ctx.loops[li].res_ty;
                let l_scope = ctx.loops[li].scope_depth;
                if let Option::Some(veid) = *value {
                    let exp_o = if l_res_ty != TY_UNIT { Option::Some(l_res_ty) } else { Option::None };
                    let bv = lower_expr(ctx, mod_st, prog, veid, exp_o, l_res_slot);
                    if !bv.is_never {
                        if let Option::Some(rs) = l_res_slot {
                            let cv = if l_res_ty != TY_UNIT {
                                ctx.coerce_val(mod_st, prog, bv, l_res_ty, Option::Some(rs))
                            } else {
                                bv
                            };
                            ctx.emit_copy_val_to_slot(mod_st, prog, cv, rs);
                        } else if mod_st.wl.tys.size_of(prog, bv.ty) > 0u32 {
                            let rs = ctx.alloc_ty_slot(mod_st, prog, bv.ty);
                            ctx.emit_copy_val_to_slot(mod_st, prog, bv, rs);
                            ctx.loops.update(li, |lp| {
                                lp.res_slot = Option::Some(rs);
                                lp.res_ty = bv.ty;
                            });
                        }
                    }
                }
                ctx.emit_fail_pops_down_to(l_scope);
                ctx.emit_defers_down_to(mod_st, prog, l_scope);
                let ph = ctx.code.emit_b_ph();
                ctx.loops.update(li, |lp| {
                    lp.break_patches.push(ph);
                });
            }
            LoweredVal::never()
        }

        ExprKind::Continue { label } => {
            let target_lbl = match *label {
                Option::Some(sp) => mono_span_ident(src, sp),
                Option::None => String::new(),
            };
            let mut lidx_opt: Option<usize> = Option::None;
            let mut i = ctx.loops.len();
            while i > 0usize
                decreases i
            {
                i -= 1usize;
                if target_lbl.is_empty() || ctx.loops[i].label.as_str() == target_lbl.as_str() {
                    lidx_opt = Option::Some(i);
                    break;
                }
            }
            if let Option::Some(li) = lidx_opt {
                let l_scope = ctx.loops[li].scope_depth;
                let cont_tgt = ctx.loops[li].cont_target;
                ctx.emit_fail_pops_down_to(l_scope);
                ctx.emit_defers_down_to(mod_st, prog, l_scope);
                match cont_tgt {
                    Option::Some(tw) => {
                        let ph = ctx.code.emit_b_ph();
                        ctx.code.patch_b(ph, tw);
                    }
                    Option::None => {
                        let ph = ctx.code.emit_b_ph();
                        ctx.loops.update(li, |lp| {
                            lp.cont_patches.push(ph);
                        });
                    }
                }
            }
            LoweredVal::never()
        }

        ExprKind::Closure { .. } => {
            let empty_h: Vec<u32> = Vec::new();
            let (fv, _) = lower_closure_to_fat(ctx, mod_st, prog, expr_id, &empty_h, expected_ty);
            fv
        }

        ExprKind::Block(bid) => ctx.lower_block(mod_st, prog, *bid, expected_ty, dst_opt),

        ExprKind::Labeled { label, body } => {
            let lbl_s = mono_span_ident(src, *label);
            if let Option::Some(bex) = arena.exprs.get(*body) {
                match &bex.kind {
                    ExprKind::Loop { body: lbid, .. } => {
                        return lower_loop_expr(ctx, mod_st, prog, lbl_s, *lbid, expected_ty, dst_opt);
                    }
                    ExprKind::While { cond, body: wbid, .. } => {
                        return lower_while_expr(ctx, mod_st, prog, lbl_s, *cond, *wbid);
                    }
                    ExprKind::For { pat, iter_expr, body: fbid, .. } => {
                        return lower_for_expr(ctx, mod_st, prog, lbl_s, *pat, *iter_expr, *fbid);
                    }
                    _ => {}
                }
            }
            lower_expr(ctx, mod_st, prog, *body, expected_ty, dst_opt)
        }

        ExprKind::If { cond, then_block, else_expr } => {
            let mut eff_expected = expected_ty;
            let need_peek = match eff_expected {
                Option::None => true,
                Option::Some(et) => ty_is_incomplete(prog, mod_st, et),
            };
            let mut then_incomplete = false;
            if need_peek && else_expr.is_some() {
                let empty_extra: Vec<(String, u32)> = Vec::new();
                let t_peek = peek_block_ty(ctx, mod_st, prog, *then_block, &empty_extra, 0u32);
                then_incomplete = match t_peek {
                    Option::Some(tt) => ty_is_incomplete(prog, mod_st, tt),
                    Option::None => false,
                };
                if then_incomplete {
                    let e_peek = match *else_expr {
                        Option::Some(ee) => peek_expr_ty(ctx, mod_st, prog, ee, &empty_extra, 0u32),
                        Option::None => Option::None,
                    };
                    let merged = merge_inferred_tys(mod_st, prog, t_peek, e_peek);
                    if let Option::Some(mt) = merged {
                        if !ty_is_incomplete(prog, mod_st, mt) {
                            eff_expected = Option::Some(mt);
                        }
                    }
                }
            }
            // If `then` is incomplete (e.g. `Option::None`) and `else` is a multi-stmt block whose
            // type couldn't be peeked statically, lower `else` FIRST to learn the exact concrete
            // type, then lower `then` with `expected_ty = Some(else_ty)`!
            let still_incomplete = match eff_expected {
                Option::None => true,
                Option::Some(et) => ty_is_incomplete(prog, mod_st, et),
            };
            if then_incomplete
                && still_incomplete
                && block_tail_is_bare_nullary(arena, *then_block)
                && !expr_has_cond_let(arena, *cond)
            {
                if let Option::Some(ee) = *else_expr {
                    let cv = lower_expr(ctx, mod_st, prog, *cond, Option::Some(TY_BOOL), Option::None);
                    if cv.is_never {
                        return LoweredVal::never();
                    }
                    ctx.emit_load_scalar(mod_st, prog, cv, 9u32);
                    let skip_then_ph = ctx.code.emit_cbz_ph(W::W32, false, 9u32);
                    let to_then_ph = ctx.code.emit_b_ph();
                    let else_start_w = ctx.code.cur_word();
                    ctx.code.patch_cbz(skip_then_ph, W::W32, false, 9u32, else_start_w);

                    // Lower `else` first to obtain concrete `ev.ty`
                    let ev = lower_expr(ctx, mod_st, prog, ee, Option::None, dst_opt);
                    let final_ty = if !ev.is_never { ev.ty } else { TY_UNIT };
                    let final_slot: u32 = match dst_opt {
                        Option::Some(d) => d,
                        Option::None => {
                            if !ev.is_never && mod_st.wl.tys.size_of(prog, final_ty) > 0u32 {
                                ctx.alloc_ty_slot(mod_st, prog, final_ty)
                            } else {
                                0u32
                            }
                        }
                    };
                    if !ev.is_never && mod_st.wl.tys.size_of(prog, final_ty) > 0u32 {
                        ctx.emit_copy_val_to_slot(mod_st, prog, ev, final_slot);
                    }
                    let end_ph = ctx.code.emit_b_ph();

                    // Now lower `then` with `expected_ty = Some(final_ty)`
                    let then_w = ctx.code.cur_word();
                    ctx.code.patch_b(to_then_ph, then_w);
                    let then_exp = if !ev.is_never { Option::Some(final_ty) } else { eff_expected };
                    let then_dst = if !ev.is_never && mod_st.wl.tys.size_of(prog, final_ty) > 0u32 {
                        Option::Some(final_slot)
                    } else {
                        dst_opt
                    };
                    let tv = ctx.lower_block(mod_st, prog, *then_block, then_exp, then_dst);
                    if !tv.is_never && mod_st.wl.tys.size_of(prog, final_ty) > 0u32 {
                        let ctv = ctx.coerce_val(mod_st, prog, tv, final_ty, Option::Some(final_slot));
                        ctx.emit_copy_val_to_slot(mod_st, prog, ctv, final_slot);
                    }
                    let end_w = ctx.code.cur_word();
                    ctx.code.patch_b(end_ph, end_w);
                    if ev.is_never && tv.is_never {
                        return LoweredVal::never();
                    }
                    return LoweredVal {
                        ty: final_ty,
                        slot: final_slot,
                        is_lval: false,
                        is_ptr: false,
                        is_never: false,
                    };
                }
            }
            let pre_slot: Option<u32> = match dst_opt {
                Option::Some(d) => Option::Some(d),
                Option::None => match eff_expected {
                    Option::Some(et) => {
                        if mod_st.wl.tys.size_of(prog, et) > 0u32 {
                            Option::Some(ctx.alloc_ty_slot(mod_st, prog, et))
                        } else {
                            Option::None
                        }
                    }
                    Option::None => Option::None,
                },
            };

            ctx.push_scope();
            let mut fail_patches: Vec<usize> = Vec::new();
            emit_cond_false_jumps(ctx, mod_st, prog, *cond, &mut fail_patches);
            let then_v = ctx.lower_block(mod_st, prog, *then_block, eff_expected, pre_slot);

            let res_ty_opt: Option<u32> = if !then_v.is_never {
                merge_inferred_tys(mod_st, prog, eff_expected, Option::Some(then_v.ty))
            } else {
                eff_expected
            };
            let res_slot: Option<u32> = match pre_slot {
                Option::Some(d) => Option::Some(d),
                Option::None => match res_ty_opt {
                    Option::Some(rt) => {
                        if mod_st.wl.tys.size_of(prog, rt) > 0u32 {
                            Option::Some(ctx.alloc_ty_slot(mod_st, prog, rt))
                        } else {
                            Option::None
                        }
                    }
                    Option::None => Option::None,
                },
            };
            if !then_v.is_never {
                if let Option::Some(rs) = res_slot {
                    ctx.emit_copy_val_to_slot(mod_st, prog, then_v, rs);
                }
            }
            ctx.emit_defers_for_top(mod_st, prog);
            ctx.pop_scope_no_frame_reset();
            let end_ph = ctx.code.emit_b_ph();

            let else_w = ctx.code.cur_word();
            for fi in 0usize..fail_patches.len() {
                ctx.code.patch_b(fail_patches[fi], else_w);
            }

            let mut final_ty = match res_ty_opt { Option::Some(t) => t, Option::None => TY_UNIT };
            let mut final_slot = match res_slot { Option::Some(s) => s, Option::None => 0u32 };
            let mut both_never = then_v.is_never;

            match *else_expr {
                Option::Some(ee) => {
                    let ev = lower_expr(ctx, mod_st, prog, ee, res_ty_opt, res_slot);
                    if !ev.is_never {
                        both_never = false;
                        if then_v.is_never {
                            final_ty = ev.ty;
                            if res_slot.is_none() && mod_st.wl.tys.size_of(prog, final_ty) > 0u32 {
                                final_slot = ctx.alloc_ty_slot(mod_st, prog, final_ty);
                            }
                        }
                        if mod_st.wl.tys.size_of(prog, final_ty) > 0u32 {
                            let cv = ctx.coerce_val(mod_st, prog, ev, final_ty, Option::Some(final_slot));
                            ctx.emit_copy_val_to_slot(mod_st, prog, cv, final_slot);
                        }
                    }
                }
                Option::None => {
                    both_never = false;
                    final_ty = TY_UNIT;
                }
            }

            let end_w = ctx.code.cur_word();
            ctx.code.patch_b(end_ph, end_w);
            if both_never {
                LoweredVal::never()
            } else {
                LoweredVal { ty: final_ty, slot: final_slot, is_lval: false, is_ptr: false, is_never: false }
            }
        }

        ExprKind::CondLet { pat, scrutinee } => {
            let dst = match dst_opt { Option::Some(d) => d, Option::None => ctx.alloc_slot(1u32, 1u32) };
            let sv = lower_expr(ctx, mod_st, prog, *scrutinee, Option::None, Option::None);
            if sv.is_never {
                return LoweredVal::never();
            }
            let mut fails: Vec<usize> = Vec::new();
            emit_pat_match(ctx, mod_st, prog, *pat, sv, 0u8, &mut fails);
            ctx.code.emit_mov_imm64_val(9u32, 1u64);
            ctx.emit_store_scalar_slot(mod_st, prog, TY_BOOL, 9u32, dst);
            let ok_ph = ctx.code.emit_b_ph();
            let fw = ctx.code.cur_word();
            for fi in 0usize..fails.len() {
                ctx.code.patch_b(fails[fi], fw);
            }
            ctx.code.emit_mov_imm64_val(9u32, 0u64);
            ctx.emit_store_scalar_slot(mod_st, prog, TY_BOOL, 9u32, dst);
            let ew = ctx.code.cur_word();
            ctx.code.patch_b(ok_ph, ew);
            LoweredVal { ty: TY_BOOL, slot: dst, is_lval: false, is_ptr: false, is_never: false }
        }

        ExprKind::Match { scrutinee, arms } => {
            let sv = lower_expr(ctx, mod_st, prog, *scrutinee, Option::None, Option::None);
            if sv.is_never {
                return LoweredVal::never();
            }
            // Ensure scrutinee lives in a stable stack slot below arm temp reclamation
            let scrut_stable = if !sv.is_ptr {
                sv
            } else {
                // Keep pointer in a slot above arm reset mark
                let ps = ctx.alloc_slot(8u32, 8u32);
                ctx.code.emit_load_off(W::W64, 9u32, 31u32, sv.slot);
                ctx.code.emit_store_off(W::W64, 9u32, 31u32, ps);
                LoweredVal { ty: sv.ty, slot: ps, is_lval: sv.is_lval, is_ptr: true, is_never: false }
            };

            let mut res_ty_opt: Option<u32> = expected_ty;
            let need_match_peek = match res_ty_opt {
                Option::None => true,
                Option::Some(et) => ty_is_incomplete(prog, mod_st, et),
            };
            if need_match_peek && arms.len() > 1u32 {
                let mut any_incomplete = false;
                let mut merged: Option<u32> = res_ty_opt;
                for ai in 0u32..arms.len() {
                    if let Option::Some(MatchArm::Arm { pat, body: ArmBody::Expr(beid), .. }) =
                        arena.arms.get(arms.at(ai))
                    {
                        let mut arm_extra: Vec<(String, u32)> = Vec::new();
                        collect_pat_ty_hints(ctx, mod_st, prog, *pat, scrut_stable.ty, 0u8, &mut arm_extra);
                        let at = peek_expr_ty(ctx, mod_st, prog, *beid, &arm_extra, 0u32);
                        if let Option::Some(t) = at {
                            if ty_is_incomplete(prog, mod_st, t) {
                                any_incomplete = true;
                            }
                        }
                        merged = merge_inferred_tys(mod_st, prog, merged, at);
                    }
                }
                if any_incomplete {
                    if let Option::Some(mt) = merged {
                        if !ty_is_incomplete(prog, mod_st, mt) {
                            res_ty_opt = Option::Some(mt);
                        }
                    }
                }
            }
            let mut res_slot_opt: Option<u32> = match dst_opt {
                Option::Some(d) => Option::Some(d),
                Option::None => match res_ty_opt {
                    Option::Some(et) => {
                        if mod_st.wl.tys.size_of(prog, et) > 0u32 {
                            Option::Some(ctx.alloc_ty_slot(mod_st, prog, et))
                        } else {
                            Option::None
                        }
                    }
                    Option::None => Option::None,
                },
            };

            let mut end_patches: Vec<usize> = Vec::with_capacity(arms.len() as usize);
            let mut all_never = true;

            // O(1) ARM64 PC-relative branch-table dispatch for `match` on dense 4..=256-variant enums,
            // plus load-once cached enum tag for 2..3-arm enum matches (`HashMap::Entry`, `Option`, `Result`)!
            let mut jtab_first_arm: Vec<usize> = Vec::new();
            let mut jtab_b_patches: Vec<usize> = Vec::new();
            let mut jtab_oob_ph: Option<usize> = Option::None;
            let mut arm_single_var: Vec<bool> = Vec::with_capacity(arms.len() as usize);
            let mut match_tag_slot: Option<u32> = Option::None;
            if arms.len() >= 2u32 {
                let mut peeled_ty = scrut_stable.ty;
                let mut phops: u32 = 0u32;
                while phops < 4u32
                    decreases 4u32 - phops
                {
                    match mod_st.wl.tys.get(peeled_ty) {
                        MonoTy::Ref(inner) | MonoTy::MutRef(inner) => {
                            peeled_ty = *inner;
                            phops += 1u32;
                        }
                        _ => break,
                    }
                }
                mod_st.wl.tys.ensure_layout(prog, peeled_ty);
                let tag_sz = mod_st.wl.tys.layouts[peeled_ty as usize].tag_size;
                let n_vars = mod_st.wl.tys.layouts[peeled_ty as usize].variants.len();
                if tag_sz == 4u32 && arms.len() >= 4u32 && n_vars >= 4usize && n_vars <= 256usize {
                    let mut dense_ok = true;
                    for vi in 0usize..n_vars {
                        if mod_st.wl.tys.layouts[peeled_ty as usize].variants[vi].discr != (vi as u64) {
                            dense_ok = false;
                            break;
                        }
                    }
                    if dense_ok {
                        let n_arms_u = arms.len() as usize;
                        let mut first_a: Vec<usize> = Vec::with_capacity(n_vars);
                        for _ in 0usize..n_vars {
                            first_a.push(n_arms_u);
                        }
                        let mut all_pats_ok = true;
                        let mut arm_m: Vec<bool> = Vec::with_capacity(n_vars);
                        for _ in 0usize..n_vars {
                            arm_m.push(false);
                        }
                        for ai in 0u32..arms.len() {
                            let Option::Some(MatchArm::Arm { pat, .. }) = arena.arms.get(arms.at(ai)) else {
                                all_pats_ok = false;
                                break;
                            };
                            for d in 0usize..n_vars {
                                arm_m.update(d, |v| { *v = false; });
                            }
                            if !collect_pat_enum_discrs(src, arena, &mod_st.wl.tys, peeled_ty, *pat, &mut arm_m) {
                                all_pats_ok = false;
                                break;
                            }
                            let mut cnt_m: usize = 0usize;
                            let aiu = ai as usize;
                            for d in 0usize..n_vars {
                                if arm_m[d] {
                                    cnt_m += 1usize;
                                    if first_a[d] == n_arms_u {
                                        first_a.update(d, |v| { *v = aiu; });
                                    }
                                }
                            }
                            arm_single_var.push(cnt_m == 1usize);
                        }
                        if all_pats_ok {
                            // Verify jump table actually dispatches to >= 2 distinct arms (not all arm 0!)
                            let mut any_non_zero = false;
                            for d in 0usize..n_vars {
                                if first_a[d] > 0usize && first_a[d] < n_arms_u {
                                    any_non_zero = true;
                                    break;
                                }
                            }
                            if any_non_zero {
                                let (peeled_v, _) = peel_ref_for_pat(ctx, mod_st, scrut_stable, 0u8);
                                ctx.emit_addr_of_val(peeled_v, 9u32);
                                ctx.code.emit_load_off(W::W32, 9u32, 9u32, 0u32);
                                ctx.code.emit_cmp_imm(W::W32, 9u32, u32::truncate(n_vars));
                                jtab_oob_ph = Option::Some(ctx.code.emit_b_cond_ph(A64CondX::Cs));
                                ctx.code.push(0x1000_006au32); // adr x10, #12
                                ctx.code.push(0x8b09_094au32); // add x10, x10, x9, lsl #2
                                ctx.code.push(0xd61f_0140u32); // br x10
                                for _ in 0usize..n_vars {
                                    jtab_b_patches.push(ctx.code.emit_b_ph());
                                }
                                jtab_first_arm = first_a;
                            }
                        }
                    }
                }
                if jtab_oob_ph.is_none() && tag_sz == 4u32 && n_vars >= 2usize && arms.len() >= 2u32 {
                    // Load enum tag ONCE before arm checks (eliminates repeated `[entry_ptr, #0]` loads in HashMap::get!)
                    let ts = ctx.alloc_slot(4u32, 4u32);
                    let (peeled_v, _) = peel_ref_for_pat(ctx, mod_st, scrut_stable, 0u8);
                    ctx.emit_addr_of_val(peeled_v, 9u32);
                    ctx.code.emit_load_off(W::W32, 10u32, 9u32, 0u32);
                    ctx.code.emit_store_off(W::W32, 10u32, 31u32, ts);
                    match_tag_slot = Option::Some(ts);
                }
            }

            let mut arm_entries: Vec<usize> = Vec::with_capacity((arms.len() as usize) + 1usize);
            let mut prev_arm_could_fail = false;
            for ai in 0u32..arms.len() {
                arm_entries.push(ctx.code.cur_word());
                let Option::Some(MatchArm::Arm { pat, guard, body, .. }) = arena.arms.get(arms.at(ai)) else {
                    continue;
                };
                ctx.push_scope();
                let arm_mark = ctx.frame_off;
                let mut fails: Vec<usize> = Vec::new();
                let can_skip_tag = jtab_oob_ph.is_some()
                    && !prev_arm_could_fail
                    && (ai as usize) < arm_single_var.len()
                    && arm_single_var[ai as usize];
                ctx.match_skip_top_tag = can_skip_tag;
                ctx.match_cached_tag = match_tag_slot;
                emit_pat_match(ctx, mod_st, prog, *pat, scrut_stable, 0u8, &mut fails);
                ctx.match_skip_top_tag = false;
                ctx.match_cached_tag = Option::None;
                if let Option::Some(g_eid) = *guard {
                    emit_cond_false_jumps(ctx, mod_st, prog, g_eid, &mut fails);
                }
                prev_arm_could_fail = fails.len() > 0usize;

                let av = match body {
                    ArmBody::Expr(beid) => lower_expr(ctx, mod_st, prog, *beid, res_ty_opt, res_slot_opt),
                    ArmBody::Assign { lhs, op, rhs } => {
                        lower_assign_stmt(ctx, mod_st, prog, *lhs, *op, *rhs);
                        LoweredVal::unit()
                    }
                };
                if !av.is_never {
                    all_never = false;
                    if res_ty_opt.is_none() {
                        res_ty_opt = Option::Some(av.ty);
                    }
                    let rt = match res_ty_opt { Option::Some(t) => t, Option::None => TY_UNIT };
                    if res_slot_opt.is_none() && mod_st.wl.tys.size_of(prog, rt) > 0u32 {
                        // Allocate res_slot BEFORE resetting arm_mark (cannot reclaim past it)
                        let rs = ctx.alloc_ty_slot(mod_st, prog, rt);
                        res_slot_opt = Option::Some(rs);
                    }
                    if let Option::Some(rs) = res_slot_opt {
                        if mod_st.wl.tys.size_of(prog, rt) > 0u32 {
                            let cv = ctx.coerce_val(mod_st, prog, av, rt, Option::Some(rs));
                            ctx.emit_copy_val_to_slot(mod_st, prog, cv, rs);
                        }
                    }
                }
                ctx.emit_defers_for_top(mod_st, prog);
                // Reclaim arm temps when result slot sits below arm_mark!
                let safe_reclaim = match res_slot_opt {
                    Option::Some(rs) => rs < arm_mark,
                    Option::None => true,
                };
                if safe_reclaim {
                    ctx.pop_scope_restore_frame();
                } else {
                    ctx.pop_scope_no_frame_reset();
                }
                end_patches.push(ctx.code.emit_b_ph());

                let next_w = ctx.code.cur_word();
                for fi in 0usize..fails.len() {
                    ctx.code.patch_b(fails[fi], next_w);
                }
            }

            let end_w = ctx.code.cur_word();
            arm_entries.push(end_w);
            if let Option::Some(oob_ph) = jtab_oob_ph {
                ctx.code.patch_b_cond(oob_ph, A64CondX::Cs, end_w);
                for d in 0usize..jtab_b_patches.len() {
                    let ta = jtab_first_arm[d];
                    let tw = if ta < arm_entries.len() { arm_entries[ta] } else { end_w };
                    ctx.code.patch_b(jtab_b_patches[d], tw);
                }
            }
            for ei in 0usize..end_patches.len() {
                ctx.code.patch_b(end_patches[ei], end_w);
            }
            if all_never && arms.len() > 0u32 {
                LoweredVal::never()
            } else {
                let final_ty = match res_ty_opt { Option::Some(t) => t, Option::None => TY_UNIT };
                let final_slot = match res_slot_opt { Option::Some(s) => s, Option::None => 0u32 };
                LoweredVal { ty: final_ty, slot: final_slot, is_lval: false, is_ptr: false, is_never: false }
            }
        }

        ExprKind::Loop { body, .. } => {
            lower_loop_expr(ctx, mod_st, prog, String::new(), *body, expected_ty, dst_opt)
        }

        ExprKind::While { cond, body, .. } => {
            lower_while_expr(ctx, mod_st, prog, String::new(), *cond, *body)
        }

        ExprKind::For { pat, iter_expr, body, .. } => {
            lower_for_expr(ctx, mod_st, prog, String::new(), *pat, *iter_expr, *body)
        }

        ExprKind::Handle { scrutinee, arms, .. } => {
            lower_handle_expr(ctx, mod_st, prog, *scrutinee, *arms, expected_ty, dst_opt)
        }
    }
}

// ---- Loop Lowering (`loop`, `while`, `for`) ---------------------------------------------------------

fn lower_loop_expr(
    ctx: &mut FnCtx,
    mod_st: &mut LowerModule,
    prog: &MonoProgram,
    label: String,
    body: BlockId,
    expected_ty: Option<u32>,
    dst_opt: Option<u32>,
) -> LoweredVal with Alloc + div {
    let res_ty = match expected_ty { Option::Some(t) => t, Option::None => TY_UNIT };
    let res_slot: Option<u32> = match dst_opt {
        Option::Some(d) => Option::Some(d),
        Option::None => {
            if expected_ty.is_some() && mod_st.wl.tys.size_of(prog, res_ty) > 0u32 {
                Option::Some(ctx.alloc_ty_slot(mod_st, prog, res_ty))
            } else {
                Option::None
            }
        }
    };
    let head_w = ctx.code.cur_word();
    let scope_depth = ctx.defers.len();
    ctx.loops.push(LoopEntry {
        label,
        cont_target: Option::Some(head_w),
        cont_patches: Vec::new(),
        break_patches: Vec::new(),
        res_slot,
        res_ty,
        scope_depth,
    });
    let _ = ctx.lower_block(mod_st, prog, body, Option::None, Option::None);
    let back_ph = ctx.code.emit_b_ph();
    ctx.code.patch_b(back_ph, head_w);

    let end_w = ctx.code.cur_word();
    let Some(entry) = ctx.loops.pop() else {
        return LoweredVal::unit();
    };
    for bi in 0usize..entry.break_patches.len() {
        ctx.code.patch_b(entry.break_patches[bi], end_w);
    }
    if entry.break_patches.len() == 0usize {
        LoweredVal::never()
    } else {
        let fslot = match entry.res_slot { Option::Some(s) => s, Option::None => 0u32 };
        LoweredVal { ty: entry.res_ty, slot: fslot, is_lval: false, is_ptr: false, is_never: false }
    }
}

fn lower_while_expr(
    ctx: &mut FnCtx,
    mod_st: &mut LowerModule,
    prog: &MonoProgram,
    label: String,
    cond: ExprId,
    body: BlockId,
) -> LoweredVal with Alloc + div {
    let head_w = ctx.code.cur_word();
    let scope_depth = ctx.defers.len();
    ctx.loops.push(LoopEntry {
        label,
        cont_target: Option::Some(head_w),
        cont_patches: Vec::new(),
        break_patches: Vec::new(),
        res_slot: Option::None,
        res_ty: TY_UNIT,
        scope_depth,
    });
    ctx.push_scope();
    let mut exit_patches: Vec<usize> = Vec::new();
    emit_cond_false_jumps(ctx, mod_st, prog, cond, &mut exit_patches);
    let _ = ctx.lower_block(mod_st, prog, body, Option::None, Option::None);
    ctx.emit_defers_for_top(mod_st, prog);
    ctx.pop_scope_restore_frame();
    let back_ph = ctx.code.emit_b_ph();
    ctx.code.patch_b(back_ph, head_w);

    let end_w = ctx.code.cur_word();
    for ei in 0usize..exit_patches.len() {
        ctx.code.patch_b(exit_patches[ei], end_w);
    }
    if let Option::Some(entry) = ctx.loops.pop() {
        for bi in 0usize..entry.break_patches.len() {
            ctx.code.patch_b(entry.break_patches[bi], end_w);
        }
    }
    LoweredVal::unit()
}

fn lower_for_expr(
    ctx: &mut FnCtx,
    mod_st: &mut LowerModule,
    prog: &MonoProgram,
    label: String,
    pat: PatId,
    iter_expr: ExprId,
    body: BlockId,
) -> LoweredVal with Alloc + div {
    let fidx = ctx.file_idx;
    let arena = prog.file_arena(fidx);

    // Case 1: Direct integer range `for i in lo..hi` or `for i in lo..=hi`
    if let Option::Some(iex) = arena.exprs.get(iter_expr) {
        if let ExprKind::Range { lo: Option::Some(lo_e), hi: Option::Some(hi_e), inclusive } = &iex.kind {
            let lo_v = lower_expr(ctx, mod_st, prog, *lo_e, Option::None, Option::None);
            if lo_v.is_never {
                return LoweredVal::never();
            }
            let ity = lo_v.ty;
            let hi_v = lower_expr(ctx, mod_st, prog, *hi_e, Option::Some(ity), Option::None);
            if hi_v.is_never {
                return LoweredVal::never();
            }
            let idx_slot = ctx.alloc_ty_slot(mod_st, prog, ity);
            let hi_slot = ctx.alloc_ty_slot(mod_st, prog, ity);
            ctx.emit_copy_val_to_slot(mod_st, prog, lo_v, idx_slot);
            ctx.emit_copy_val_to_slot(mod_st, prog, hi_v, hi_slot);

            let signed = mod_st.wl.tys.is_signed(ity);
            let scope_depth = ctx.defers.len();
            ctx.loops.push(LoopEntry {
                label,
                cont_target: Option::None,
                cont_patches: Vec::new(),
                break_patches: Vec::new(),
                res_slot: Option::None,
                res_ty: TY_UNIT,
                scope_depth,
            });

            let head_w = ctx.code.cur_word();
            let iv = LoweredVal { ty: ity, slot: idx_slot, is_lval: false, is_ptr: false, is_never: false };
            let hv = LoweredVal { ty: ity, slot: hi_slot, is_lval: false, is_ptr: false, is_never: false };
            ctx.emit_load_scalar(mod_st, prog, iv, 9u32);
            ctx.emit_load_scalar(mod_st, prog, hv, 10u32);
            emit_norm_scalar(&mut ctx.code, &mod_st.wl.tys, ity, 9u32);
            emit_norm_scalar(&mut ctx.code, &mod_st.wl.tys, ity, 10u32);
            ctx.code.emit_cmp_reg(W::W64, 9u32, 10u32);
            let exit_cond = if *inclusive {
                if signed { A64CondX::Gt } else { A64CondX::Hi }
            } else {
                if signed { A64CondX::Ge } else { A64CondX::Cs }
            };
            let exit_ph = ctx.code.emit_b_cond_ph(exit_cond);

            ctx.push_scope();
            let mut dummy_fails: Vec<usize> = Vec::new();
            emit_pat_match(ctx, mod_st, prog, pat, iv, 0u8, &mut dummy_fails);
            let _ = ctx.lower_block(mod_st, prog, body, Option::None, Option::None);
            ctx.emit_defers_for_top(mod_st, prog);
            ctx.pop_scope_restore_frame();

            // Continue target: increment idx
            let cont_w = ctx.code.cur_word();
            let mut inc_exit_ph: Option<usize> = Option::None;
            if *inclusive {
                // Guard against MAX + 1 wrap on `..=`
                ctx.emit_load_scalar(mod_st, prog, iv, 9u32);
                ctx.emit_load_scalar(mod_st, prog, hv, 10u32);
                emit_norm_scalar(&mut ctx.code, &mod_st.wl.tys, ity, 9u32);
                emit_norm_scalar(&mut ctx.code, &mod_st.wl.tys, ity, 10u32);
                ctx.code.emit_cmp_reg(W::W64, 9u32, 10u32);
                inc_exit_ph = Option::Some(ctx.code.emit_b_cond_ph(A64CondX::Eq));
            }
            ctx.emit_load_scalar(mod_st, prog, iv, 9u32);
            ctx.code.push_res(encode_add_sub_imm(W::W64, false, false, 9u32, 9u32, 1u32, false), "for: inc");
            emit_norm_scalar(&mut ctx.code, &mod_st.wl.tys, ity, 9u32);
            ctx.emit_store_scalar_slot(mod_st, prog, ity, 9u32, idx_slot);
            let back_ph = ctx.code.emit_b_ph();
            ctx.code.patch_b(back_ph, head_w);

            let end_w = ctx.code.cur_word();
            ctx.code.patch_b_cond(exit_ph, exit_cond, end_w);
            if let Option::Some(iep) = inc_exit_ph {
                ctx.code.patch_b_cond(iep, A64CondX::Eq, end_w);
            }
            if let Option::Some(entry) = ctx.loops.pop() {
                for ci in 0usize..entry.cont_patches.len() {
                    ctx.code.patch_b(entry.cont_patches[ci], cont_w);
                }
                for bi in 0usize..entry.break_patches.len() {
                    ctx.code.patch_b(entry.break_patches[bi], end_w);
                }
            }
            return LoweredVal::unit();
        }
    }

    // Case 2: Slice / Array / Vec iteration
    let iter_v = lower_expr(ctx, mod_st, prog, iter_expr, Option::None, Option::None);
    if iter_v.is_never {
        return LoweredVal::never();
    }
    let mut cur = iter_v;
    if let Option::Some(inner) = mod_st.wl.tys.deref_inner(cur.ty) {
        cur = deref_val_once(ctx, cur, inner);
    }
    let mut elem_ty_opt: Option<u32> = Option::None;
    let ptr_slot = ctx.alloc_slot(8u32, 8u32);
    let len_slot = ctx.alloc_slot(8u32, 8u32);
    match mod_st.wl.tys.get(cur.ty) {
        MonoTy::Slice(e) | MonoTy::MutSlice(e) => {
            elem_ty_opt = Option::Some(*e);
            ctx.emit_addr_of_val(cur, 9u32);
            ctx.code.emit_load_off(W::W64, 10u32, 9u32, 0u32);
            ctx.code.emit_load_off(W::W64, 11u32, 9u32, 8u32);
            ctx.code.emit_store_off(W::W64, 10u32, 31u32, ptr_slot);
            ctx.code.emit_store_off(W::W64, 11u32, 31u32, len_slot);
        }
        MonoTy::Array(e, n) => {
            elem_ty_opt = Option::Some(*e);
            ctx.emit_addr_of_val(cur, 10u32);
            ctx.code.emit_mov_imm64_val(11u32, *n);
            ctx.code.emit_store_off(W::W64, 10u32, 31u32, ptr_slot);
            ctx.code.emit_store_off(W::W64, 11u32, 31u32, len_slot);
        }
        MonoTy::Struct { name, targs, .. } => {
            if name.as_str() == "Vec" && targs.len() > 0usize {
                elem_ty_opt = Option::Some(targs[0usize]);
                mod_st.wl.tys.ensure_layout(prog, cur.ty);
                let mut poff: u32 = 0u32;
                let mut loff: u32 = 8u32;
                for fi in 0usize..mod_st.wl.tys.layouts[cur.ty as usize].fields.len() {
                    let fl = &mod_st.wl.tys.layouts[cur.ty as usize].fields[fi];
                    if fl.name.as_str() == "ptr" { poff = fl.offset; }
                    else if fl.name.as_str() == "len" { loff = fl.offset; }
                }
                ctx.emit_addr_of_val(cur, 9u32);
                ctx.code.emit_load_off(W::W64, 10u32, 9u32, poff);
                ctx.code.emit_load_off(W::W64, 11u32, 9u32, loff);
                ctx.code.emit_store_off(W::W64, 10u32, 31u32, ptr_slot);
                ctx.code.emit_store_off(W::W64, 11u32, 31u32, len_slot);
            }
        }
        _ => {}
    }

    if let Option::Some(ety) = elem_ty_opt {
        let esz = mod_st.wl.tys.size_of(prog, ety);
        let idx_slot = ctx.alloc_slot(8u32, 8u32);
        ctx.code.emit_store_off(W::W64, 31u32, 31u32, idx_slot);
        let scope_depth = ctx.defers.len();
        ctx.loops.push(LoopEntry {
            label,
            cont_target: Option::None,
            cont_patches: Vec::new(),
            break_patches: Vec::new(),
            res_slot: Option::None,
            res_ty: TY_UNIT,
            scope_depth,
        });
        let head_w = ctx.code.cur_word();
        ctx.code.emit_load_off(W::W64, 9u32, 31u32, idx_slot);
        ctx.code.emit_load_off(W::W64, 10u32, 31u32, len_slot);
        ctx.code.emit_cmp_reg(W::W64, 9u32, 10u32);
        let exit_ph = ctx.code.emit_b_cond_ph(A64CondX::Cs);

        ctx.push_scope();
        let elem_ptr_slot = ctx.alloc_slot(8u32, 8u32);
        ctx.code.emit_load_off(W::W64, 11u32, 31u32, ptr_slot);
        if esz > 0u32 {
            ctx.code.emit_mov_imm64_val(12u32, esz as u64);
            ctx.code.push_res(encode_madd_msub(W::W64, false, 11u32, 9u32, 12u32, 11u32), "forsl: madd");
        }
        ctx.code.emit_store_off(W::W64, 11u32, 31u32, elem_ptr_slot);
        let ev = LoweredVal { ty: ety, slot: elem_ptr_slot, is_lval: true, is_ptr: true, is_never: false };
        let mut dummy_fails: Vec<usize> = Vec::new();
        emit_pat_match(ctx, mod_st, prog, pat, ev, 0u8, &mut dummy_fails);
        let _ = ctx.lower_block(mod_st, prog, body, Option::None, Option::None);
        ctx.emit_defers_for_top(mod_st, prog);
        ctx.pop_scope_restore_frame();

        let cont_w = ctx.code.cur_word();
        ctx.code.emit_load_off(W::W64, 9u32, 31u32, idx_slot);
        ctx.code.push_res(encode_add_sub_imm(W::W64, false, false, 9u32, 9u32, 1u32, false), "forsl: inc");
        ctx.code.emit_store_off(W::W64, 9u32, 31u32, idx_slot);
        let back_ph = ctx.code.emit_b_ph();
        ctx.code.patch_b(back_ph, head_w);

        let end_w = ctx.code.cur_word();
        ctx.code.patch_b_cond(exit_ph, A64CondX::Cs, end_w);
        if let Option::Some(entry) = ctx.loops.pop() {
            for ci in 0usize..entry.cont_patches.len() {
                ctx.code.patch_b(entry.cont_patches[ci], cont_w);
            }
            for bi in 0usize..entry.break_patches.len() {
                ctx.code.patch_b(entry.break_patches[bi], end_w);
            }
        }
        return LoweredVal::unit();
    }

    // Case 3: General `Iterator::next(&mut iter)` loop (e.g., `VecIntoIter`, custom `impl Iterator`)
    let empty_args: Vec<u32> = Vec::new();
    let mut active_iter_v = iter_v;
    let mut next_rm_opt = mod_st.wl.resolve_method_call(
        prog,
        fidx,
        active_iter_v.ty,
        "next",
        &Option::None,
        ctx.self_ty,
        &ctx.ty_subst,
        &ctx.const_subst,
        &empty_args,
    );
    if next_rm_opt.is_none() {
        if let Option::Some(ii_rm) = mod_st.wl.resolve_method_call(
            prog,
            fidx,
            active_iter_v.ty,
            "into_iter",
            &Option::None,
            ctx.self_ty,
            &ctx.ty_subst,
            &ctx.const_subst,
            &empty_args,
        ) {
            let adapted = adapt_method_receiver(ctx, mod_st, prog, active_iter_v, ii_rm.deref_steps, ii_rm.auto_ref);
            let call_args: [LoweredVal; 1] = [adapted];
            active_iter_v = emit_direct_or_inline_call(ctx, mod_st, prog, ii_rm.inst_idx, call_args.as_slice(), Option::None);
            next_rm_opt = mod_st.wl.resolve_method_call(
                prog,
                fidx,
                active_iter_v.ty,
                "next",
                &Option::None,
                ctx.self_ty,
                &ctx.ty_subst,
                &ctx.const_subst,
                &empty_args,
            );
        }
    }
    if let Option::Some(rm) = next_rm_opt {
        let iter_slot = ctx.alloc_ty_slot(mod_st, prog, active_iter_v.ty);
        ctx.emit_copy_val_to_slot(mod_st, prog, active_iter_v, iter_slot);
        let iter_lv = LoweredVal {
            ty: active_iter_v.ty,
            slot: iter_slot,
            is_lval: true,
            is_ptr: false,
            is_never: false,
        };
        let opt_ty = mod_st.wl.insts[rm.inst_idx].ret_ty;
        mod_st.wl.tys.ensure_layout(prog, opt_ty);
        let tag_sz = mod_st.wl.tys.layouts[opt_ty as usize].tag_size;
        let mut some_discr: u64 = 1u64;
        let mut some_off: u32 = 0u32;
        let mut some_ty: u32 = TY_UNIT;
        let n_vars = mod_st.wl.tys.layouts[opt_ty as usize].variants.len();
        for vi in 0usize..n_vars {
            if mod_st.wl.tys.layouts[opt_ty as usize].variants[vi].name.as_str() == "Some" {
                some_discr = mod_st.wl.tys.layouts[opt_ty as usize].variants[vi].discr;
                if mod_st.wl.tys.layouts[opt_ty as usize].variants[vi].fields.len() > 0usize {
                    some_off = mod_st.wl.tys.layouts[opt_ty as usize].variants[vi].fields[0usize].offset;
                    some_ty = mod_st.wl.tys.layouts[opt_ty as usize].variants[vi].fields[0usize].ty;
                }
                break;
            }
        }
        let scope_depth = ctx.defers.len();
        ctx.loops.push(LoopEntry {
            label,
            cont_target: Option::None,
            cont_patches: Vec::new(),
            break_patches: Vec::new(),
            res_slot: Option::None,
            res_ty: TY_UNIT,
            scope_depth,
        });
        let loop_tmp = ctx.frame_off;
        let head_w = ctx.code.cur_word();
        let adapted_it = adapt_method_receiver(ctx, mod_st, prog, iter_lv, rm.deref_steps, rm.auto_ref);
        let next_args: [LoweredVal; 1] = [adapted_it];
        let opt_v = emit_direct_or_inline_call(ctx, mod_st, prog, rm.inst_idx, next_args.as_slice(), Option::None);
        let tw = scalar_w_for_size(if tag_sz == 0u32 { 1u32 } else { tag_sz });
        ctx.emit_addr_of_val(opt_v, 9u32);
        ctx.code.emit_load_off(tw, 10u32, 9u32, 0u32);
        ctx.code.emit_cmp_imm(W::W32, 10u32, u32::truncate(some_discr));
        let exit_ph = ctx.code.emit_b_cond_ph(A64CondX::Ne);

        ctx.push_scope();
        let payload_v = project_val_field(ctx, opt_v, some_off, some_ty);
        let mut dummy_fails: Vec<usize> = Vec::new();
        emit_pat_match(ctx, mod_st, prog, pat, payload_v, 0u8, &mut dummy_fails);
        let _ = ctx.lower_block(mod_st, prog, body, Option::None, Option::None);
        ctx.emit_defers_for_top(mod_st, prog);
        ctx.pop_scope_restore_frame();
        ctx.restore_temp_frame(loop_tmp);

        let cont_w = ctx.code.cur_word();
        let back_ph = ctx.code.emit_b_ph();
        ctx.code.patch_b(back_ph, head_w);

        let end_w = ctx.code.cur_word();
        ctx.code.patch_b_cond(exit_ph, A64CondX::Ne, end_w);
        if let Option::Some(entry) = ctx.loops.pop() {
            for ci in 0usize..entry.cont_patches.len() {
                ctx.code.patch_b(entry.cont_patches[ci], cont_w);
            }
            for bi in 0usize..entry.break_patches.len() {
                ctx.code.patch_b(entry.break_patches[bi], end_w);
            }
        }
    }
    LoweredVal::unit()
}

// ---- Standard Function Body Lowering (`lower_mono_fn_inst`) -----------------------------------------

/// Receives all incoming AAPCS64 parameters into local stack slots safely:
/// Pass 1 saves every register (`x0..x7`) BEFORE Pass 2 emits any `bl _memcpy` for `> 16B` params.
/// Collects the set of dense enum discriminants `0..n_vars` that top-level pattern `pat_id` can match.
/// Returns `false` if the pattern is not a simple enum/OR/wildcard/ident pattern (falls back to linear match).
fn collect_pat_enum_discrs(
    src: &str,
    arena: &AstArena,
    tys: &MonoTyArena,
    enum_ty: u32,
    pat_id: PatId,
    matched: &mut Vec<bool>,
) -> bool with Alloc + div {
    let Option::Some(p) = arena.pats.get(pat_id) else {
        return false;
    };
    let n_vars = tys.layouts[enum_ty as usize].variants.len();
    match &p.kind {
        PatKind::Wild => {
            for d in 0usize..n_vars {
                matched.update(d, |v| { *v = true; });
            }
            true
        }
        PatKind::Ident { name, subpat, .. } => {
            if let Option::Some(sp) = *subpat {
                return collect_pat_enum_discrs(src, arena, tys, enum_ty, sp, matched);
            }
            let nm = mono_span_ident(src, *name);
            for vi in 0usize..n_vars {
                let vl = &tys.layouts[enum_ty as usize].variants[vi];
                if vl.name.as_str() == nm.as_str() && vl.fields.len() == 0usize {
                    let d = vl.discr as usize;
                    if d < n_vars {
                        matched.update(d, |v| { *v = true; });
                        return true;
                    }
                }
            }
            for d in 0usize..n_vars {
                matched.update(d, |v| { *v = true; });
            }
            true
        }
        PatKind::Path(epq) => {
            let nm = match epq {
                ExprPathOrQual::Path(tp) => {
                    if tp.segs.len() > 0usize {
                        mono_path_seg_str(src, tp.segs[tp.segs.len() - 1usize].kind)
                    } else {
                        String::new()
                    }
                }
                ExprPathOrQual::Qual(qp) => {
                    if qp.segs.len() > 0usize {
                        mono_path_seg_str(src, qp.segs[qp.segs.len() - 1usize].kind)
                    } else {
                        String::new()
                    }
                }
            };
            if nm.is_empty() {
                return false;
            }
            for vi in 0usize..n_vars {
                let vl = &tys.layouts[enum_ty as usize].variants[vi];
                if vl.name.as_str() == nm.as_str() {
                    let d = vl.discr as usize;
                    if d < n_vars {
                        matched.update(d, |v| { *v = true; });
                        return true;
                    }
                }
            }
            false
        }
        PatKind::TupleStruct { path, .. } | PatKind::Struct { path, .. } => {
            let nm = match path {
                ExprPathOrQual::Path(tp) => {
                    if tp.segs.len() > 0usize {
                        mono_path_seg_str(src, tp.segs[tp.segs.len() - 1usize].kind)
                    } else {
                        String::new()
                    }
                }
                ExprPathOrQual::Qual(qp) => {
                    if qp.segs.len() > 0usize {
                        mono_path_seg_str(src, qp.segs[qp.segs.len() - 1usize].kind)
                    } else {
                        String::new()
                    }
                }
            };
            for vi in 0usize..n_vars {
                let vl = &tys.layouts[enum_ty as usize].variants[vi];
                if vl.name.as_str() == nm.as_str() {
                    let d = vl.discr as usize;
                    if d < n_vars {
                        matched.update(d, |v| { *v = true; });
                        return true;
                    }
                }
            }
            false
        }
        PatKind::Or(subs) => {
            for si in 0usize..subs.len() {
                if !collect_pat_enum_discrs(src, arena, tys, enum_ty, subs[si], matched) {
                    return false;
                }
            }
            true
        }
        PatKind::Ref { inner, .. } => collect_pat_enum_discrs(src, arena, tys, enum_ty, *inner, matched),
        _ => false,
    }
}

/// Returns `W::W64` when an enum has a 4-byte tag followed by 4 bytes of padding (e.g. `Option<&T>`),
/// zeroing the padding bytes in one 64-bit store so 64-bit register returns avoid Apple Silicon store-forwarding stalls!
fn enum_tag_store_w(tys: &MonoTyArena, ety: u32, vidx: usize) -> W {
    let lay = &tys.layouts[ety as usize];
    if lay.size < 8u32 || lay.tag_size != 4u32 || vidx >= lay.variants.len() {
        return W::W32;
    }
    let vf = &lay.variants[vidx].fields;
    for fi in 0usize..vf.len() {
        if !vf[fi].is_ghost && vf[fi].size > 0u32 && vf[fi].offset < 8u32 {
            return W::W32;
        }
    }
    W::W64
}

fn emit_receive_abi_params(ctx: &mut FnCtx, abi: &AbiPlan) -> Vec<(u32, bool)> with Alloc {
    let mut recv_slots: Vec<(u32, bool)> = Vec::with_capacity(abi.params.len());

    for i in 0usize..abi.params.len() {
        let p = abi.params[i];
        if p.mode == 0u8 {
            recv_slots.push((0u32, false));
            continue;
        }
        if p.mode == 3u8 {
            // >16B by-value parameter: caller already passed pointer to caller-owned copy -> bind directly with `is_ptr = true` (ZERO prologue memcpy!)
            let ptr_s = ctx.alloc_slot(8u32, 8u32);
            ctx.code.emit_store_off(W::W64, p.reg, 31u32, ptr_s);
            recv_slots.push((ptr_s, true));
            continue;
        }
        if p.mode == 6u8 {
            let ptr_s = ctx.alloc_slot(8u32, 8u32);
            ctx.code.emit_load_off(W::W64, 9u32, 29u32, 16u32 + p.stack_off);
            ctx.code.emit_store_off(W::W64, 9u32, 31u32, ptr_s);
            recv_slots.push((ptr_s, true));
            continue;
        }
        let alloc_sz = if p.mode == 1u8 || p.mode == 4u8 {
            if p.size == 1u32 || p.size == 2u32 || p.size == 4u32 || p.size == 8u32 { p.size } else { 8u32 }
        } else {
            if p.size == 12u32 || p.size == 16u32 { p.size } else { 16u32 }
        };
        let ps = ctx.alloc_slot(alloc_sz, p.align);
        recv_slots.push((ps, false));
        if p.mode == 1u8 {
            if p.size == 1u32 {
                ctx.code.emit_store_off(W::W8, p.reg, 31u32, ps);
            } else if p.size == 2u32 {
                ctx.code.emit_store_off(W::W16, p.reg, 31u32, ps);
            } else if p.size == 4u32 {
                ctx.code.emit_store_off(W::W32, p.reg, 31u32, ps);
            } else {
                ctx.code.emit_store_off(W::W64, p.reg, 31u32, ps);
            }
        } else if p.mode == 2u8 {
            ctx.code.emit_store_off(W::W64, p.reg, 31u32, ps);
            if p.size == 12u32 {
                ctx.code.emit_store_off(W::W32, p.reg + 1u32, 31u32, ps + 8u32);
            } else {
                ctx.code.emit_store_off(W::W64, p.reg + 1u32, 31u32, ps + 8u32);
            }
        } else if p.mode == 4u8 {
            ctx.code.emit_load_off(W::W64, 9u32, 29u32, 16u32 + p.stack_off);
            if p.size == 1u32 {
                ctx.code.emit_store_off(W::W8, 9u32, 31u32, ps);
            } else if p.size == 2u32 {
                ctx.code.emit_store_off(W::W16, 9u32, 31u32, ps);
            } else if p.size == 4u32 {
                ctx.code.emit_store_off(W::W32, 9u32, 31u32, ps);
            } else {
                ctx.code.emit_store_off(W::W64, 9u32, 31u32, ps);
            }
        } else if p.mode == 5u8 {
            ctx.code.emit_load_off(W::W64, 9u32, 29u32, 16u32 + p.stack_off);
            ctx.code.emit_load_off(W::W64, 10u32, 29u32, 16u32 + p.stack_off + 8u32);
            ctx.code.emit_store_off(W::W64, 9u32, 31u32, ps);
            if p.size == 12u32 {
                ctx.code.emit_store_off(W::W32, 10u32, 31u32, ps + 8u32);
            } else {
                ctx.code.emit_store_off(W::W64, 10u32, 31u32, ps + 8u32);
            }
        }
    }
    recv_slots
}

fn lower_asm_fn_item(
    mod_st: &mut LowerModule,
    fid: FunId,
    src: &str,
    af: &AsmFnItem,
) -> EmittedFun with Alloc {
    let tpl_vec = extract_asm_template_bytes(src, &af.templates);
    let tpl = tpl_vec.as_slice();
    let mut cb = CodeBuf::new();
    if bytes_contains(tpl, b"cntvct_el0") {
        // mrs x0, cntvct_el0; ret
        cb.push(0xd53b_e040u32);
        cb.push(encode_ret());
    } else if bytes_contains(tpl, b"x29") && bytes_contains(tpl, b"mov") {
        // mov x0, x29; ret
        cb.push(0xaa1d_03e0u32);
        cb.push(encode_ret());
    } else if bytes_contains(tpl, b"ldrb") {
        // ldrb w0, [x0]; ret
        cb.push(0x3940_0000u32);
        cb.push(encode_ret());
    } else if bytes_contains(tpl, b"ldr") && bytes_contains(tpl, b":w}") {
        // ldr w0, [x0]; ret
        cb.push(0xb940_0000u32);
        cb.push(encode_ret());
    } else if bytes_contains(tpl, b"ldr") && bytes_contains(tpl, b":x}") {
        // ldr x0, [x0]; ret
        cb.push(0xf940_0000u32);
        cb.push(encode_ret());
    } else if bytes_contains(tpl, b"adrp") && bytes_contains(tpl, b"@PAGE") {
        if let Option::Some(sym_str) = extract_asm_page_symbol(tpl) {
            let eid = mod_st.intern_extern(sym_str.as_str());
            cb.emit_adrp_add(0u32, Callee::Extern(ExternId(eid)), 0i32);
            cb.push(encode_ret());
        } else {
            cb.emit_mov_imm64_val(0u32, 3u64);
            cb.emit_bl_ext(EXT_TRAP);
        }
    } else {
        cb.emit_mov_imm64_val(0u32, 3u64);
        cb.emit_bl_ext(EXT_TRAP);
    }
    cb.finalize_raw(fid)
}

fn fn_item_may_fail(
    src: &str,
    f: &FnItem,
    impl_generics_opt: Option<&Vec<GenericParamAst>>,
) -> bool with Alloc {
    let Option::Some(row) = &f.tail.row else {
        return false;
    };
    for i in 0usize..row.effects.len() {
        match &row.effects[i] {
            EffectRefAst::QualPath(_) => return true,
            EffectRefAst::Path(tp) => {
                let nsegs = tp.segs.len();
                if nsegs == 0usize {
                    continue;
                }
                let last = mono_path_seg_str(src, tp.segs[nsegs - 1usize].kind);
                if last.as_str() == "Fail" {
                    return true;
                }
                if nsegs == 1usize {
                    let nm = last.as_str();
                    if nm == "Alloc"
                        || nm == "World"
                        || nm == "Diag"
                        || nm == "Steps"
                        || nm == "Trace"
                        || nm == "div"
                        || nm == "trap"
                    {
                        continue;
                    }
                    for gi in 0usize..f.generics.len() {
                        if let GenericParamAst::Effect { name, .. } = &f.generics[gi] {
                            if mono_span_ident(src, *name).as_str() == nm {
                                return true;
                            }
                        }
                    }
                    if let Option::Some(ig) = impl_generics_opt {
                        for gi in 0usize..ig.len() {
                            if let GenericParamAst::Effect { name, .. } = &ig[gi] {
                                if mono_span_ident(src, *name).as_str() == nm {
                                    return true;
                                }
                            }
                        }
                    }
                } else if last.as_str() != "Drop" {
                    return true;
                }
            }
        }
    }
    false
}

fn lower_mono_fn_inst(
    mod_st: &mut LowerModule,
    prog: &MonoProgram,
    inst_idx: usize,
) -> EmittedFun with Alloc + div {
    if let Option::Some(spec_ef) = try_lower_special_fn(mod_st, prog, inst_idx) {
        return spec_ef;
    }

    let fid = mod_st.wl.insts[inst_idx].fid;
    let fidx = mod_st.wl.insts[inst_idx].file_idx;
    let iid = mod_st.wl.insts[inst_idx].item_id;
    let imem = mod_st.wl.insts[inst_idx].impl_member_idx;
    let self_ty = mod_st.wl.insts[inst_idx].self_ty;
    let ty_subst = clone_ty_sub(&mod_st.wl.insts[inst_idx].ty_subst);
    let const_subst = clone_const_sub(&mod_st.wl.insts[inst_idx].const_subst);
    let ret_ty = mod_st.wl.insts[inst_idx].ret_ty;
    let mut param_tys: Vec<u32> = Vec::with_capacity(mod_st.wl.insts[inst_idx].param_tys.len());
    for pi in 0usize..mod_st.wl.insts[inst_idx].param_tys.len() {
        param_tys.push(mod_st.wl.insts[inst_idx].param_tys[pi]);
    }

    // Locate `FnItem` body & parameter patterns (or lower `ItemKind::AsmFn` directly)
    let mut body_opt: Option<BlockId> = Option::None;
    let mut has_self = false;
    let mut param_pats: Vec<PatId> = Vec::new();
    let mut fn_short_name = String::new();
    let mut fn_may_fail = false;
    let arena = prog.file_arena(fidx);
    let fn_src = prog.file_src(fidx);
    if let Option::Some(it) = arena.items.get(iid) {
        if imem.is_none() {
            if let ItemKind::AsmFn(af) = &it.kind {
                return lower_asm_fn_item(mod_st, fid, fn_src, af);
            }
        }
        let mut impl_gens: Option<&Vec<GenericParamAst>> = Option::None;
        let f_opt: Option<&FnItem> = match imem {
            Option::None => match &it.kind { ItemKind::Fn(f) => Option::Some(f), _ => Option::None },
            Option::Some(mi) => match &it.kind {
                ItemKind::Impl(imp) => {
                    impl_gens = Option::Some(&imp.generics);
                    if mi < imp.members.len() {
                        match &imp.members[mi].kind { ImplMemberKind::Fn(f) => Option::Some(f), _ => Option::None }
                    } else {
                        Option::None
                    }
                }
                _ => Option::None,
            },
        };
        if let Option::Some(f) = f_opt {
            fn_short_name = mono_decl_ident(fn_src, f.name);
            fn_may_fail = fn_item_may_fail(fn_src, f, impl_gens);
            body_opt = f.body;
            if let Option::Some(sp) = f.params.self_param {
                if !sp.is_ghost {
                    has_self = true;
                }
            }
            for pi in 0usize..f.params.params.len() {
                if !f.params.params[pi].is_ghost {
                    param_pats.push(f.params.params[pi].pat);
                }
            }
        }
    }

    let Option::Some(body_bid) = body_opt else {
        // Bodiless non-prim function: emit trap
        let mut cb = CodeBuf::new();
        cb.emit_mov_imm64_val(0u32, 3u64);
        cb.emit_bl_ext(EXT_TRAP);
        return cb.finalize_raw(fid);
    };

    let abi = compute_abi_plan(prog, &mut mod_st.wl.tys, param_tys.as_slice(), ret_ty);
    let mut ctx = FnCtx::new(
        fidx,
        iid,
        imem,
        self_ty,
        ty_subst,
        const_subst,
        ret_ty,
        abi.ret_mode,
    );
    ctx.may_fail = fn_may_fail;
    ctx.record_layouts = mod_st.record_layouts;

    // Save indirect result pointer `x8` if `ret_mode == 3`
    if abi.ret_mode == 3u8 {
        ctx.ret_ptr_slot = ctx.alloc_slot(8u32, 8u32);
        ctx.code.emit_store_off(W::W64, 8u32, 31u32, ctx.ret_ptr_slot);
    }

    // Receive all incoming AAPCS64 parameters into local stack slots (saving all regs before any `_memcpy`)
    let recv_slots = emit_receive_abi_params(&mut ctx, &abi);

    // Bind `self` and parameter patterns into root scope
    let mut p_cursor: usize = 0usize;
    if has_self && p_cursor < recv_slots.len() {
        let (sslot, sis_ptr) = recv_slots[p_cursor];
        ctx.bind_local(String::from_str("self"), param_tys[p_cursor], sslot, sis_ptr);
        p_cursor += 1usize;
    }
    let mut dummy_fails: Vec<usize> = Vec::new();
    let fn_src = prog.file_src(fidx);
    for pi in 0usize..param_pats.len() {
        if p_cursor >= recv_slots.len() {
            break;
        }
        let (pslot, pis_ptr) = recv_slots[p_cursor];
        let mut bound_fast = false;
        if let Option::Some(pat_node) = arena.pats.get(param_pats[pi]) {
            match &pat_node.kind {
                PatKind::Wild => {
                    bound_fast = true;
                }
                PatKind::Ident { name, subpat: Option::None, .. } => {
                    let nm = mono_span_ident(fn_src, *name);
                    ctx.bind_local(nm, param_tys[p_cursor], pslot, pis_ptr);
                    bound_fast = true;
                }
                _ => {}
            }
        }
        if !bound_fast {
            let lv = LoweredVal {
                ty: param_tys[p_cursor],
                slot: pslot,
                is_lval: true,
                is_ptr: pis_ptr,
                is_never: false,
            };
            emit_pat_match(&mut ctx, mod_st, prog, param_pats[pi], lv, 0u8, &mut dummy_fails);
        }
        p_cursor += 1usize;
    }

    // Lower function body
    let body_res = ctx.lower_block(mod_st, prog, body_bid, Option::Some(ret_ty), Option::None);
    ctx.emit_defers_down_to(mod_st, prog, 0usize);
    if !body_res.is_never {
        ctx.emit_return_val(mod_st, prog, body_res);
    }
    ctx.emit_fail_unwind_epilogue();

    // Epilogue (shared by all `return`s, fall-through, and unwind)
    let epi_w = ctx.code.cur_word();
    for ri in 0usize..ctx.ret_patches.len() {
        ctx.code.patch_b(ctx.ret_patches[ri], epi_w);
    }
    ctx.code.push_res(encode_add_sub_imm(W::W64, false, false, 31u32, 29u32, 0u32, false), "fn: epi_sp");
    ctx.code.push_res(encode_stp_ldp(true, 1u32, 29u32, 30u32, 31u32, 2i32), "fn: epi_ldp");
    ctx.code.push(encode_ret());

    let max_f = ctx.max_frame_off;
    if !ctx.code.err.is_empty() {
        mod_st.record_err(ctx.code.err.as_str());
    }
    let FnCtx { code, record_layouts, raw_call_sites, .. } = ctx;
    if record_layouts {
        let sym_name = mod_st.wl.insts[inst_idx].sym_name.clone();
        let fn_path = match self_ty {
            Option::Some(st) => {
                let tk = mod_st.wl.tys.type_key(st);
                join_two(tk.as_str(), fn_short_name.as_str())
            }
            Option::None => join_two(prog.file_mod_path(fidx), fn_short_name.as_str()),
        };
        let (ef, layout) = code.finalize_with_prologue_and_layout(
            fid,
            max_f,
            sym_name,
            fn_path,
            raw_call_sites,
        );
        mod_st.frame_layouts.push(layout);
        ef
    } else {
        let _ = raw_call_sites;
        code.finalize_with_prologue(fid, max_f)
    }
}

// ---- Public Multi-Crate Compilation Entry Points ----------------------------------------------------

/// Runs worklist-driven monomorphization and AArch64 lowering starting from `entry_full_path`,
/// optionally recording generic post-RA call-site frame layouts (disabling ICF/peephole deletion).
fn run_emit_worklist_with_layouts(
    prog: &MonoProgram,
    entry_full_path: &str,
    entry_sym_name: &str,
    record_layouts: bool,
) -> Result<LowerModule, String> with Alloc + div {
    let resolved_entry = resolve_default_entry_path(prog, entry_full_path);
    let mut mod_st = LowerModule::new();
    mod_st.record_layouts = record_layouts;
    let entry_opt = mod_st.wl.lookup_fn_by_full_path(
        prog,
        resolved_entry.as_str(),
        Option::Some(entry_sym_name),
    );
    if entry_opt.is_none() {
        let mut msg = String::from_str("a64_lower: entry function not found: ");
        msg.push_str(resolved_entry.as_str());
        return Result::Err(msg);
    }

    while let Option::Some(inst_idx) = mod_st.wl.pop_next() {
        let sym = mod_st.wl.insts[inst_idx].sym_name.clone();
        let ef = lower_mono_fn_inst(&mut mod_st, prog, inst_idx);
        if mod_st.wl.tys.unknown_len {
            mod_st.record_err("a64_lower: an array length that cannot be evaluated is not supported");
        }
        if mod_st.wl.tys.oversized {
            mod_st.record_err("a64_lower: a type of 2 GiB or more is not supported");
        }
        if !mod_st.wl.ambiguous.is_empty() {
            let why = mod_st.wl.ambiguous.clone();
            mod_st.record_err(why.as_str());
        }
        if !mod_st.first_err.is_empty() {
            let mut full = mod_st.first_err.clone();
            full.push_str(" [fn=");
            full.push_str(sym.as_str());
            full.push_str("]");
            return Result::Err(full);
        }
        mod_st.push_emitted(ef, sym);
    }
    if !mod_st.record_layouts {
        icf_fold_module(&mut mod_st, entry_sym_name);
    }
    Result::Ok(mod_st)
}

/// Runs worklist-driven monomorphization and AArch64 lowering starting from `entry_full_path`.
fn run_emit_worklist(
    prog: &MonoProgram,
    entry_full_path: &str,
    entry_sym_name: &str,
) -> Result<LowerModule, String> with Alloc + div {
    run_emit_worklist_with_layouts(prog, entry_full_path, entry_sym_name, false)
}

fn icf_reloc_kind_tag(k: A64RelocKind) -> u64 {
    match k {
        A64RelocKind::Bl26 => 1u64,
        A64RelocKind::AdrpPage21 => 2u64,
        A64RelocKind::AddLo12 => 3u64,
        _ => 4u64,
    }
}

fn icf_hash_fun(ef: &EmittedFun) -> u64 {
    let prime: u64 = 0x0000_0100_0000_01b3u64;
    let clen = ef.code.len();
    let rlen = ef.relocs.len();
    let mut h: u64 = 0xcbf2_9ce4_8422_2325u64;
    h = (h ^ (clen as u64)).wrapping_mul(prime);
    h = (h ^ (rlen as u64)).wrapping_mul(prime);
    let wcnt = clen / 4usize;
    for wi in 0usize..wcnt {
        let bi = wi * 4usize;
        let w = (ef.code[bi] as u64)
            | ((ef.code[bi + 1usize] as u64) << 8u64)
            | ((ef.code[bi + 2usize] as u64) << 16u64)
            | ((ef.code[bi + 3usize] as u64) << 24u64);
        h = (h ^ w).wrapping_mul(prime);
    }
    for bi in (wcnt * 4usize)..clen {
        h = (h ^ (ef.code[bi] as u64)).wrapping_mul(prime);
    }
    let self_raw = ef.fid.raw();
    for ri in 0usize..rlen {
        let r = &ef.relocs[ri];
        h = (h ^ (r.pc_off as u64)).wrapping_mul(prime);
        h = (h ^ icf_reloc_kind_tag(r.kind)).wrapping_mul(prime);
        match r.target {
            Callee::Direct(dfid) => {
                let raw = dfid.raw();
                if raw == self_raw {
                    h = (h ^ 0x5345_4c46_0000_0001u64).wrapping_mul(prime);
                } else {
                    h = (h ^ 1u64).wrapping_mul(prime);
                    h = (h ^ raw).wrapping_mul(prime);
                }
            }
            Callee::Extern(eid) => {
                h = (h ^ 2u64).wrapping_mul(prime);
                h = (h ^ eid.0).wrapping_mul(prime);
            }
        }
        h = (h ^ (r.addend.cast_unsigned() as u64)).wrapping_mul(prime);
    }
    h
}

fn icf_funs_equal(a: &EmittedFun, b: &EmittedFun) -> bool {
    let clen = a.code.len();
    if clen != b.code.len() {
        return false;
    }
    let rlen = a.relocs.len();
    if rlen != b.relocs.len() {
        return false;
    }
    let a_self = a.fid.raw();
    let b_self = b.fid.raw();
    for ri in 0usize..rlen {
        let ra = &a.relocs[ri];
        let rb = &b.relocs[ri];
        if ra.pc_off != rb.pc_off || ra.addend != rb.addend {
            return false;
        }
        if icf_reloc_kind_tag(ra.kind) != icf_reloc_kind_tag(rb.kind) {
            return false;
        }
        let tgt_eq = match ra.target {
            Callee::Direct(da) => match rb.target {
                Callee::Direct(db) => {
                    let da_self = da.raw() == a_self;
                    let db_self = db.raw() == b_self;
                    if da_self && db_self {
                        true
                    } else if da_self || db_self {
                        false
                    } else {
                        da.raw() == db.raw()
                    }
                }
                Callee::Extern(_) => false,
            },
            Callee::Extern(ea) => match rb.target {
                Callee::Extern(eb) => ea.0 == eb.0,
                Callee::Direct(_) => false,
            },
        };
        if !tgt_eq {
            return false;
        }
    }
    for bi in 0usize..clen {
        if a.code[bi] != b.code[bi] {
            return false;
        }
    }
    true
}

/// Garbage-collects emitted functions unreachable from `entry_sym_name` (e.g. fully-inlined helpers),
/// then runs Identical Code Folding (ICF) to fixed point (up to 12 rounds).
fn icf_fold_module(mod_st: &mut LowerModule, entry_sym_name: &str) with Alloc {
    // Phase 0: Dead-function GC via BFS from `entry_sym_name`
    let n0 = mod_st.emitted_funs.len();
    if n0 > 1usize {
        let mut fid_to_idx: HashMap<u64, usize> = HashMap::with_capacity(n0 * 2usize);
        let mut entry_idx_opt: Option<usize> = Option::None;
        for i in 0usize..n0 {
            let _ = fid_to_idx.insert(mod_st.emitted_funs[i].fid.raw(), i);
            if mod_st.emitted_syms[i].as_str() == entry_sym_name {
                entry_idx_opt = Option::Some(i);
            }
        }
        if let Option::Some(eidx) = entry_idx_opt {
            let mut live: Vec<bool> = Vec::with_capacity(n0);
            for _ in 0usize..n0 {
                live.push(false);
            }
            let mut work: Vec<usize> = Vec::with_capacity(n0);
            live.update(eidx, |v| { *v = true; });
            work.push(eidx);
            let mut head: usize = 0usize;
            for _step in 0usize..n0 {
                if head >= work.len() {
                    break;
                }
                let ci = work[head];
                head += 1usize;
                let rlen = mod_st.emitted_funs[ci].relocs.len();
                for ri in 0usize..rlen {
                    if let Callee::Direct(dfid) = mod_st.emitted_funs[ci].relocs[ri].target {
                        let raw = dfid.raw();
                        if let Option::Some(ti_ref) = fid_to_idx.get(&raw) {
                            let ti = *ti_ref;
                            if !live[ti] {
                                live.update(ti, |v| { *v = true; });
                                work.push(ti);
                            }
                        }
                    }
                }
            }
            if work.len() < n0 {
                let mut old_funs = std::mem::replace(&mut mod_st.emitted_funs, Vec::new());
                let mut old_syms = std::mem::replace(&mut mod_st.emitted_syms, Vec::new());
                let mut rev_funs: Vec<EmittedFun> = Vec::with_capacity(n0);
                let mut rev_syms: Vec<String> = Vec::with_capacity(n0);
                for _ in 0usize..n0 {
                    if let Option::Some(ef) = old_funs.pop() { rev_funs.push(ef); }
                    if let Option::Some(sy) = old_syms.pop() { rev_syms.push(sy); }
                }
                let mut new_funs: Vec<EmittedFun> = Vec::with_capacity(work.len());
                let mut new_syms: Vec<String> = Vec::with_capacity(work.len());
                for i in 0usize..n0 {
                    let ef = match rev_funs.pop() { Option::Some(x) => x, Option::None => break };
                    let sy = match rev_syms.pop() { Option::Some(x) => x, Option::None => break };
                    if live[i] {
                        new_funs.push(ef);
                        new_syms.push(sy);
                    }
                }
                mod_st.emitted_funs = new_funs;
                mod_st.emitted_syms = new_syms;
            }
        }
    }

    // Phase 1: Fixed-point Identical Code Folding (up to 12 rounds) via deterministic FNV-1a bucket hashing
    for _round in 0usize..12usize {
        let n = mod_st.emitted_funs.len();
        let mut bucket_head: HashMap<u64, usize> = HashMap::with_capacity(n * 2usize);
        let mut bucket_next: Vec<usize> = Vec::with_capacity(n);
        let mut remap: HashMap<u64, FunId> = HashMap::new();
        let mut keep: Vec<bool> = Vec::with_capacity(n);
        for i in 0usize..n {
            let ef = &mod_st.emitted_funs[i];
            let sym = mod_st.emitted_syms[i].as_str();
            if sym == entry_sym_name {
                bucket_next.push(n);
                keep.push(true);
                continue;
            }
            let h = icf_hash_fun(ef);
            let mut found_canon: Option<FunId> = Option::None;
            let mut prev_head: usize = n;
            if let Option::Some(head_ref) = bucket_head.get(&h) {
                prev_head = *head_ref;
                let mut cur = prev_head;
                for _probe in 0usize..n {
                    if cur >= i {
                        break;
                    }
                    if icf_funs_equal(&mod_st.emitted_funs[cur], ef) {
                        found_canon = Option::Some(mod_st.emitted_funs[cur].fid);
                        break;
                    }
                    cur = bucket_next[cur];
                }
            }
            match found_canon {
                Option::Some(canon_fid) => {
                    let _ = remap.insert(ef.fid.raw(), canon_fid);
                    bucket_next.push(n);
                    keep.push(false);
                }
                Option::None => {
                    bucket_next.push(prev_head);
                    let _ = bucket_head.insert(h, i);
                    keep.push(true);
                }
            }
        }
        if remap.len() == 0usize {
            break;
        }
        let mut new_funs: Vec<EmittedFun> = Vec::with_capacity(n);
        let mut new_syms: Vec<String> = Vec::with_capacity(n);
        let mut old_funs = std::mem::replace(&mut mod_st.emitted_funs, Vec::new());
        let mut old_syms = std::mem::replace(&mut mod_st.emitted_syms, Vec::new());
        let mut rev_funs: Vec<EmittedFun> = Vec::with_capacity(n);
        let mut rev_syms: Vec<String> = Vec::with_capacity(n);
        for _ in 0usize..n {
            if let Option::Some(ef) = old_funs.pop() { rev_funs.push(ef); }
            if let Option::Some(sy) = old_syms.pop() { rev_syms.push(sy); }
        }
        for i in 0usize..n {
            let mut ef = match rev_funs.pop() { Option::Some(x) => x, Option::None => break };
            let sy = match rev_syms.pop() { Option::Some(x) => x, Option::None => break };
            if !keep[i] {
                continue;
            }
            for ri in 0usize..ef.relocs.len() {
                if let Callee::Direct(dfid) = ef.relocs[ri].target {
                    let raw = dfid.raw();
                    if let Option::Some(cf) = remap.get(&raw) {
                        let cf_val = *cf;
                        ef.relocs.update(ri, |r| { r.target = Callee::Direct(cf_val); });
                    }
                }
            }
            new_funs.push(ef);
            new_syms.push(sy);
        }
        mod_st.emitted_funs = new_funs;
        mod_st.emitted_syms = new_syms;
    }
}

/// Serializes emitted functions & rodata into a raw Apple Silicon ARM64 Mach-O relocatable `.o`.
fn pack_macho_output(
    mod_st: &LowerModule,
    mono_us: u64,
    emit_us: u64,
    macho_us: u64,
) -> Result<MultiA64Output, String> with Alloc {
    let obj = match build_a64_macho_object_full(
        mod_st.emitted_funs.as_slice(),
        mod_st.emitted_syms.as_slice(),
        mod_st.ext_names.as_slice(),
        mod_st.rodata.as_slice(),
        "__tl_rodata",
        Option::Some(EXT_RODATA),
        Vec::new(),
    ) {
        Result::Ok(o) => o,
        Result::Err(_) => return Result::Err(String::from_str("a64_lower: build_a64_macho_object_full failed")),
    };
    let obj_bytes = match write_macho64_object(&obj) {
        Result::Ok(b) => b,
        Result::Err(_) => return Result::Err(String::from_str("a64_lower: write_macho64_object failed")),
    };
    let mut total_insns: usize = 0usize;
    for i in 0usize..mod_st.emitted_funs.len() {
        total_insns += mod_st.emitted_funs[i].code.len() / 4usize;
    }
    Result::Ok(MultiA64Output {
        obj_bytes,
        fun_count: mod_st.emitted_funs.len(),
        total_insns,
        rodata_bytes: mod_st.rodata.len(),
        mono_us,
        emit_us,
        macho_us,
    })
}

/// Serializes emitted functions, rodata, and optional userland read-only `ExtraSection`s
/// into a raw Apple Silicon ARM64 Mach-O relocatable `.o`.
pub fn pack_macho_output_with_extras(
    mod_st: &LowerModule,
    extras: &[ExtraSection],
    mono_us: u64,
    emit_us: u64,
) -> Result<MultiA64Output, String> with World + Alloc {
    let t0 = lower_now_ns();
    let obj = match build_a64_macho_object_full(
        mod_st.emitted_funs.as_slice(),
        mod_st.emitted_syms.as_slice(),
        mod_st.ext_names.as_slice(),
        mod_st.rodata.as_slice(),
        "__tl_rodata",
        Option::Some(EXT_RODATA),
        Vec::new(),
    ) {
        Result::Ok(o) => o,
        Result::Err(_) => return Result::Err(String::from_str("a64_lower: build_a64_macho_object_full failed")),
    };
    let obj_bytes = match write_macho64_object_with_extras(&obj, extras) {
        Result::Ok(b) => b,
        Result::Err(_) => return Result::Err(String::from_str("a64_lower: write_macho64_object_with_extras failed")),
    };
    let t1 = lower_now_ns();
    let macho_us = t1.saturating_sub(t0) / 1000u64;
    let mut total_insns: usize = 0usize;
    for i in 0usize..mod_st.emitted_funs.len() {
        total_insns += mod_st.emitted_funs[i].code.len() / 4usize;
    }
    Result::Ok(MultiA64Output {
        obj_bytes,
        fun_count: mod_st.emitted_funs.len(),
        total_insns,
        rodata_bytes: mod_st.rodata.len(),
        mono_us,
        emit_us,
        macho_us,
    })
}

/// Loads `manifest_path` (plus an optional standalone extra `.tl` entry file when `extra_file_path`
/// is non-empty), lowers `entry_full_path`, and returns `(LowerModule, mono_us, emit_us)` so
/// callers can inspect `mod_st.frame_layouts` before packing the Mach-O object.
pub fn compile_entry_with_layouts(
    manifest_path: &str,
    extra_mod_path: &str,
    extra_file_path: &str,
    entry_full_path: &str,
    entry_sym_name: &str,
    checked: Option<Checked>,
    record_layouts: bool,
) -> Result<(LowerModule, u64, u64), String> with World + Alloc + div {
    let t0 = lower_now_ns();
    let prog = if extra_file_path.len() == 0usize {
        load_mono_program(manifest_path, checked)?
    } else {
        load_mono_program_with_extra(manifest_path, extra_mod_path, extra_file_path, checked)?
    };
    let t1 = lower_now_ns();
    let mod_st = run_emit_worklist_with_layouts(&prog, entry_full_path, entry_sym_name, record_layouts)?;
    let t2 = lower_now_ns();
    let mono_us = t1.saturating_sub(t0) / 1000u64;
    let emit_us = t2.saturating_sub(t1) / 1000u64;
    Result::Ok((mod_st, mono_us, emit_us))
}

/// Loads `manifest_path` (plus an optional standalone extra `.tl` entry file when `extra_file_path`
/// is non-empty) and compiles `entry_full_path` directly to a raw Apple Silicon ARM64 Mach-O `.o`.
pub fn compile_entry_to_a64_macho(
    manifest_path: &str,
    extra_mod_path: &str,
    extra_file_path: &str,
    entry_full_path: &str,
    entry_sym_name: &str,
    checked: Option<Checked>,
) -> Result<MultiA64Output, String> with World + Alloc + div {
    let t0 = lower_now_ns();
    let prog = if extra_file_path.len() == 0usize {
        load_mono_program(manifest_path, checked)?
    } else {
        load_mono_program_with_extra(manifest_path, extra_mod_path, extra_file_path, checked)?
    };
    let t1 = lower_now_ns();
    let mod_st = run_emit_worklist(&prog, entry_full_path, entry_sym_name)?;
    let t2 = lower_now_ns();
    let mut out = pack_macho_output(&mod_st, 0u64, 0u64, 0u64)?;
    let t3 = lower_now_ns();
    out.mono_us = t1.saturating_sub(t0) / 1000u64;
    out.emit_us = t2.saturating_sub(t1) / 1000u64;
    out.macho_us = t3.saturating_sub(t2) / 1000u64;
    Result::Ok(out)
}

