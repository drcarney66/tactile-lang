//! multi-crate portable strict ISO C99 cold-bootstrap compiler (`compiler/driver/c_lower.tl`).
//!
//! Compiles any multi-crate Tactile workspace entry point directly to a single deterministic,
//! self-contained strict ISO C99 (`.c`) translation unit compiling cleanly with `clang -std=c99 -O2`
//! alongside `std/os/rt/tl_rt_posix.c` with zero `-I` flags, zero C23/GNU extensions, zero `'a`
//! lifetimes, and zero duplicate frontend or monomorphizer logic (reuses `crate::a64_mono` directly).

use crate::mono_text::mono_join_three;
use crate::a64_mono::{
    MonoProgram, MonoTy, MonoTyArena, MonoWorklist, ResolvedCall, ResolvedMethod, TY_BOOL, TY_CHAR,
    TY_I8, TY_I16, TY_I32, TY_I64, TY_ISIZE, TY_NEVER, TY_STR, TY_U8, TY_U16, TY_U32, TY_U64,
    TY_UNIT, TY_USIZE, eval_const_expr, eval_const_expr_at, eval_const_item_value, impl_self_type_key, load_mono_program, load_mono_program_with_extra, Checked,
    mono_align_up, mono_decl_ident, mono_path_seg_str, mono_push_u32_dec, mono_push_u64_dec,
    mono_span_ident, named_prim, resolve_default_entry_path, resolve_type_ast, unify_type_ast_with_mono,
};
use compiler::front::lex::{IntSuffix, Span};
use compiler::front::parse::{
    ArgAst, ArmBody, AssignOp, AstArena, AttrArgAst, AttrAst, BinOp, BlockId, ClosureBody, ExprId,
    ExprKind, ExprPathOrQual, FieldInitAst, FieldPatAst, FnItem, GenericArgAst, GenericParamAst,
    HandlerArm, ImplMemberKind, ItemId, ItemKind, LitAst, MatchArm, PatElem, PatId, PatKind,
    PathSegKind, RangeEndAst, StmtKind, TypeId, TypePathAst, UnOp,
};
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
use std::alloc::alloc::Alloc;
use std::alloc::arena::IdRange;
use std::alloc::hashmap::HashMap;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::os::time::monotonic_ns;

// ---- Public Output & Timing Helpers -----------------------------------------------------------------

/// Output summary and complete strict ISO C99 source produced by multi-crate C99 compilation.
pub struct MultiC99Output {
    pub c_source: String,
    pub fun_count: usize,
    pub line_count: usize,
    pub rodata_bytes: usize,
    pub mono_us: u64,
    pub emit_us: u64,
}

impl Drop for MultiC99Output {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let MultiC99Output {
            c_source,
            fun_count: _,
            line_count: _,
            rodata_bytes: _,
            mono_us: _,
            emit_us: _,
        } = self;
        let _ = c_source;
    }
}

/// Output summary and per-module strict ISO C99 files produced by `--target c-dir`.
pub struct MultiC99DirOutput {
    pub files: Vec<(String, String)>,
    pub fun_count: usize,
    pub unique_fun_count: usize,
    pub total_bytes: usize,
    pub total_lines: usize,
    pub rodata_bytes: usize,
    pub mono_us: u64,
    pub emit_us: u64,
}

impl Drop for MultiC99DirOutput {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let MultiC99DirOutput {
            files,
            fun_count: _,
            unique_fun_count: _,
            total_bytes: _,
            total_lines: _,
            rodata_bytes: _,
            mono_us: _,
            emit_us: _,
        } = self;
        let _ = files;
    }
}

fn c_now_ns() -> u64 with World {
    match monotonic_ns() {
        Result::Ok(ns) => ns,
        Result::Err(_) => 0u64,
    }
}

fn count_newlines(s: &str) -> usize {
    let bs = s.as_bytes();
    let mut n: usize = 0usize;
    for i in 0usize..bs.len() {
        if bs[i] == 10u8 {
            n += 1usize;
        }
    }
    n
}

// ---- String, Path, Hashing, Sorting & Canonical Type Helpers ----------------------------------------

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

fn fnv1a_64_bytes(bs: &[u8]) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325u64;
    for i in 0usize..bs.len() {
        h ^= bs[i] as u64;
        h = h.wrapping_mul(0x0100_0000_01b3u64);
    }
    if h == 0u64 { 1u64 } else { h }
}

fn fnv1a_64(s: &str) -> u64 {
    fnv1a_64_bytes(s.as_bytes())
}

fn fnv1a_64_salted(s: &str, salt: u64) -> u64 {
    let bs = s.as_bytes();
    let mut h: u64 = 0xcbf2_9ce4_8422_2325u64 ^ salt;
    for i in 0usize..bs.len() {
        h ^= bs[i] as u64;
        h = h.wrapping_mul(0x0100_0000_01b3u64);
    }
    if h == 0u64 { 1u64 } else { h }
}

fn push_hex_u64_n(out: &mut String, v: u64, n_nibbles: usize) with Alloc {
    let hex = b"0123456789abcdef";
    let mut i = n_nibbles;
    while i > 0usize
        decreases i
    {
        i -= 1usize;
        let shift = u32::truncate(i * 4usize);
        let nib = ((v >> shift) & 0xfu64) as usize;
        out.push(hex[nib] as char);
    }
}

fn str_lt(a: &str, b: &str) -> bool {
    let ab = a.as_bytes();
    let bb = b.as_bytes();
    let m = if ab.len() < bb.len() { ab.len() } else { bb.len() };
    for i in 0usize..m {
        if ab[i] != bb[i] {
            return ab[i] < bb[i];
        }
    }
    ab.len() < bb.len()
}

fn sift_down_str_idx(keys: &Vec<String>, order: &mut Vec<usize>, start: usize, end: usize) {
    let mut root = start;
    while (root * 2usize + 1usize) < end
        decreases end - root
    {
        let left = root * 2usize + 1usize;
        let right = left + 1usize;
        let mut swap_idx = root;
        if str_lt(keys[order[swap_idx]].as_str(), keys[order[left]].as_str()) {
            swap_idx = left;
        }
        if right < end && str_lt(keys[order[swap_idx]].as_str(), keys[order[right]].as_str()) {
            swap_idx = right;
        }
        if swap_idx == root {
            return;
        }
        let a = order[root];
        let b = order[swap_idx];
        order.update(root, |v| { *v = b; });
        order.update(swap_idx, |v| { *v = a; });
        root = swap_idx;
    }
}

fn heapsort_str_indices(keys: &Vec<String>, order: &mut Vec<usize>) {
    let n = order.len();
    if n <= 1usize {
        return;
    }
    let mut start = n / 2usize;
    while start > 0usize
        decreases start
    {
        start -= 1usize;
        sift_down_str_idx(keys, order, start, n);
    }
    let mut end = n;
    while end > 1usize
        decreases end
    {
        end -= 1usize;
        let a = order[0usize];
        let b = order[end];
        order.update(0usize, |v| { *v = b; });
        order.update(end, |v| { *v = a; });
        sift_down_str_idx(keys, order, 0usize, end);
    }
}

fn push_sanitized_c_ident(out: &mut String, s: &str) with Alloc {
    let bs = s.as_bytes();
    let mut i: usize = 0usize;
    if bs.len() >= 2usize && bs[0usize] == b'r' && bs[1usize] == b'#' {
        i = 2usize;
    }
    let mut prev_us = false;
    while i < bs.len()
        decreases bs.len() - i
    {
        let c = bs[i];
        let is_alnum = (c >= b'A' && c <= b'Z') || (c >= b'a' && c <= b'z') || (c >= b'0' && c <= b'9');
        if is_alnum {
            out.push(c as char);
            prev_us = false;
        } else if c == b'_' {
            out.push('_');
            prev_us = true;
        } else {
            if !prev_us {
                out.push('_');
                prev_us = true;
            }
        }
        i += 1usize;
    }
}

fn push_ascii_comment(out: &mut String, text: &str) with Alloc {
    out.push_str("/* ");
    let bs = text.as_bytes();
    let mut prev_star = false;
    for i in 0usize..bs.len() {
        let b = bs[i];
        if prev_star && b == b'/' {
            out.push(' ');
        }
        if b >= 0x20u8 && b <= 0x7eu8 {
            out.push(b as char);
            prev_star = b == b'*';
        } else {
            out.push('?');
            prev_star = false;
        }
    }
    out.push_str(" */\n");
}

fn canonical_mono_ty_desc(tys: &MonoTyArena, ty_id: u32, out: &mut String, depth: u32) with Alloc + div {
    if depth >= 48u32 {
        out.push('_');
        return;
    }
    match tys.get(ty_id) {
        MonoTy::Unit => out.push_str("()"),
        MonoTy::Never => out.push('!'),
        MonoTy::Bool => out.push_str("bool"),
        MonoTy::Char => out.push_str("char"),
        MonoTy::U8 => out.push_str("u8"),
        MonoTy::U16 => out.push_str("u16"),
        MonoTy::U32 => out.push_str("u32"),
        MonoTy::U64 => out.push_str("u64"),
        MonoTy::Usize => out.push_str("usize"),
        MonoTy::I8 => out.push_str("i8"),
        MonoTy::I16 => out.push_str("i16"),
        MonoTy::I32 => out.push_str("i32"),
        MonoTy::I64 => out.push_str("i64"),
        MonoTy::Isize => out.push_str("isize"),
        MonoTy::Str => out.push_str("str"),
        MonoTy::Slice(e) => {
            out.push('[');
            canonical_mono_ty_desc(tys, *e, out, depth + 1u32);
            out.push(']');
        }
        MonoTy::MutSlice(e) => {
            out.push_str("&mut [");
            canonical_mono_ty_desc(tys, *e, out, depth + 1u32);
            out.push(']');
        }
        MonoTy::Ref(e) => {
            out.push('&');
            canonical_mono_ty_desc(tys, *e, out, depth + 1u32);
        }
        MonoTy::MutRef(e) => {
            out.push_str("&mut ");
            canonical_mono_ty_desc(tys, *e, out, depth + 1u32);
        }
        MonoTy::Ptr(e) => {
            out.push_str("*const ");
            canonical_mono_ty_desc(tys, *e, out, depth + 1u32);
        }
        MonoTy::MutPtr(e) => {
            out.push_str("*mut ");
            canonical_mono_ty_desc(tys, *e, out, depth + 1u32);
        }
        MonoTy::Array(e, n) => {
            out.push('[');
            canonical_mono_ty_desc(tys, *e, out, depth + 1u32);
            out.push_str("; ");
            mono_push_u64_dec(out, *n);
            out.push(']');
        }
        MonoTy::Tuple(es) => {
            out.push('(');
            for i in 0usize..es.len() {
                if i > 0usize {
                    out.push_str(", ");
                }
                canonical_mono_ty_desc(tys, es[i], out, depth + 1u32);
            }
            out.push(')');
        }
        MonoTy::Struct { mod_path, name, targs } | MonoTy::Enum { mod_path, name, targs } => {
            if !mod_path.is_empty() {
                out.push_str(mod_path.as_str());
                out.push_str("::");
            }
            out.push_str(name.as_str());
            if targs.len() > 0usize {
                out.push('<');
                for i in 0usize..targs.len() {
                    if i > 0usize {
                        out.push_str(", ");
                    }
                    canonical_mono_ty_desc(tys, targs[i], out, depth + 1u32);
                }
                out.push('>');
            }
        }
        MonoTy::FnPtr { params, ret } => {
            out.push_str("fn(");
            for i in 0usize..params.len() {
                if i > 0usize {
                    out.push_str(", ");
                }
                canonical_mono_ty_desc(tys, params[i], out, depth + 1u32);
            }
            out.push_str(") -> ");
            canonical_mono_ty_desc(tys, *ret, out, depth + 1u32);
        }
    }
}

fn canonical_fail_type_tag(tys: &MonoTyArena, ty_id: u32) -> u64 with Alloc + div {
    let mut desc = String::with_capacity(48usize);
    canonical_mono_ty_desc(tys, ty_id, &mut desc, 0u32);
    fnv1a_64(desc.as_str())
}

fn fn_item_may_fail(src: &str, f: &FnItem) -> bool with Alloc {
    for gi in 0usize..f.generics.len() {
        if let GenericParamAst::Effect { .. } = &f.generics[gi] {
            return true;
        }
    }
    if let Option::Some(row) = &f.tail.row {
        for ei in 0usize..row.effects.len() {
            match &row.effects[ei] {
                compiler::front::parse::EffectRefAst::QualPath(qp) => {
                    if qp.segs.len() == 0usize {
                        return true;
                    }
                    let last = mono_path_seg_str(src, qp.segs[qp.segs.len() - 1usize].kind);
                    if last.as_str() != "Drop" {
                        return true;
                    }
                }
                compiler::front::parse::EffectRefAst::Path(tp) => {
                    if tp.segs.len() == 0usize {
                        continue;
                    }
                    let last = mono_path_seg_str(src, tp.segs[tp.segs.len() - 1usize].kind);
                    let ls = last.as_str();
                    if ls == "Fail" {
                        return true;
                    }
                    if tp.segs.len() >= 2usize {
                        if ls != "Drop" {
                            return true;
                        }
                    } else {
                        let known_non_fail = ls == "Alloc"
                            || ls == "World"
                            || ls == "Diag"
                            || ls == "Steps"
                            || ls == "Trace"
                            || ls == "div"
                            || ls == "trap"
                            || ls == "Prover"
                            || ls == "Emit"
                            || ls == "Log"
                            || ls == "Clock"
                            || ls == "Rng"
                            || ls == "Query";
                        if !known_non_fail {
                            return true;
                        }
                    }
                }
            }
        }
    }
    false
}

fn c_bytes_find(hay: &[u8], needle: &[u8]) -> Option<usize> {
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

fn c_bytes_contains(hay: &[u8], needle: &[u8]) -> bool {
    c_bytes_find(hay, needle).is_some()
}

fn c_extract_asm_template_bytes(src: &str, templates: &Vec<Span>) -> Vec<u8> with Alloc {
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

fn c_extract_asm_page_symbol(tpl: &[u8]) -> Option<String> with Alloc {
    let Option::Some(pos) = c_bytes_find(tpl, b"@PAGE") else {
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

fn is_law_ref_struct_c(mod_st: &CModule, prog: &MonoProgram, ty_id: u32) -> bool with Alloc {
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
fn c_cast_target(prog: &MonoProgram, file_idx: usize, target: &Vec<PathSegKind>) -> Option<u32> with Alloc {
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

// ---- Strict ISO C99 Type Classification & Expression Helpers ----------------------------------------

const CK_ZST: u8 = 0u8;
const CK_SCALAR: u8 = 1u8;
const CK_AGG: u8 = 2u8;

fn is_c_scalar_ty(tys: &MonoTyArena, ty_id: u32) -> bool {
    match tys.get(ty_id) {
        MonoTy::Bool
        | MonoTy::Char
        | MonoTy::U8
        | MonoTy::U16
        | MonoTy::U32
        | MonoTy::U64
        | MonoTy::Usize
        | MonoTy::I8
        | MonoTy::I16
        | MonoTy::I32
        | MonoTy::I64
        | MonoTy::Isize
        | MonoTy::Ref(_)
        | MonoTy::MutRef(_)
        | MonoTy::Ptr(_)
        | MonoTy::MutPtr(_) => true,
        _ => false,
    }
}

fn c_ty_kind(prog: &MonoProgram, tys: &mut MonoTyArena, ty_id: u32) -> u8 with Alloc + div {
    if is_c_scalar_ty(tys, ty_id) {
        return CK_SCALAR;
    }
    let sz = tys.size_of(prog, ty_id);
    if sz == 0u32 {
        CK_ZST
    } else {
        CK_AGG
    }
}

fn c_scalar_type_name(tys: &MonoTyArena, ty_id: u32) -> &str {
    match tys.get(ty_id) {
        MonoTy::Bool | MonoTy::U8 => "u8",
        MonoTy::I8 => "i8",
        MonoTy::U16 => "u16",
        MonoTy::I16 => "i16",
        MonoTy::U32 | MonoTy::Char => "u32",
        MonoTy::I32 => "i32",
        MonoTy::U64 | MonoTy::Usize => "u64",
        MonoTy::I64 | MonoTy::Isize => "i64",
        MonoTy::Ref(_) | MonoTy::MutRef(_) | MonoTy::Ptr(_) | MonoTy::MutPtr(_) => "u8 *",
        _ => "u64",
    }
}

fn c_scalar_helper_suf(tys: &MonoTyArena, ty_id: u32) -> &str {
    match tys.get(ty_id) {
        MonoTy::Bool | MonoTy::U8 => "u8",
        MonoTy::I8 => "i8",
        MonoTy::U16 => "u16",
        MonoTy::I16 => "i16",
        MonoTy::U32 | MonoTy::Char => "u32",
        MonoTy::I32 => "i32",
        MonoTy::U64 | MonoTy::Usize => "u64",
        MonoTy::I64 | MonoTy::Isize => "i64",
        MonoTy::Ref(_) | MonoTy::MutRef(_) | MonoTy::Ptr(_) | MonoTy::MutPtr(_) => "ptr",
        _ => "u32",
    }
}

fn c_scalar_zero_lit(tys: &MonoTyArena, ty_id: u32) -> &str {
    if tys.is_ref_or_ptr(ty_id) {
        "((u8 *)0)"
    } else {
        "0"
    }
}

fn c_scalar_const_expr(tys: &MonoTyArena, ty_id: u32, raw_u64: u64) -> String with Alloc {
    let mut s = String::with_capacity(32usize);
    match tys.get(ty_id) {
        MonoTy::Bool => {
            s.push_str(if (raw_u64 & 1u64) != 0u64 { "(u8)1u" } else { "(u8)0u" });
        }
        MonoTy::U8 => {
            s.push_str("(u8)");
            mono_push_u64_dec(&mut s, raw_u64 & 0xffu64);
            s.push_str("u");
        }
        MonoTy::U16 => {
            s.push_str("(u16)");
            mono_push_u64_dec(&mut s, raw_u64 & 0xffffu64);
            s.push_str("u");
        }
        MonoTy::U32 | MonoTy::Char => {
            mono_push_u64_dec(&mut s, raw_u64 & 0xffff_ffffu64);
            s.push_str("u");
        }
        MonoTy::U64 | MonoTy::Usize => {
            mono_push_u64_dec(&mut s, raw_u64);
            s.push_str("UL");
        }
        MonoTy::I8 => {
            s.push_str("tl_u8_to_i8((u8)");
            mono_push_u64_dec(&mut s, raw_u64 & 0xffu64);
            s.push_str("u)");
        }
        MonoTy::I16 => {
            s.push_str("tl_u16_to_i16((u16)");
            mono_push_u64_dec(&mut s, raw_u64 & 0xffffu64);
            s.push_str("u)");
        }
        MonoTy::I32 => {
            s.push_str("tl_u32_to_i32((u32)");
            mono_push_u64_dec(&mut s, raw_u64 & 0xffff_ffffu64);
            s.push_str("u)");
        }
        MonoTy::I64 | MonoTy::Isize => {
            s.push_str("tl_u64_to_i64(");
            mono_push_u64_dec(&mut s, raw_u64);
            s.push_str("UL)");
        }
        MonoTy::Ref(_) | MonoTy::MutRef(_) | MonoTy::Ptr(_) | MonoTy::MutPtr(_) => {
            s.push_str("(u8 *)(tl_usize)");
            mono_push_u64_dec(&mut s, raw_u64);
            s.push_str("UL");
        }
        _ => {
            mono_push_u64_dec(&mut s, raw_u64);
            s.push_str("UL");
        }
    }
    s
}

/// Emits a strict UB-free C99 scalar cast expression from `from_ty` to `to_ty`.
fn c_scalar_cast_expr(tys: &MonoTyArena, from_ty: u32, to_ty: u32, expr: &str) -> String with Alloc {
    if from_ty == to_ty {
        return String::from_str(expr);
    }
    let from_ptr = tys.is_ref_or_ptr(from_ty);
    let to_ptr = tys.is_ref_or_ptr(to_ty);
    if from_ptr && to_ptr {
        return String::from_str(expr);
    }
    // Step 1: widen/sign-extend `expr` into `u64` bits (sign-extended if `from_ty` is signed!)
    let mut wide = String::with_capacity(expr.len() + 48usize);
    if from_ptr {
        wide.push_str("((u64)(tl_usize)(");
        wide.push_str(expr);
        wide.push_str("))");
    } else if tys.is_signed(from_ty) {
        wide.push_str("((u64)(i64)(");
        wide.push_str(expr);
        wide.push_str("))");
    } else {
        wide.push_str("((u64)(");
        wide.push_str(expr);
        wide.push_str("))");
    }
    // Step 2: convert `wide` (`u64`) into `to_ty` with zero UB / implementation-defined signed cast
    let mut out = String::with_capacity(wide.len() + 32usize);
    match tys.get(to_ty) {
        MonoTy::Bool => {
            out.push_str("(u8)((");
            out.push_str(wide.as_str());
            out.push_str(") != 0UL ? 1u : 0u)");
        }
        MonoTy::U8 => {
            out.push_str("(u8)(");
            out.push_str(wide.as_str());
            out.push_str(")");
        }
        MonoTy::U16 => {
            out.push_str("(u16)(");
            out.push_str(wide.as_str());
            out.push_str(")");
        }
        MonoTy::U32 | MonoTy::Char => {
            out.push_str("(u32)(");
            out.push_str(wide.as_str());
            out.push_str(")");
        }
        MonoTy::U64 | MonoTy::Usize => {
            out.push_str(wide.as_str());
        }
        MonoTy::I8 => {
            out.push_str("tl_u8_to_i8((u8)(");
            out.push_str(wide.as_str());
            out.push_str("))");
        }
        MonoTy::I16 => {
            out.push_str("tl_u16_to_i16((u16)(");
            out.push_str(wide.as_str());
            out.push_str("))");
        }
        MonoTy::I32 => {
            out.push_str("tl_u32_to_i32((u32)(");
            out.push_str(wide.as_str());
            out.push_str("))");
        }
        MonoTy::I64 | MonoTy::Isize => {
            out.push_str("tl_u64_to_i64(");
            out.push_str(wide.as_str());
            out.push_str(")");
        }
        MonoTy::Ref(_) | MonoTy::MutRef(_) | MonoTy::Ptr(_) | MonoTy::MutPtr(_) => {
            out.push_str("(u8 *)(tl_usize)(");
            out.push_str(wide.as_str());
            out.push_str(")");
        }
        _ => {
            out.push_str(wide.as_str());
        }
    }
    out
}

/// Width in bits of an integer-like scalar (`bool` and `char` count as unsigned).
fn c_int_bits(tys: &MonoTyArena, ty_id: u32) -> u32 {
    match tys.get(ty_id) {
        MonoTy::Bool => 1u32,
        MonoTy::U8 | MonoTy::I8 => 8u32,
        MonoTy::U16 | MonoTy::I16 => 16u32,
        MonoTy::U32 | MonoTy::I32 | MonoTy::Char => 32u32,
        _ => 64u32,
    }
}

/// The C condition under which `T::narrow(p0)` stops, empty when every source value fits.
fn c_narrow_fails(tys: &MonoTyArena, from_ty: u32, to_ty: u32) -> String with Alloc {
    let from_signed = tys.is_signed(from_ty);
    let to_signed = tys.is_signed(to_ty);
    // Magnitude bits on each side.
    let from_bits = c_int_bits(tys, from_ty) - if from_signed { 1u32 } else { 0u32 };
    let to_bits = c_int_bits(tys, to_ty) - if to_signed { 1u32 } else { 0u32 };
    let mut cond = String::new();
    if from_signed && !to_signed {
        cond.push_str("p0<0");
    }
    if from_bits > to_bits {
        if !cond.is_empty() { cond.push_str("||"); }
        let max: u64 = (1u64 << to_bits) - 1u64;
        if from_signed && to_signed {
            cond.push_str("(i64)p0<-");
            mono_push_u64_dec(&mut cond, max);
            cond.push_str("L-1L||(i64)p0>");
            mono_push_u64_dec(&mut cond, max);
            cond.push_str("L");
        } else {
            cond.push_str("(u64)p0>");
            mono_push_u64_dec(&mut cond, max);
            cond.push_str("UL");
        }
    }
    cond
}

/// Emits a strict UB-free C99 scalar binary expression. Operators stop where the Core0 checked
/// ops do (overflow, a zero divisor, `MIN / -1`, a shift by the width or more); `wraps` selects
/// the `wrapping_*` forms, of which only a zero divisor stops.
fn c_scalar_binop_expr(
    tys: &MonoTyArena,
    ty_id: u32,
    op: BinOp,
    wraps: bool,
    lhs: &str,
    rhs: &str,
) -> String with Alloc {
    let mut out = String::with_capacity(lhs.len() + rhs.len() + 48usize);
    match op {
        BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
            let op_s: &str = match op {
                BinOp::Eq => " == ",
                BinOp::Ne => " != ",
                BinOp::Lt => " < ",
                BinOp::Le => " <= ",
                BinOp::Gt => " > ",
                BinOp::Ge => " >= ",
                _ => " == ",
            };
            if tys.is_ref_or_ptr(ty_id) {
                out.push_str("(u8)(((tl_usize)(");
                out.push_str(lhs);
                out.push_str("))");
                out.push_str(op_s);
                out.push_str("((tl_usize)(");
                out.push_str(rhs);
                out.push_str(")) ? 1u : 0u)");
            } else {
                out.push_str("(u8)((");
                out.push_str(lhs);
                out.push_str(")");
                out.push_str(op_s);
                out.push_str("(");
                out.push_str(rhs);
                out.push_str(") ? 1u : 0u)");
            }
            return out;
        }
        _ => {}
    }

    let suf = c_scalar_helper_suf(tys, ty_id);
    let helper_prefix: &str = match op {
        BinOp::Add => if wraps { "tl_wadd_" } else { "tl_add_" },
        BinOp::Sub => if wraps { "tl_wsub_" } else { "tl_sub_" },
        BinOp::Mul => if wraps { "tl_wmul_" } else { "tl_mul_" },
        BinOp::Div => if wraps && tys.is_signed(ty_id) { "tl_wdiv_" } else { "tl_div_" },
        BinOp::Rem => if wraps && tys.is_signed(ty_id) { "tl_wrem_" } else { "tl_rem_" },
        BinOp::BitAnd => "tl_and_",
        BinOp::BitOr => "tl_or_",
        BinOp::BitXor => "tl_xor_",
        BinOp::Shl => if wraps { "tl_wshl_" } else { "tl_shl_" },
        BinOp::Shr => if wraps { "tl_wshr_" } else { "tl_shr_" },
        _ => "tl_add_",
    };
    out.push_str(helper_prefix);
    out.push_str(suf);
    out.push('(');
    out.push_str(lhs);
    out.push_str(", ");
    match op {
        BinOp::Shl | BinOp::Shr => {
            out.push_str("(u64)(");
            out.push_str(rhs);
            out.push(')');
        }
        _ => out.push_str(rhs),
    }
    out.push(')');
    out
}

/// Formats a strict ISO C99 function header (without trailing `;` or `{`) into `out`.
fn emit_c_fn_header(
    out: &mut String,
    prog: &MonoProgram,
    tys: &mut MonoTyArena,
    is_static: bool,
    sym_name: &str,
    param_tys: &[u32],
    ret_ty: u32,
) with Alloc + div {
    if is_static {
        out.push_str("static ");
    }
    let rk = c_ty_kind(prog, tys, ret_ty);
    if rk == CK_SCALAR {
        out.push_str(c_scalar_type_name(tys, ret_ty));
        out.push(' ');
    } else {
        out.push_str("void ");
    }
    out.push_str(sym_name);
    out.push('(');
    let mut n_emitted: usize = 0usize;
    if rk == CK_AGG {
        out.push_str("u8 *__ret");
        n_emitted += 1usize;
    }
    for i in 0usize..param_tys.len() {
        let pk = c_ty_kind(prog, tys, param_tys[i]);
        if pk == CK_ZST {
            continue;
        }
        if n_emitted > 0usize {
            out.push_str(", ");
        }
        if pk == CK_SCALAR {
            out.push_str(c_scalar_type_name(tys, param_tys[i]));
            out.push_str(" p");
        } else {
            out.push_str("const u8 *p");
        }
        mono_push_u64_dec(out, i as u64);
        n_emitted += 1usize;
    }
    if n_emitted == 0usize {
        out.push_str("void");
    }
    out.push(')');
}

/// Formats a strict ISO C99 function pointer type `(ret (*)(params))` for indirect closure calls.
fn emit_c_fn_ptr_type(
    out: &mut String,
    prog: &MonoProgram,
    tys: &mut MonoTyArena,
    param_tys: &[u32],
    ret_ty: u32,
) with Alloc + div {
    let rk = c_ty_kind(prog, tys, ret_ty);
    if rk == CK_SCALAR {
        out.push_str(c_scalar_type_name(tys, ret_ty));
    } else {
        out.push_str("void");
    }
    out.push_str(" (*)(");
    let mut n_emitted: usize = 0usize;
    if rk == CK_AGG {
        out.push_str("u8 *");
        n_emitted += 1usize;
    }
    for i in 0usize..param_tys.len() {
        let pk = c_ty_kind(prog, tys, param_tys[i]);
        if pk == CK_ZST {
            continue;
        }
        if n_emitted > 0usize {
            out.push_str(", ");
        }
        if pk == CK_SCALAR {
            out.push_str(c_scalar_type_name(tys, param_tys[i]));
        } else {
            out.push_str("const u8 *");
        }
        n_emitted += 1usize;
    }
    if n_emitted == 0usize {
        out.push_str("void");
    }
    out.push(')');
}

// ---- Module-Wide C99 Lowering State (`CModule`) -----------------------------------------------------

struct CRodataItem {
    pub sym: String,
    pub bytes: Vec<u8>,
}

impl Drop for CRodataItem {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let CRodataItem { sym, bytes } = self;
        let _ = (sym, bytes);
    }
}

struct CEmitFn {
    pub mod_path: String,
    pub sym: String,
    pub desc: String,
    pub is_static: bool,
    pub is_entry: bool,
    pub ret_is_scalar: bool,
    pub param_names: Vec<String>,
    pub sig_no_name: String,
    pub proto_no_static: String,
    pub body: String,
    pub icf_target: String,
}

impl Drop for CEmitFn {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let CEmitFn {
            mod_path,
            sym,
            desc,
            is_static: _,
            is_entry: _,
            ret_is_scalar: _,
            param_names,
            sig_no_name,
            proto_no_static,
            body,
            icf_target,
        } = self;
        let _ = (mod_path, sym, desc, param_names, sig_no_name, proto_no_static, body, icf_target);
    }
}

struct CModule {
    pub wl: MonoWorklist,
    pub rodata_items: Vec<CRodataItem>,
    pub rodata_key_to_sym: HashMap<String, String>,
    pub rodata_sym_to_idx: HashMap<String, usize>,
    pub rodata_total_bytes: usize,
    pub eff_tags: HashMap<String, u64>,
    pub inst_c_syms: Vec<String>,
    pub inst_descs: Vec<String>,
    pub used_sym_keys: HashMap<String, String>,
    pub fns: Vec<CEmitFn>,
    pub extra_externs: Vec<(String, String)>,
    pub extra_extern_map: HashMap<String, bool>,
    pub closure_ty: u32,
    pub env_ptr_ty: u32,
    pub entry_inst_idx: usize,
    pub entry_sym_name: String,
    pub first_err: String,
    /// Instances whose symbol emitted code uses, in first-use order: exactly these are lowered.
    /// Guessing a type also instantiates, often with unresolved generics, and calls nothing.
    pub used: Vec<usize>,
    pub is_used: Vec<bool>,
    /// Comparison helper symbol per `(type << 1) | is_order`.
    pub cmp_helpers: HashMap<u64, String>,
}

impl Drop for CModule {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let CModule {
            wl,
            rodata_items,
            rodata_key_to_sym,
            rodata_sym_to_idx,
            rodata_total_bytes: _,
            eff_tags,
            inst_c_syms,
            inst_descs,
            used_sym_keys,
            fns,
            extra_externs,
            extra_extern_map,
            closure_ty: _,
            env_ptr_ty: _,
            entry_inst_idx: _,
            entry_sym_name,
            first_err,
            cmp_helpers,
            used,
            is_used,
        } = self;
        let _ = (
            used,
            is_used,
            cmp_helpers,
            wl,
            rodata_items,
            rodata_key_to_sym,
            rodata_sym_to_idx,
            eff_tags,
            inst_c_syms,
            inst_descs,
            used_sym_keys,
            fns,
            extra_externs,
            extra_extern_map,
            entry_sym_name,
            first_err,
        );
    }
}

fn build_sorted_subst_desc(
    tys: &MonoTyArena,
    ty_subst: &Vec<(String, u32)>,
    const_subst: &Vec<(String, u64)>,
    out: &mut String,
) with Alloc + div {
    let n_ty = ty_subst.len();
    let n_co = const_subst.len();
    if n_ty == 0usize && n_co == 0usize {
        return;
    }
    let mut keys: Vec<String> = Vec::with_capacity(n_ty + n_co);
    let mut order: Vec<usize> = Vec::with_capacity(n_ty + n_co);
    for i in 0usize..n_ty {
        keys.push(ty_subst[i].0.clone());
        order.push(i);
    }
    for i in 0usize..n_co {
        keys.push(const_subst[i].0.clone());
        order.push(n_ty + i);
    }
    heapsort_str_indices(&keys, &mut order);
    out.push('<');
    for i in 0usize..order.len() {
        if i > 0usize {
            out.push_str(", ");
        }
        let idx = order[i];
        if idx < n_ty {
            canonical_mono_ty_desc(tys, ty_subst[idx].1, out, 0u32);
        } else {
            mono_push_u64_dec(out, const_subst[idx - n_ty].1);
        }
    }
    out.push('>');
}

impl CModule {
    fn new(entry_sym_name: &str) -> CModule with Alloc {
        let mut wl = MonoWorklist::new();
        let mut cl_elems: Vec<u32> = Vec::with_capacity(2usize);
        cl_elems.push(TY_U64);
        cl_elems.push(TY_U64);
        let closure_ty = wl.tys.intern(MonoTy::Tuple(cl_elems));
        let env_ptr_ty = wl.tys.intern(MonoTy::MutPtr(TY_U8));

        CModule {
            wl,
            rodata_items: Vec::with_capacity(256usize),
            rodata_key_to_sym: HashMap::with_capacity(256usize),
            rodata_sym_to_idx: HashMap::with_capacity(256usize),
            rodata_total_bytes: 0usize,
            eff_tags: HashMap::with_capacity(32usize),
            inst_c_syms: Vec::with_capacity(512usize),
            inst_descs: Vec::with_capacity(512usize),
            used_sym_keys: HashMap::with_capacity(512usize),
            fns: Vec::with_capacity(512usize),
            extra_externs: Vec::new(),
            extra_extern_map: HashMap::new(),
            closure_ty,
            env_ptr_ty,
            entry_inst_idx: 0usize,
            entry_sym_name: String::from_str(entry_sym_name),
            first_err: String::new(),
            cmp_helpers: HashMap::new(),
            used: Vec::with_capacity(512usize),
            is_used: Vec::with_capacity(512usize),
        }
    }

    fn record_err(&mut self, msg: &str) with Alloc {
        if self.first_err.is_empty() {
            self.first_err = String::from_str(msg);
        }
    }

    fn ensure_inst_sym_and_desc(&mut self, prog: &MonoProgram, inst_idx: usize) with Alloc + div {
        while self.inst_c_syms.len() <= inst_idx
            decreases inst_idx + 1usize - self.inst_c_syms.len()
        {
            self.inst_c_syms.push(String::new());
            self.inst_descs.push(String::new());
        }
        if !self.inst_c_syms[inst_idx].is_empty() {
            return;
        }
        let fidx = self.wl.insts[inst_idx].file_idx;
        let iid = self.wl.insts[inst_idx].item_id;
        let imem = self.wl.insts[inst_idx].impl_member_idx;
        let self_ty = self.wl.insts[inst_idx].self_ty;
        let is_d_eq = self.wl.insts[inst_idx].is_derived_eq;
        let is_d_clone = self.wl.insts[inst_idx].is_derived_clone;
        let is_d_copy = self.wl.insts[inst_idx].is_derived_copy;
        let is_d_hash = self.wl.insts[inst_idx].is_derived_hash;
        let is_d_ord = self.wl.insts[inst_idx].is_derived_ord;
        let is_d_default = self.wl.insts[inst_idx].is_derived_default;
        let is_derived = is_d_eq || is_d_clone || is_d_copy || is_d_hash || is_d_ord || is_d_default;

        let mod_path = prog.file_mod_path(fidx);
        let src = prog.file_src(fidx);
        let arena = prog.file_arena(fidx);

        let mut fn_name = String::new();
        let mut trait_name = String::new();
        if is_derived {
            if is_d_eq { fn_name = String::from_str("eq"); }
            else if is_d_copy { fn_name = String::from_str("copy"); }
            else if is_d_clone { fn_name = String::from_str("clone"); }
            else if is_d_hash { fn_name = String::from_str("hash"); }
            else if is_d_ord { fn_name = String::from_str("cmp"); }
            else { fn_name = String::from_str("default"); }
            if is_d_eq { trait_name = String::from_str("Eq"); }
            else if is_d_copy { trait_name = String::from_str("Copy"); }
            else if is_d_clone { trait_name = String::from_str("Clone"); }
            else if is_d_hash { trait_name = String::from_str("Hash"); }
            else if is_d_ord { trait_name = String::from_str("Ord"); }
            else { trait_name = String::from_str("Default"); }
        } else if let Option::Some(it) = arena.items.get(iid) {
            match imem {
                Option::None => {
                    if let ItemKind::Fn(f) = &it.kind {
                        fn_name = mono_decl_ident(src, f.name);
                    } else if let ItemKind::AsmFn(af) = &it.kind {
                        fn_name = mono_decl_ident(src, af.name);
                    }
                }
                Option::Some(mi) => {
                    if let ItemKind::Impl(imp) = &it.kind {
                        if let Option::Some(ttid) = imp.trait_ty {
                            if let Option::Some(tt) = arena.types.get(ttid) {
                                if let compiler::front::parse::TypeKind::Path { path, .. } = &tt.kind {
                                    if path.segs.len() > 0usize {
                                        trait_name = mono_path_seg_str(src, path.segs[path.segs.len() - 1usize].kind);
                                    }
                                }
                            }
                        }
                        if mi < imp.members.len() {
                            if let ImplMemberKind::Fn(f) = &imp.members[mi].kind {
                                fn_name = mono_decl_ident(src, f.name);
                            }
                        }
                    }
                }
            }
        }
        if fn_name.is_empty() {
            fn_name = String::from_str("fn");
        }

        let mut desc = String::with_capacity(64usize);
        if is_derived {
            desc.push('<');
            if let Option::Some(st) = self_ty {
                canonical_mono_ty_desc(&self.wl.tys, st, &mut desc, 0u32);
            } else {
                desc.push_str("()");
            }
            desc.push_str(" as ");
            desc.push_str(trait_name.as_str());
            desc.push_str(">::");
            desc.push_str(fn_name.as_str());
        } else if imem.is_some() {
            if let Option::Some(st) = self_ty {
                desc.push('<');
                canonical_mono_ty_desc(&self.wl.tys, st, &mut desc, 0u32);
                if !trait_name.is_empty() {
                    desc.push_str(" as ");
                    desc.push_str(trait_name.as_str());
                }
                desc.push_str(">::");
            } else if !mod_path.is_empty() {
                desc.push_str(mod_path);
                desc.push_str("::");
            }
            desc.push_str(fn_name.as_str());
            build_sorted_subst_desc(
                &self.wl.tys,
                &self.wl.insts[inst_idx].ty_subst,
                &self.wl.insts[inst_idx].const_subst,
                &mut desc,
            );
        } else {
            if !mod_path.is_empty() {
                desc.push_str(mod_path);
                desc.push_str("::");
            }
            desc.push_str(fn_name.as_str());
            build_sorted_subst_desc(
                &self.wl.tys,
                &self.wl.insts[inst_idx].ty_subst,
                &self.wl.insts[inst_idx].const_subst,
                &mut desc,
            );
        }

        if inst_idx == self.entry_inst_idx {
            let esym = self.entry_sym_name.clone();
            let _ = self.used_sym_keys.insert(esym.clone(), desc.clone());
            self.inst_c_syms.update(inst_idx, |s| { *s = esym; });
            self.inst_descs.update(inst_idx, |d| { *d = desc; });
            return;
        }

        // Build full canonical hash key (includes module, desc, and full param/ret types)
        let mut canon_key = String::with_capacity(desc.len() + 64usize);
        if is_derived {
            canon_key.push_str("derive:");
        }
        canon_key.push_str(mod_path);
        canon_key.push('|');
        canon_key.push_str(desc.as_str());
        canon_key.push_str("|(");
        let n_p = self.wl.insts[inst_idx].param_tys.len();
        for pi in 0usize..n_p {
            if pi > 0usize {
                canon_key.push(',');
            }
            canonical_mono_ty_desc(&self.wl.tys, self.wl.insts[inst_idx].param_tys[pi], &mut canon_key, 0u32);
        }
        canon_key.push_str(")->");
        canonical_mono_ty_desc(&self.wl.tys, self.wl.insts[inst_idx].ret_ty, &mut canon_key, 0u32);

        let is_plain_nongeneric = !is_derived
            && imem.is_none()
            && self_ty.is_none()
            && self.wl.insts[inst_idx].ty_subst.len() == 0usize
            && self.wl.insts[inst_idx].const_subst.len() == 0usize;

        let mut base = String::with_capacity(mod_path.len() + fn_name.len() + 24usize);
        base.push_str("tl_");
        if !mod_path.is_empty() {
            push_sanitized_c_ident(&mut base, mod_path);
        } else {
            base.push_str("root");
        }
        base.push_str("__");
        if is_derived {
            base.push_str("derive_");
        }
        push_sanitized_c_ident(&mut base, fn_name.as_str());

        let h1 = fnv1a_64(canon_key.as_str());
        let h2 = fnv1a_64_salted(canon_key.as_str(), 0x9e37_79b9_7f4a_7c15u64);

        let mut cand = String::with_capacity(base.len() + 20usize);
        if is_plain_nongeneric {
            cand.push_str(base.as_str());
        } else {
            cand.push_str(base.as_str());
            cand.push_str("__");
            push_hex_u64_n(&mut cand, h1, 8usize);
        }

        let mut collides = false;
        if let Option::Some(prev_key) = self.used_sym_keys.get(&cand) {
            if prev_key.as_str() != canon_key.as_str() {
                collides = true;
            }
        }
        if collides {
            cand = String::with_capacity(base.len() + 20usize);
            cand.push_str(base.as_str());
            cand.push_str("__");
            push_hex_u64_n(&mut cand, h1, 8usize);
            if let Option::Some(prev_key) = self.used_sym_keys.get(&cand) {
                if prev_key.as_str() != canon_key.as_str() {
                    cand = String::with_capacity(base.len() + 24usize);
                    cand.push_str(base.as_str());
                    cand.push_str("__");
                    push_hex_u64_n(&mut cand, h1, 8usize);
                    push_hex_u64_n(&mut cand, h2, 8usize);
                }
            }
        }
        let _ = self.used_sym_keys.insert(cand.clone(), canon_key);
        self.inst_c_syms.update(inst_idx, |s| { *s = cand; });
        self.inst_descs.update(inst_idx, |d| { *d = desc; });
    }

    fn c_sym_for_inst(&mut self, prog: &MonoProgram, inst_idx: usize) -> String with Alloc + div {
        self.ensure_inst_sym_and_desc(prog, inst_idx);
        while self.is_used.len() <= inst_idx
            decreases inst_idx + 1usize - self.is_used.len()
        {
            self.is_used.push(false);
        }
        if !self.is_used[inst_idx] {
            self.is_used.update(inst_idx, |u| { *u = true; });
            self.used.push(inst_idx);
        }
        self.inst_c_syms[inst_idx].clone()
    }

    fn desc_for_inst(&mut self, prog: &MonoProgram, inst_idx: usize) -> String with Alloc + div {
        self.ensure_inst_sym_and_desc(prog, inst_idx);
        self.inst_descs[inst_idx].clone()
    }

    fn intern_rodata(&mut self, bytes: Vec<u8>) -> String with Alloc {
        let mut key = String::with_capacity(bytes.len() * 2usize);
        let hex = b"0123456789abcdef";
        for i in 0usize..bytes.len() {
            let b = bytes[i];
            key.push(hex[(b >> 4u32) as usize] as char);
            key.push(hex[(b & 0xfu8) as usize] as char);
        }
        if let Option::Some(sym) = self.rodata_key_to_sym.get(&key) {
            return sym.clone();
        }
        let h1 = fnv1a_64_bytes(bytes.as_slice()) ^ ((bytes.len() as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15u64));
        let mut sym = String::with_capacity(20usize);
        sym.push_str("tl_r_");
        push_hex_u64_n(&mut sym, h1, 12usize);
        if self.rodata_sym_to_idx.contains_key(&sym) {
            let h2 = fnv1a_64_salted(key.as_str(), 0x517c_c1b7_2722_0a95u64);
            push_hex_u64_n(&mut sym, h2, 4usize);
        }
        let idx = self.rodata_items.len();
        self.rodata_total_bytes += bytes.len() + 1usize;
        self.rodata_items.push(CRodataItem { sym: sym.clone(), bytes });
        let _ = self.rodata_key_to_sym.insert(key, sym.clone());
        let _ = self.rodata_sym_to_idx.insert(sym.clone(), idx);
        sym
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

    fn push_emit_fn(&mut self, f: CEmitFn) with Alloc {
        self.fns.push(f);
    }
}

/// Scans `src` for all C identifier tokens (`[A-Za-z_][A-Za-z0-9_]*`) and inserts them into `refs`.
fn scan_c_idents(src: &str, refs: &mut HashMap<String, bool>) with Alloc {
    let bs = src.as_bytes();
    let n = bs.len();
    let mut i: usize = 0usize;
    while i < n
        decreases n - i
    {
        let c = bs[i];
        let is_start = (c >= b'A' && c <= b'Z') || (c >= b'a' && c <= b'z') || c == b'_';
        if is_start {
            let s = i;
            i += 1usize;
            while i < n
                decreases n - i
            {
                let d = bs[i];
                let is_cont = (d >= b'A' && d <= b'Z')
                    || (d >= b'a' && d <= b'z')
                    || (d >= b'0' && d <= b'9')
                    || d == b'_';
                if is_cont {
                    i += 1usize;
                } else {
                    break;
                }
            }
            let len = i - s;
            if len >= 2usize {
                let mut tok = String::with_capacity(len);
                for k in s..i {
                    tok.push(bs[k] as char);
                }
                if !refs.contains_key(&tok) {
                    let _ = refs.insert(tok, true);
                }
            }
        } else {
            i += 1usize;
        }
    }
}

fn c_refs_has(refs: &HashMap<String, bool>, name: &str) -> bool with Alloc {
    refs.contains_key(&String::from_str(name))
}

fn c_refs_add(refs: &mut HashMap<String, bool>, name: &str) with Alloc {
    let k = String::from_str(name);
    if !refs.contains_key(&k) {
        let _ = refs.insert(k, true);
    }
}

/// Emits header-free LP64 fixed-width typedefs, `sizeof` assertions, and Tactile ABI structs (ZERO `#` lines).
fn emit_c99_base_typedefs(out: &mut String) with Alloc {
    out.push_str("typedef signed char i8;\n");
    out.push_str("typedef unsigned char u8;\n");
    out.push_str("typedef short i16;\n");
    out.push_str("typedef unsigned short u16;\n");
    out.push_str("typedef int i32;\n");
    out.push_str("typedef unsigned int u32;\n");
    out.push_str("typedef long i64;\n");
    out.push_str("typedef unsigned long u64;\n");
    out.push_str("typedef unsigned long tl_usize;\n");
    out.push_str("typedef long tl_isize;\n");
    out.push_str("typedef char tl_chk_u8[sizeof(u8)==1?1:-1];\n");
    out.push_str("typedef char tl_chk_u16[sizeof(u16)==2?1:-1];\n");
    out.push_str("typedef char tl_chk_u32[sizeof(u32)==4?1:-1];\n");
    out.push_str("typedef char tl_chk_u64[sizeof(u64)==8?1:-1];\n");
    out.push_str("typedef char tl_chk_ptr[sizeof(void *)==8?1:-1];\n");
    out.push_str("typedef struct { const u8 *ptr; tl_usize len; } tl_slice_u8;\n");
    out.push_str("typedef struct { const tl_slice_u8 *ptr; tl_usize len; } tl_slice_argv;\n");
    out.push_str("typedef struct { tl_slice_u8 key; tl_slice_u8 val; } tl_env_pair;\n");
    out.push_str("typedef struct { const tl_env_pair *ptr; tl_usize len; } tl_slice_envp;\n");
    out.push_str("typedef void (*tl_eff_fn)(void *ctx, const void *arg, void *ret);\n");
    out.push_str("typedef struct tl_eff_frame { struct tl_eff_frame *prev; u64 op_tag; tl_eff_fn fn; void *ctx; } tl_eff_frame;\n");
    out.push_str("typedef struct tl_fail_frame { struct tl_fail_frame *prev; tl_eff_frame *saved_eff_top; void *payload_dst; tl_usize payload_size; u64 type_tag; u32 caught; u32 _pad; } tl_fail_frame;\n");
    out.push_str("typedef void (*tl_fn_ptr)(void);\n");
}

/// Computes transitive helper/extern closure over `refs` and emits ONLY referenced libc externs,
/// `tl_a64_*` runtime externs, and `static` helper functions (ZERO unused-function warnings!).
fn emit_c99_used_externs_and_helpers(out: &mut String, refs: &mut HashMap<String, bool>) with Alloc {
    // 1. Transitive closure of static helper dependencies
    if c_refs_has(refs, "tl_str_eq") || c_refs_has(refs, "tl_str_cmp") {
        c_refs_add(refs, "tl_ld_u64");
        c_refs_add(refs, "tl_ld_ptr");
        c_refs_add(refs, "tl_memcmp");
    }
    // A signed helper that reinterprets unsigned bits needs the matching converter.
    let bit_ops: [&str; 12] = [
        "tl_and_", "tl_or_", "tl_xor_", "tl_shl_", "tl_shr_", "tl_bnot_",
        "tl_wadd_", "tl_wsub_", "tl_wmul_", "tl_wshl_", "tl_wshr_", "tl_wneg_",
    ];
    let signed_tys: [&str; 4] = ["i8", "i16", "i32", "i64"];
    let signed_convs: [&str; 4] = ["tl_u8_to_i8", "tl_u16_to_i16", "tl_u32_to_i32", "tl_u64_to_i64"];
    for t in 0usize..signed_tys.len() {
        for i in 0usize..bit_ops.len() {
            let mut name = String::from_str(bit_ops[i]);
            name.push_str(signed_tys[t]);
            if c_refs_has(refs, name.as_str()) { c_refs_add(refs, signed_convs[t]); break; }
        }
    }
    // Every checked helper, and every division, stops through `tl_a64_trap`.
    let checked_ops: [&str; 10] = [
        "tl_add_", "tl_sub_", "tl_mul_", "tl_div_", "tl_rem_", "tl_shl_", "tl_shr_", "tl_neg_",
        "tl_wdiv_", "tl_wrem_",
    ];
    let int_tys: [&str; 8] = ["u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64"];
    for t in 0usize..int_tys.len() {
        for i in 0usize..checked_ops.len() {
            let mut name = String::from_str(checked_ops[i]);
            name.push_str(int_tys[t]);
            if c_refs_has(refs, name.as_str()) { c_refs_add(refs, "tl_a64_trap"); }
        }
    }
    if c_refs_has(refs, "tl_bounds") || c_refs_has(refs, "tl_bounds_range") { c_refs_add(refs, "tl_a64_trap"); }
    let memcpy_users: [&str; 25] = [
        "tl_memcpy",
        "tl_ld_u8", "tl_ld_i8", "tl_ld_u16", "tl_ld_i16", "tl_ld_u32", "tl_ld_i32",
        "tl_ld_u64", "tl_ld_i64", "tl_ld_ptr", "tl_ld_fn",
        "tl_st_u8", "tl_st_i8", "tl_st_u16", "tl_st_i16", "tl_st_u32", "tl_st_i32",
        "tl_st_u64", "tl_st_i64", "tl_st_ptr", "tl_st_fn",
        "tl_u8_to_i8", "tl_u16_to_i16", "tl_u32_to_i32", "tl_u64_to_i64",
    ];
    for i in 0usize..memcpy_users.len() {
        if c_refs_has(refs, memcpy_users[i]) { c_refs_add(refs, "memcpy"); break; }
    }
    if c_refs_has(refs, "tl_memmove") { c_refs_add(refs, "memmove"); }
    if c_refs_has(refs, "tl_memcmp") { c_refs_add(refs, "memcmp"); }

    // 2. Flat libc extern prototypes (sorted alphabetically)
    if c_refs_has(refs, "memcmp") { out.push_str("extern int memcmp(const void *, const void *, tl_usize);\n"); }
    if c_refs_has(refs, "memcpy") { out.push_str("extern void *memcpy(void *, const void *, tl_usize);\n"); }
    if c_refs_has(refs, "memmove") { out.push_str("extern void *memmove(void *, const void *, tl_usize);\n"); }
    if c_refs_has(refs, "memset") { out.push_str("extern void *memset(void *, int, tl_usize);\n"); }

    // 3. Runtime `tl_a64_*` extern prototypes (sorted alphabetically)
    if c_refs_has(refs, "tl_a64_alloc_bytes") { out.push_str("extern u8 *tl_a64_alloc_bytes(tl_usize, tl_usize);\n"); }
    if c_refs_has(refs, "tl_a64_dealloc_bytes") { out.push_str("extern void tl_a64_dealloc_bytes(u8 *, tl_usize, tl_usize);\n"); }
    if c_refs_has(refs, "tl_a64_eff_dispatch") { out.push_str("extern u64 tl_a64_eff_dispatch(u64, const void *, void *);\n"); }
    if c_refs_has(refs, "tl_a64_eff_pop") { out.push_str("extern void tl_a64_eff_pop(tl_eff_frame *);\n"); }
    if c_refs_has(refs, "tl_a64_eff_push") { out.push_str("extern void tl_a64_eff_push(tl_eff_frame *, u64, tl_eff_fn, void *);\n"); }
    if c_refs_has(refs, "tl_a64_fail_is_active") { out.push_str("extern u32 tl_a64_fail_is_active(void);\n"); }
    if c_refs_has(refs, "tl_a64_fail_pop") { out.push_str("extern void tl_a64_fail_pop(tl_fail_frame *);\n"); }
    if c_refs_has(refs, "tl_a64_fail_push") { out.push_str("extern void tl_a64_fail_push(tl_fail_frame *, u64, void *, tl_usize);\n"); }
    if c_refs_has(refs, "tl_a64_fail_take_caught") { out.push_str("extern u32 tl_a64_fail_take_caught(tl_fail_frame *);\n"); }
    if c_refs_has(refs, "tl_a64_fail_throw") { out.push_str("extern void tl_a64_fail_throw(u64, const void *, tl_usize);\n"); }
    if c_refs_has(refs, "tl_a64_realloc_bytes") { out.push_str("extern u8 *tl_a64_realloc_bytes(u8 *, tl_usize, tl_usize, tl_usize);\n"); }
    if c_refs_has(refs, "tl_a64_rt_argv") { out.push_str("extern tl_slice_argv tl_a64_rt_argv(void);\n"); }
    if c_refs_has(refs, "tl_a64_rt_current_exe") { out.push_str("extern tl_isize tl_a64_rt_current_exe(u8 *, tl_usize);\n"); }
    if c_refs_has(refs, "tl_a64_rt_envp") { out.push_str("extern tl_slice_envp tl_a64_rt_envp(void);\n"); }
    if c_refs_has(refs, "tl_a64_rt_exec") { out.push_str("extern i32 tl_a64_rt_exec(const u8 *, tl_usize);\n"); }
    if c_refs_has(refs, "tl_a64_rt_getcwd") { out.push_str("extern tl_isize tl_a64_rt_getcwd(u8 *, tl_usize);\n"); }
    if c_refs_has(refs, "tl_a64_rt_mkdirat") { out.push_str("extern i32 tl_a64_rt_mkdirat(i32, const u8 *, u32);\n"); }
    if c_refs_has(refs, "tl_a64_rt_readdir") { out.push_str("extern tl_isize tl_a64_rt_readdir(const u8 *, u8 *, tl_usize);\n"); }
    if c_refs_has(refs, "tl_a64_rt_renameat") { out.push_str("extern i32 tl_a64_rt_renameat(i32, const u8 *, i32, const u8 *);\n"); }
    if c_refs_has(refs, "tl_a64_rt_unlinkat") { out.push_str("extern i32 tl_a64_rt_unlinkat(i32, const u8 *, u32);\n"); }
    if c_refs_has(refs, "tl_a64_sys_clock_gettime") { out.push_str("extern i32 tl_a64_sys_clock_gettime(i32, void *);\n"); }
    if c_refs_has(refs, "tl_a64_sys_close") { out.push_str("extern i32 tl_a64_sys_close(i32);\n"); }
    if c_refs_has(refs, "tl_a64_sys_exit") { out.push_str("extern void tl_a64_sys_exit(i32);\n"); }
    if c_refs_has(refs, "tl_a64_sys_fstat") { out.push_str("extern i32 tl_a64_sys_fstat(i32, u8 *);\n"); }
    if c_refs_has(refs, "tl_a64_sys_getrandom") { out.push_str("extern tl_isize tl_a64_sys_getrandom(u8 *, tl_usize, u32);\n"); }
    if c_refs_has(refs, "tl_a64_sys_getrlimit") { out.push_str("extern i32 tl_a64_sys_getrlimit(u32, void *);\n"); }
    if c_refs_has(refs, "tl_a64_sys_mmap") { out.push_str("extern void *tl_a64_sys_mmap(void *, tl_usize, u32, u32, i32, i64);\n"); }
    if c_refs_has(refs, "tl_a64_sys_munmap") { out.push_str("extern i32 tl_a64_sys_munmap(void *, tl_usize);\n"); }
    if c_refs_has(refs, "tl_a64_sys_open") { out.push_str("extern i32 tl_a64_sys_open(const u8 *, u32, u32);\n"); }
    if c_refs_has(refs, "tl_a64_sys_openat") { out.push_str("extern i32 tl_a64_sys_openat(i32, const u8 *, u32, u32);\n"); }
    if c_refs_has(refs, "tl_a64_sys_read") { out.push_str("extern tl_isize tl_a64_sys_read(i32, u8 *, tl_usize);\n"); }
    if c_refs_has(refs, "tl_a64_sys_write") { out.push_str("extern tl_isize tl_a64_sys_write(i32, const u8 *, tl_usize);\n"); }
    if c_refs_has(refs, "tl_a64_trap") { out.push_str("extern void tl_a64_trap(u64);\n"); }
    if c_refs_has(refs, "tl_a64_try_alloc_bytes") { out.push_str("extern u8 *tl_a64_try_alloc_bytes(tl_usize, tl_usize);\n"); }

    // 4. Only referenced `static` memory/cast/arithmetic/string helpers (dependency order)
    if c_refs_has(refs, "tl_memcpy") { out.push_str("static void tl_memcpy(void *d, const void *s, tl_usize n){if(n>0UL)memcpy(d,s,n);}\n"); }
    if c_refs_has(refs, "tl_memmove") { out.push_str("static void tl_memmove(void *d, const void *s, tl_usize n){if(n>0UL)memmove(d,s,n);}\n"); }
    if c_refs_has(refs, "tl_memcmp") { out.push_str("static int tl_memcmp(const void *a, const void *b, tl_usize n){return n>0UL?memcmp(a,b,n):0;}\n"); }
    if c_refs_has(refs, "tl_ptr_add") { out.push_str("static u8 *tl_ptr_add(u8 *p, u64 b){return (u8 *)((tl_usize)p+(tl_usize)b);}\n"); }
    if c_refs_has(refs, "tl_ptr_sub") { out.push_str("static u8 *tl_ptr_sub(u8 *p, u64 b){return (u8 *)((tl_usize)p-(tl_usize)b);}\n"); }
    if c_refs_has(refs, "tl_ld_u8") { out.push_str("static u8 tl_ld_u8(const u8 *p){u8 v;memcpy(&v,p,1);return v;}\n"); }
    if c_refs_has(refs, "tl_ld_i8") { out.push_str("static i8 tl_ld_i8(const u8 *p){i8 v;memcpy(&v,p,1);return v;}\n"); }
    if c_refs_has(refs, "tl_ld_u16") { out.push_str("static u16 tl_ld_u16(const u8 *p){u16 v;memcpy(&v,p,2);return v;}\n"); }
    if c_refs_has(refs, "tl_ld_i16") { out.push_str("static i16 tl_ld_i16(const u8 *p){i16 v;memcpy(&v,p,2);return v;}\n"); }
    if c_refs_has(refs, "tl_ld_u32") { out.push_str("static u32 tl_ld_u32(const u8 *p){u32 v;memcpy(&v,p,4);return v;}\n"); }
    if c_refs_has(refs, "tl_ld_i32") { out.push_str("static i32 tl_ld_i32(const u8 *p){i32 v;memcpy(&v,p,4);return v;}\n"); }
    if c_refs_has(refs, "tl_ld_u64") { out.push_str("static u64 tl_ld_u64(const u8 *p){u64 v;memcpy(&v,p,8);return v;}\n"); }
    if c_refs_has(refs, "tl_ld_i64") { out.push_str("static i64 tl_ld_i64(const u8 *p){i64 v;memcpy(&v,p,8);return v;}\n"); }
    if c_refs_has(refs, "tl_ld_ptr") { out.push_str("static u8 *tl_ld_ptr(const u8 *p){u8 *v;memcpy(&v,p,sizeof(u8 *));return v;}\n"); }
    if c_refs_has(refs, "tl_ld_fn") { out.push_str("static tl_fn_ptr tl_ld_fn(const u8 *p){tl_fn_ptr v;memcpy(&v,p,sizeof(tl_fn_ptr));return v;}\n"); }
    if c_refs_has(refs, "tl_st_u8") { out.push_str("static void tl_st_u8(u8 *p, u8 v){memcpy(p,&v,1);}\n"); }
    if c_refs_has(refs, "tl_st_i8") { out.push_str("static void tl_st_i8(u8 *p, i8 v){memcpy(p,&v,1);}\n"); }
    if c_refs_has(refs, "tl_st_u16") { out.push_str("static void tl_st_u16(u8 *p, u16 v){memcpy(p,&v,2);}\n"); }
    if c_refs_has(refs, "tl_st_i16") { out.push_str("static void tl_st_i16(u8 *p, i16 v){memcpy(p,&v,2);}\n"); }
    if c_refs_has(refs, "tl_st_u32") { out.push_str("static void tl_st_u32(u8 *p, u32 v){memcpy(p,&v,4);}\n"); }
    if c_refs_has(refs, "tl_st_i32") { out.push_str("static void tl_st_i32(u8 *p, i32 v){memcpy(p,&v,4);}\n"); }
    if c_refs_has(refs, "tl_st_u64") { out.push_str("static void tl_st_u64(u8 *p, u64 v){memcpy(p,&v,8);}\n"); }
    if c_refs_has(refs, "tl_st_i64") { out.push_str("static void tl_st_i64(u8 *p, i64 v){memcpy(p,&v,8);}\n"); }
    if c_refs_has(refs, "tl_st_ptr") { out.push_str("static void tl_st_ptr(u8 *p, u8 *v){memcpy(p,&v,sizeof(u8 *));}\n"); }
    if c_refs_has(refs, "tl_st_fn") { out.push_str("static void tl_st_fn(u8 *p, tl_fn_ptr v){memcpy(p,&v,sizeof(tl_fn_ptr));}\n"); }

    if c_refs_has(refs, "tl_u8_to_i8") { out.push_str("static i8 tl_u8_to_i8(u8 u){i8 r;memcpy(&r,&u,1);return r;}\n"); }
    if c_refs_has(refs, "tl_u16_to_i16") { out.push_str("static i16 tl_u16_to_i16(u16 u){i16 r;memcpy(&r,&u,2);return r;}\n"); }
    if c_refs_has(refs, "tl_u32_to_i32") { out.push_str("static i32 tl_u32_to_i32(u32 u){i32 r;memcpy(&r,&u,4);return r;}\n"); }
    if c_refs_has(refs, "tl_u64_to_i64") { out.push_str("static i64 tl_u64_to_i64(u64 u){i64 r;memcpy(&r,&u,8);return r;}\n"); }

    if c_refs_has(refs, "tl_add_u8") { out.push_str("static u8 tl_add_u8(u8 a,u8 b){u32 r=(u32)a+(u32)b;if(r>255u){tl_a64_trap(5UL);}return (u8)r;}\n"); }
    if c_refs_has(refs, "tl_sub_u8") { out.push_str("static u8 tl_sub_u8(u8 a,u8 b){if(a<b){tl_a64_trap(5UL);}return (u8)((u32)a-(u32)b);}\n"); }
    if c_refs_has(refs, "tl_mul_u8") { out.push_str("static u8 tl_mul_u8(u8 a,u8 b){u32 r=(u32)a*(u32)b;if(r>255u){tl_a64_trap(5UL);}return (u8)r;}\n"); }
    if c_refs_has(refs, "tl_div_u8") { out.push_str("static u8 tl_div_u8(u8 a,u8 b){if(b==0u){tl_a64_trap(4UL);return 0u;}return (u8)(a/b);}\n"); }
    if c_refs_has(refs, "tl_rem_u8") { out.push_str("static u8 tl_rem_u8(u8 a,u8 b){if(b==0u){tl_a64_trap(4UL);return 0u;}return (u8)(a%b);}\n"); }
    if c_refs_has(refs, "tl_and_u8") { out.push_str("static u8 tl_and_u8(u8 a,u8 b){return (u8)(a&b);}\n"); }
    if c_refs_has(refs, "tl_or_u8") { out.push_str("static u8 tl_or_u8(u8 a,u8 b){return (u8)(a|b);}\n"); }
    if c_refs_has(refs, "tl_xor_u8") { out.push_str("static u8 tl_xor_u8(u8 a,u8 b){return (u8)(a^b);}\n"); }
    if c_refs_has(refs, "tl_shl_u8") { out.push_str("static u8 tl_shl_u8(u8 a,u64 s){if(s>=8UL){tl_a64_trap(5UL);}return (u8)((u32)a<<(s&7UL));}\n"); }
    if c_refs_has(refs, "tl_wshl_u8") { out.push_str("static u8 tl_wshl_u8(u8 a,u64 s){return (u8)((u32)a<<(s&7UL));}\n"); }
    if c_refs_has(refs, "tl_shr_u8") { out.push_str("static u8 tl_shr_u8(u8 a,u64 s){if(s>=8UL){tl_a64_trap(5UL);}return (u8)((u32)a>>(s&7UL));}\n"); }
    if c_refs_has(refs, "tl_wshr_u8") { out.push_str("static u8 tl_wshr_u8(u8 a,u64 s){return (u8)((u32)a>>(s&7UL));}\n"); }
    if c_refs_has(refs, "tl_neg_u8") { out.push_str("static u8 tl_neg_u8(u8 a){if(a!=0u){tl_a64_trap(5UL);}return 0u;}\n"); }
    if c_refs_has(refs, "tl_wneg_u8") { out.push_str("static u8 tl_wneg_u8(u8 a){return (u8)(0u-(u32)a);}\n"); }
    if c_refs_has(refs, "tl_bnot_u8") { out.push_str("static u8 tl_bnot_u8(u8 a){return (u8)(~(u32)a);}\n"); }
    if c_refs_has(refs, "tl_wadd_u8") { out.push_str("static u8 tl_wadd_u8(u8 a,u8 b){return (u8)((u32)a+(u32)b);}\n"); }
    if c_refs_has(refs, "tl_wsub_u8") { out.push_str("static u8 tl_wsub_u8(u8 a,u8 b){return (u8)((u32)a-(u32)b);}\n"); }
    if c_refs_has(refs, "tl_wmul_u8") { out.push_str("static u8 tl_wmul_u8(u8 a,u8 b){return (u8)((u32)a*(u32)b);}\n"); }
    if c_refs_has(refs, "tl_add_i8") { out.push_str("static i8 tl_add_i8(i8 a,i8 b){i32 r=(i32)a+(i32)b;if(r<-128||r>127){tl_a64_trap(5UL);return 0;}return (i8)r;}\n"); }
    if c_refs_has(refs, "tl_sub_i8") { out.push_str("static i8 tl_sub_i8(i8 a,i8 b){i32 r=(i32)a-(i32)b;if(r<-128||r>127){tl_a64_trap(5UL);return 0;}return (i8)r;}\n"); }
    if c_refs_has(refs, "tl_mul_i8") { out.push_str("static i8 tl_mul_i8(i8 a,i8 b){i32 r=(i32)a*(i32)b;if(r<-128||r>127){tl_a64_trap(5UL);return 0;}return (i8)r;}\n"); }
    if c_refs_has(refs, "tl_div_i8") { out.push_str("static i8 tl_div_i8(i8 a,i8 b){if(b==0){tl_a64_trap(4UL);return 0;}if(a==-128&&b==-1){tl_a64_trap(5UL);return 0;}return (i8)((i32)a/(i32)b);}\n"); }
    if c_refs_has(refs, "tl_rem_i8") { out.push_str("static i8 tl_rem_i8(i8 a,i8 b){if(b==0){tl_a64_trap(4UL);return 0;}if(a==-128&&b==-1){tl_a64_trap(5UL);return 0;}return (i8)((i32)a%(i32)b);}\n"); }
    if c_refs_has(refs, "tl_wdiv_i8") { out.push_str("static i8 tl_wdiv_i8(i8 a,i8 b){if(b==0){tl_a64_trap(4UL);return 0;}if(a==-128&&b==-1)return a;return (i8)((i32)a/(i32)b);}\n"); }
    if c_refs_has(refs, "tl_wrem_i8") { out.push_str("static i8 tl_wrem_i8(i8 a,i8 b){if(b==0){tl_a64_trap(4UL);return 0;}if(a==-128&&b==-1)return 0;return (i8)((i32)a%(i32)b);}\n"); }
    if c_refs_has(refs, "tl_and_i8") { out.push_str("static i8 tl_and_i8(i8 a,i8 b){return tl_u8_to_i8((u8)((u8)a&(u8)b));}\n"); }
    if c_refs_has(refs, "tl_or_i8") { out.push_str("static i8 tl_or_i8(i8 a,i8 b){return tl_u8_to_i8((u8)((u8)a|(u8)b));}\n"); }
    if c_refs_has(refs, "tl_xor_i8") { out.push_str("static i8 tl_xor_i8(i8 a,i8 b){return tl_u8_to_i8((u8)((u8)a^(u8)b));}\n"); }
    if c_refs_has(refs, "tl_shl_i8") { out.push_str("static i8 tl_shl_i8(i8 a,u64 s){if(s>=8UL){tl_a64_trap(5UL);}return tl_u8_to_i8((u8)((u32)(u8)a<<(s&7UL)));}\n"); }
    if c_refs_has(refs, "tl_wshl_i8") { out.push_str("static i8 tl_wshl_i8(i8 a,u64 s){return tl_u8_to_i8((u8)((u32)(u8)a<<(s&7UL)));}\n"); }
    if c_refs_has(refs, "tl_shr_i8") { out.push_str("static i8 tl_shr_i8(i8 a,u64 s){if(s>=8UL){tl_a64_trap(5UL);}{u32 sh=(u32)(s&7UL);if(sh==0u)return a;u8 r=(u8)((u8)a>>sh);if(a<0)r=(u8)(r|(u8)(~0u<<(8u-sh)));return tl_u8_to_i8(r);}}\n"); }
    if c_refs_has(refs, "tl_wshr_i8") { out.push_str("static i8 tl_wshr_i8(i8 a,u64 s){u32 sh=(u32)(s&7UL);if(sh==0u)return a;u8 r=(u8)((u8)a>>sh);if(a<0)r=(u8)(r|(u8)(~0u<<(8u-sh)));return tl_u8_to_i8(r);}\n"); }
    if c_refs_has(refs, "tl_neg_i8") { out.push_str("static i8 tl_neg_i8(i8 a){if(a==-128){tl_a64_trap(5UL);return 0;}return (i8)(-a);}\n"); }
    if c_refs_has(refs, "tl_wneg_i8") { out.push_str("static i8 tl_wneg_i8(i8 a){return tl_u8_to_i8((u8)(0u-(u32)(u8)a));}\n"); }
    if c_refs_has(refs, "tl_bnot_i8") { out.push_str("static i8 tl_bnot_i8(i8 a){return tl_u8_to_i8((u8)(~(u32)(u8)a));}\n"); }
    if c_refs_has(refs, "tl_wadd_i8") { out.push_str("static i8 tl_wadd_i8(i8 a,i8 b){return tl_u8_to_i8((u8)((u32)(u8)a+(u32)(u8)b));}\n"); }
    if c_refs_has(refs, "tl_wsub_i8") { out.push_str("static i8 tl_wsub_i8(i8 a,i8 b){return tl_u8_to_i8((u8)((u32)(u8)a-(u32)(u8)b));}\n"); }
    if c_refs_has(refs, "tl_wmul_i8") { out.push_str("static i8 tl_wmul_i8(i8 a,i8 b){return tl_u8_to_i8((u8)((u32)(u8)a*(u32)(u8)b));}\n"); }
    if c_refs_has(refs, "tl_add_u16") { out.push_str("static u16 tl_add_u16(u16 a,u16 b){u32 r=(u32)a+(u32)b;if(r>65535u){tl_a64_trap(5UL);}return (u16)r;}\n"); }
    if c_refs_has(refs, "tl_sub_u16") { out.push_str("static u16 tl_sub_u16(u16 a,u16 b){if(a<b){tl_a64_trap(5UL);}return (u16)((u32)a-(u32)b);}\n"); }
    if c_refs_has(refs, "tl_mul_u16") { out.push_str("static u16 tl_mul_u16(u16 a,u16 b){u32 r=(u32)a*(u32)b;if(r>65535u){tl_a64_trap(5UL);}return (u16)r;}\n"); }
    if c_refs_has(refs, "tl_div_u16") { out.push_str("static u16 tl_div_u16(u16 a,u16 b){if(b==0u){tl_a64_trap(4UL);return 0u;}return (u16)(a/b);}\n"); }
    if c_refs_has(refs, "tl_rem_u16") { out.push_str("static u16 tl_rem_u16(u16 a,u16 b){if(b==0u){tl_a64_trap(4UL);return 0u;}return (u16)(a%b);}\n"); }
    if c_refs_has(refs, "tl_and_u16") { out.push_str("static u16 tl_and_u16(u16 a,u16 b){return (u16)(a&b);}\n"); }
    if c_refs_has(refs, "tl_or_u16") { out.push_str("static u16 tl_or_u16(u16 a,u16 b){return (u16)(a|b);}\n"); }
    if c_refs_has(refs, "tl_xor_u16") { out.push_str("static u16 tl_xor_u16(u16 a,u16 b){return (u16)(a^b);}\n"); }
    if c_refs_has(refs, "tl_shl_u16") { out.push_str("static u16 tl_shl_u16(u16 a,u64 s){if(s>=16UL){tl_a64_trap(5UL);}return (u16)((u32)a<<(s&15UL));}\n"); }
    if c_refs_has(refs, "tl_wshl_u16") { out.push_str("static u16 tl_wshl_u16(u16 a,u64 s){return (u16)((u32)a<<(s&15UL));}\n"); }
    if c_refs_has(refs, "tl_shr_u16") { out.push_str("static u16 tl_shr_u16(u16 a,u64 s){if(s>=16UL){tl_a64_trap(5UL);}return (u16)((u32)a>>(s&15UL));}\n"); }
    if c_refs_has(refs, "tl_wshr_u16") { out.push_str("static u16 tl_wshr_u16(u16 a,u64 s){return (u16)((u32)a>>(s&15UL));}\n"); }
    if c_refs_has(refs, "tl_neg_u16") { out.push_str("static u16 tl_neg_u16(u16 a){if(a!=0u){tl_a64_trap(5UL);}return 0u;}\n"); }
    if c_refs_has(refs, "tl_wneg_u16") { out.push_str("static u16 tl_wneg_u16(u16 a){return (u16)(0u-(u32)a);}\n"); }
    if c_refs_has(refs, "tl_bnot_u16") { out.push_str("static u16 tl_bnot_u16(u16 a){return (u16)(~(u32)a);}\n"); }
    if c_refs_has(refs, "tl_wadd_u16") { out.push_str("static u16 tl_wadd_u16(u16 a,u16 b){return (u16)((u32)a+(u32)b);}\n"); }
    if c_refs_has(refs, "tl_wsub_u16") { out.push_str("static u16 tl_wsub_u16(u16 a,u16 b){return (u16)((u32)a-(u32)b);}\n"); }
    if c_refs_has(refs, "tl_wmul_u16") { out.push_str("static u16 tl_wmul_u16(u16 a,u16 b){return (u16)((u32)a*(u32)b);}\n"); }
    if c_refs_has(refs, "tl_add_i16") { out.push_str("static i16 tl_add_i16(i16 a,i16 b){i32 r=(i32)a+(i32)b;if(r<-32768||r>32767){tl_a64_trap(5UL);return 0;}return (i16)r;}\n"); }
    if c_refs_has(refs, "tl_sub_i16") { out.push_str("static i16 tl_sub_i16(i16 a,i16 b){i32 r=(i32)a-(i32)b;if(r<-32768||r>32767){tl_a64_trap(5UL);return 0;}return (i16)r;}\n"); }
    if c_refs_has(refs, "tl_mul_i16") { out.push_str("static i16 tl_mul_i16(i16 a,i16 b){i32 r=(i32)a*(i32)b;if(r<-32768||r>32767){tl_a64_trap(5UL);return 0;}return (i16)r;}\n"); }
    if c_refs_has(refs, "tl_div_i16") { out.push_str("static i16 tl_div_i16(i16 a,i16 b){if(b==0){tl_a64_trap(4UL);return 0;}if(a==-32768&&b==-1){tl_a64_trap(5UL);return 0;}return (i16)((i32)a/(i32)b);}\n"); }
    if c_refs_has(refs, "tl_rem_i16") { out.push_str("static i16 tl_rem_i16(i16 a,i16 b){if(b==0){tl_a64_trap(4UL);return 0;}if(a==-32768&&b==-1){tl_a64_trap(5UL);return 0;}return (i16)((i32)a%(i32)b);}\n"); }
    if c_refs_has(refs, "tl_wdiv_i16") { out.push_str("static i16 tl_wdiv_i16(i16 a,i16 b){if(b==0){tl_a64_trap(4UL);return 0;}if(a==-32768&&b==-1)return a;return (i16)((i32)a/(i32)b);}\n"); }
    if c_refs_has(refs, "tl_wrem_i16") { out.push_str("static i16 tl_wrem_i16(i16 a,i16 b){if(b==0){tl_a64_trap(4UL);return 0;}if(a==-32768&&b==-1)return 0;return (i16)((i32)a%(i32)b);}\n"); }
    if c_refs_has(refs, "tl_and_i16") { out.push_str("static i16 tl_and_i16(i16 a,i16 b){return tl_u16_to_i16((u16)((u16)a&(u16)b));}\n"); }
    if c_refs_has(refs, "tl_or_i16") { out.push_str("static i16 tl_or_i16(i16 a,i16 b){return tl_u16_to_i16((u16)((u16)a|(u16)b));}\n"); }
    if c_refs_has(refs, "tl_xor_i16") { out.push_str("static i16 tl_xor_i16(i16 a,i16 b){return tl_u16_to_i16((u16)((u16)a^(u16)b));}\n"); }
    if c_refs_has(refs, "tl_shl_i16") { out.push_str("static i16 tl_shl_i16(i16 a,u64 s){if(s>=16UL){tl_a64_trap(5UL);}return tl_u16_to_i16((u16)((u32)(u16)a<<(s&15UL)));}\n"); }
    if c_refs_has(refs, "tl_wshl_i16") { out.push_str("static i16 tl_wshl_i16(i16 a,u64 s){return tl_u16_to_i16((u16)((u32)(u16)a<<(s&15UL)));}\n"); }
    if c_refs_has(refs, "tl_shr_i16") { out.push_str("static i16 tl_shr_i16(i16 a,u64 s){if(s>=16UL){tl_a64_trap(5UL);}{u32 sh=(u32)(s&15UL);if(sh==0u)return a;u16 r=(u16)((u16)a>>sh);if(a<0)r=(u16)(r|(u16)(~0u<<(16u-sh)));return tl_u16_to_i16(r);}}\n"); }
    if c_refs_has(refs, "tl_wshr_i16") { out.push_str("static i16 tl_wshr_i16(i16 a,u64 s){u32 sh=(u32)(s&15UL);if(sh==0u)return a;u16 r=(u16)((u16)a>>sh);if(a<0)r=(u16)(r|(u16)(~0u<<(16u-sh)));return tl_u16_to_i16(r);}\n"); }
    if c_refs_has(refs, "tl_neg_i16") { out.push_str("static i16 tl_neg_i16(i16 a){if(a==-32768){tl_a64_trap(5UL);return 0;}return (i16)(-a);}\n"); }
    if c_refs_has(refs, "tl_wneg_i16") { out.push_str("static i16 tl_wneg_i16(i16 a){return tl_u16_to_i16((u16)(0u-(u32)(u16)a));}\n"); }
    if c_refs_has(refs, "tl_bnot_i16") { out.push_str("static i16 tl_bnot_i16(i16 a){return tl_u16_to_i16((u16)(~(u32)(u16)a));}\n"); }
    if c_refs_has(refs, "tl_wadd_i16") { out.push_str("static i16 tl_wadd_i16(i16 a,i16 b){return tl_u16_to_i16((u16)((u32)(u16)a+(u32)(u16)b));}\n"); }
    if c_refs_has(refs, "tl_wsub_i16") { out.push_str("static i16 tl_wsub_i16(i16 a,i16 b){return tl_u16_to_i16((u16)((u32)(u16)a-(u32)(u16)b));}\n"); }
    if c_refs_has(refs, "tl_wmul_i16") { out.push_str("static i16 tl_wmul_i16(i16 a,i16 b){return tl_u16_to_i16((u16)((u32)(u16)a*(u32)(u16)b));}\n"); }
    if c_refs_has(refs, "tl_add_u32") { out.push_str("static u32 tl_add_u32(u32 a,u32 b){u32 r=a+b;if(r<a){tl_a64_trap(5UL);}return r;}\n"); }
    if c_refs_has(refs, "tl_sub_u32") { out.push_str("static u32 tl_sub_u32(u32 a,u32 b){if(a<b){tl_a64_trap(5UL);}return a-b;}\n"); }
    if c_refs_has(refs, "tl_mul_u32") { out.push_str("static u32 tl_mul_u32(u32 a,u32 b){u64 r=(u64)a*(u64)b;if(r>4294967295UL){tl_a64_trap(5UL);}return (u32)r;}\n"); }
    if c_refs_has(refs, "tl_div_u32") { out.push_str("static u32 tl_div_u32(u32 a,u32 b){if(b==0u){tl_a64_trap(4UL);return 0u;}return a/b;}\n"); }
    if c_refs_has(refs, "tl_rem_u32") { out.push_str("static u32 tl_rem_u32(u32 a,u32 b){if(b==0u){tl_a64_trap(4UL);return 0u;}return a%b;}\n"); }
    if c_refs_has(refs, "tl_and_u32") { out.push_str("static u32 tl_and_u32(u32 a,u32 b){return a&b;}\n"); }
    if c_refs_has(refs, "tl_or_u32") { out.push_str("static u32 tl_or_u32(u32 a,u32 b){return a|b;}\n"); }
    if c_refs_has(refs, "tl_xor_u32") { out.push_str("static u32 tl_xor_u32(u32 a,u32 b){return a^b;}\n"); }
    if c_refs_has(refs, "tl_shl_u32") { out.push_str("static u32 tl_shl_u32(u32 a,u64 s){if(s>=32UL){tl_a64_trap(5UL);}return a<<(s&31UL);}\n"); }
    if c_refs_has(refs, "tl_wshl_u32") { out.push_str("static u32 tl_wshl_u32(u32 a,u64 s){return a<<(s&31UL);}\n"); }
    if c_refs_has(refs, "tl_shr_u32") { out.push_str("static u32 tl_shr_u32(u32 a,u64 s){if(s>=32UL){tl_a64_trap(5UL);}return a>>(s&31UL);}\n"); }
    if c_refs_has(refs, "tl_wshr_u32") { out.push_str("static u32 tl_wshr_u32(u32 a,u64 s){return a>>(s&31UL);}\n"); }
    if c_refs_has(refs, "tl_neg_u32") { out.push_str("static u32 tl_neg_u32(u32 a){if(a!=0u){tl_a64_trap(5UL);}return 0u;}\n"); }
    if c_refs_has(refs, "tl_wneg_u32") { out.push_str("static u32 tl_wneg_u32(u32 a){return 0u-a;}\n"); }
    if c_refs_has(refs, "tl_bnot_u32") { out.push_str("static u32 tl_bnot_u32(u32 a){return ~a;}\n"); }
    if c_refs_has(refs, "tl_wadd_u32") { out.push_str("static u32 tl_wadd_u32(u32 a,u32 b){return a+b;}\n"); }
    if c_refs_has(refs, "tl_wsub_u32") { out.push_str("static u32 tl_wsub_u32(u32 a,u32 b){return a-b;}\n"); }
    if c_refs_has(refs, "tl_wmul_u32") { out.push_str("static u32 tl_wmul_u32(u32 a,u32 b){return a*b;}\n"); }
    if c_refs_has(refs, "tl_add_i32") { out.push_str("static i32 tl_add_i32(i32 a,i32 b){i64 r=(i64)a+(i64)b;if(r<(-2147483647L-1L)||r>2147483647L){tl_a64_trap(5UL);return 0;}return (i32)r;}\n"); }
    if c_refs_has(refs, "tl_sub_i32") { out.push_str("static i32 tl_sub_i32(i32 a,i32 b){i64 r=(i64)a-(i64)b;if(r<(-2147483647L-1L)||r>2147483647L){tl_a64_trap(5UL);return 0;}return (i32)r;}\n"); }
    if c_refs_has(refs, "tl_mul_i32") { out.push_str("static i32 tl_mul_i32(i32 a,i32 b){i64 r=(i64)a*(i64)b;if(r<(-2147483647L-1L)||r>2147483647L){tl_a64_trap(5UL);return 0;}return (i32)r;}\n"); }
    if c_refs_has(refs, "tl_div_i32") { out.push_str("static i32 tl_div_i32(i32 a,i32 b){if(b==0){tl_a64_trap(4UL);return 0;}if(a==(-2147483647-1)&&b==-1){tl_a64_trap(5UL);return 0;}return a/b;}\n"); }
    if c_refs_has(refs, "tl_rem_i32") { out.push_str("static i32 tl_rem_i32(i32 a,i32 b){if(b==0){tl_a64_trap(4UL);return 0;}if(a==(-2147483647-1)&&b==-1){tl_a64_trap(5UL);return 0;}return a%b;}\n"); }
    if c_refs_has(refs, "tl_wdiv_i32") { out.push_str("static i32 tl_wdiv_i32(i32 a,i32 b){if(b==0){tl_a64_trap(4UL);return 0;}if(a==(-2147483647-1)&&b==-1)return a;return a/b;}\n"); }
    if c_refs_has(refs, "tl_wrem_i32") { out.push_str("static i32 tl_wrem_i32(i32 a,i32 b){if(b==0){tl_a64_trap(4UL);return 0;}if(a==(-2147483647-1)&&b==-1)return 0;return a%b;}\n"); }
    if c_refs_has(refs, "tl_and_i32") { out.push_str("static i32 tl_and_i32(i32 a,i32 b){return tl_u32_to_i32((u32)a&(u32)b);}\n"); }
    if c_refs_has(refs, "tl_or_i32") { out.push_str("static i32 tl_or_i32(i32 a,i32 b){return tl_u32_to_i32((u32)a|(u32)b);}\n"); }
    if c_refs_has(refs, "tl_xor_i32") { out.push_str("static i32 tl_xor_i32(i32 a,i32 b){return tl_u32_to_i32((u32)a^(u32)b);}\n"); }
    if c_refs_has(refs, "tl_shl_i32") { out.push_str("static i32 tl_shl_i32(i32 a,u64 s){if(s>=32UL){tl_a64_trap(5UL);}return tl_u32_to_i32((u32)a<<(s&31UL));}\n"); }
    if c_refs_has(refs, "tl_wshl_i32") { out.push_str("static i32 tl_wshl_i32(i32 a,u64 s){return tl_u32_to_i32((u32)a<<(s&31UL));}\n"); }
    if c_refs_has(refs, "tl_shr_i32") { out.push_str("static i32 tl_shr_i32(i32 a,u64 s){if(s>=32UL){tl_a64_trap(5UL);}{u32 sh=(u32)(s&31UL);if(sh==0u)return a;u32 r=(u32)a>>sh;if(a<0)r|=(~0u<<(32u-sh));return tl_u32_to_i32(r);}}\n"); }
    if c_refs_has(refs, "tl_wshr_i32") { out.push_str("static i32 tl_wshr_i32(i32 a,u64 s){u32 sh=(u32)(s&31UL);if(sh==0u)return a;u32 r=(u32)a>>sh;if(a<0)r|=(~0u<<(32u-sh));return tl_u32_to_i32(r);}\n"); }
    if c_refs_has(refs, "tl_neg_i32") { out.push_str("static i32 tl_neg_i32(i32 a){if(a==(-2147483647-1)){tl_a64_trap(5UL);return 0;}return (i32)(-a);}\n"); }
    if c_refs_has(refs, "tl_wneg_i32") { out.push_str("static i32 tl_wneg_i32(i32 a){return tl_u32_to_i32(0u-(u32)a);}\n"); }
    if c_refs_has(refs, "tl_bnot_i32") { out.push_str("static i32 tl_bnot_i32(i32 a){return tl_u32_to_i32(~(u32)a);}\n"); }
    if c_refs_has(refs, "tl_wadd_i32") { out.push_str("static i32 tl_wadd_i32(i32 a,i32 b){return tl_u32_to_i32((u32)a+(u32)b);}\n"); }
    if c_refs_has(refs, "tl_wsub_i32") { out.push_str("static i32 tl_wsub_i32(i32 a,i32 b){return tl_u32_to_i32((u32)a-(u32)b);}\n"); }
    if c_refs_has(refs, "tl_wmul_i32") { out.push_str("static i32 tl_wmul_i32(i32 a,i32 b){return tl_u32_to_i32((u32)a*(u32)b);}\n"); }
    if c_refs_has(refs, "tl_add_u64") { out.push_str("static u64 tl_add_u64(u64 a,u64 b){u64 r=a+b;if(r<a){tl_a64_trap(5UL);}return r;}\n"); }
    if c_refs_has(refs, "tl_sub_u64") { out.push_str("static u64 tl_sub_u64(u64 a,u64 b){if(a<b){tl_a64_trap(5UL);}return a-b;}\n"); }
    if c_refs_has(refs, "tl_mul_u64") { out.push_str("static u64 tl_mul_u64(u64 a,u64 b){if(((a|b)>>32)!=0UL&&a!=0UL&&b>18446744073709551615UL/a){tl_a64_trap(5UL);}return a*b;}\n"); }
    if c_refs_has(refs, "tl_div_u64") { out.push_str("static u64 tl_div_u64(u64 a,u64 b){if(b==0UL){tl_a64_trap(4UL);return 0UL;}return a/b;}\n"); }
    if c_refs_has(refs, "tl_rem_u64") { out.push_str("static u64 tl_rem_u64(u64 a,u64 b){if(b==0UL){tl_a64_trap(4UL);return 0UL;}return a%b;}\n"); }
    if c_refs_has(refs, "tl_and_u64") { out.push_str("static u64 tl_and_u64(u64 a,u64 b){return a&b;}\n"); }
    if c_refs_has(refs, "tl_or_u64") { out.push_str("static u64 tl_or_u64(u64 a,u64 b){return a|b;}\n"); }
    if c_refs_has(refs, "tl_xor_u64") { out.push_str("static u64 tl_xor_u64(u64 a,u64 b){return a^b;}\n"); }
    if c_refs_has(refs, "tl_shl_u64") { out.push_str("static u64 tl_shl_u64(u64 a,u64 s){if(s>=64UL){tl_a64_trap(5UL);}return a<<(s&63UL);}\n"); }
    if c_refs_has(refs, "tl_wshl_u64") { out.push_str("static u64 tl_wshl_u64(u64 a,u64 s){return a<<(s&63UL);}\n"); }
    if c_refs_has(refs, "tl_shr_u64") { out.push_str("static u64 tl_shr_u64(u64 a,u64 s){if(s>=64UL){tl_a64_trap(5UL);}return a>>(s&63UL);}\n"); }
    if c_refs_has(refs, "tl_wshr_u64") { out.push_str("static u64 tl_wshr_u64(u64 a,u64 s){return a>>(s&63UL);}\n"); }
    if c_refs_has(refs, "tl_neg_u64") { out.push_str("static u64 tl_neg_u64(u64 a){if(a!=0UL){tl_a64_trap(5UL);}return 0UL;}\n"); }
    if c_refs_has(refs, "tl_wneg_u64") { out.push_str("static u64 tl_wneg_u64(u64 a){return 0UL-a;}\n"); }
    if c_refs_has(refs, "tl_bnot_u64") { out.push_str("static u64 tl_bnot_u64(u64 a){return ~a;}\n"); }
    if c_refs_has(refs, "tl_wadd_u64") { out.push_str("static u64 tl_wadd_u64(u64 a,u64 b){return a+b;}\n"); }
    if c_refs_has(refs, "tl_wsub_u64") { out.push_str("static u64 tl_wsub_u64(u64 a,u64 b){return a-b;}\n"); }
    if c_refs_has(refs, "tl_wmul_u64") { out.push_str("static u64 tl_wmul_u64(u64 a,u64 b){return a*b;}\n"); }
    if c_refs_has(refs, "tl_add_i64") { out.push_str("static i64 tl_add_i64(i64 a,i64 b){if((b>0&&a>9223372036854775807L-b)||(b<0&&a<(-9223372036854775807L-1L)-b)){tl_a64_trap(5UL);return 0;}return a+b;}\n"); }
    if c_refs_has(refs, "tl_sub_i64") { out.push_str("static i64 tl_sub_i64(i64 a,i64 b){if((b<0&&a>9223372036854775807L+b)||(b>0&&a<(-9223372036854775807L-1L)+b)){tl_a64_trap(5UL);return 0;}return a-b;}\n"); }
    if c_refs_has(refs, "tl_mul_i64") { out.push_str("static i64 tl_mul_i64(i64 a,i64 b){if(a>=-2147483648L&&a<=2147483647L&&b>=-2147483648L&&b<=2147483647L)return a*b;if(a>0?(b>0?a>9223372036854775807L/b:b<(-9223372036854775807L-1L)/a):(b>0?a<(-9223372036854775807L-1L)/b:a!=0&&b<9223372036854775807L/a)){tl_a64_trap(5UL);return 0;}return a*b;}\n"); }
    if c_refs_has(refs, "tl_div_i64") { out.push_str("static i64 tl_div_i64(i64 a,i64 b){if(b==0){tl_a64_trap(4UL);return 0;}if(a==(-9223372036854775807L-1L)&&b==-1){tl_a64_trap(5UL);return 0;}return a/b;}\n"); }
    if c_refs_has(refs, "tl_rem_i64") { out.push_str("static i64 tl_rem_i64(i64 a,i64 b){if(b==0){tl_a64_trap(4UL);return 0;}if(a==(-9223372036854775807L-1L)&&b==-1){tl_a64_trap(5UL);return 0;}return a%b;}\n"); }
    if c_refs_has(refs, "tl_wdiv_i64") { out.push_str("static i64 tl_wdiv_i64(i64 a,i64 b){if(b==0){tl_a64_trap(4UL);return 0;}if(a==(-9223372036854775807L-1L)&&b==-1)return a;return a/b;}\n"); }
    if c_refs_has(refs, "tl_wrem_i64") { out.push_str("static i64 tl_wrem_i64(i64 a,i64 b){if(b==0){tl_a64_trap(4UL);return 0;}if(a==(-9223372036854775807L-1L)&&b==-1)return 0;return a%b;}\n"); }
    if c_refs_has(refs, "tl_and_i64") { out.push_str("static i64 tl_and_i64(i64 a,i64 b){return tl_u64_to_i64((u64)a&(u64)b);}\n"); }
    if c_refs_has(refs, "tl_or_i64") { out.push_str("static i64 tl_or_i64(i64 a,i64 b){return tl_u64_to_i64((u64)a|(u64)b);}\n"); }
    if c_refs_has(refs, "tl_xor_i64") { out.push_str("static i64 tl_xor_i64(i64 a,i64 b){return tl_u64_to_i64((u64)a^(u64)b);}\n"); }
    if c_refs_has(refs, "tl_shl_i64") { out.push_str("static i64 tl_shl_i64(i64 a,u64 s){if(s>=64UL){tl_a64_trap(5UL);}return tl_u64_to_i64((u64)a<<(s&63UL));}\n"); }
    if c_refs_has(refs, "tl_wshl_i64") { out.push_str("static i64 tl_wshl_i64(i64 a,u64 s){return tl_u64_to_i64((u64)a<<(s&63UL));}\n"); }
    if c_refs_has(refs, "tl_shr_i64") { out.push_str("static i64 tl_shr_i64(i64 a,u64 s){if(s>=64UL){tl_a64_trap(5UL);}{u32 sh=(u32)(s&63UL);if(sh==0u)return a;u64 r=(u64)a>>sh;if(a<0)r|=(~0UL<<(64u-sh));return tl_u64_to_i64(r);}}\n"); }
    if c_refs_has(refs, "tl_wshr_i64") { out.push_str("static i64 tl_wshr_i64(i64 a,u64 s){u32 sh=(u32)(s&63UL);if(sh==0u)return a;u64 r=(u64)a>>sh;if(a<0)r|=(~0UL<<(64u-sh));return tl_u64_to_i64(r);}\n"); }
    if c_refs_has(refs, "tl_neg_i64") { out.push_str("static i64 tl_neg_i64(i64 a){if(a==(-9223372036854775807L-1L)){tl_a64_trap(5UL);return 0;}return (i64)(-a);}\n"); }
    if c_refs_has(refs, "tl_wneg_i64") { out.push_str("static i64 tl_wneg_i64(i64 a){return tl_u64_to_i64(0UL-(u64)a);}\n"); }
    if c_refs_has(refs, "tl_bnot_i64") { out.push_str("static i64 tl_bnot_i64(i64 a){return tl_u64_to_i64(~(u64)a);}\n"); }
    if c_refs_has(refs, "tl_wadd_i64") { out.push_str("static i64 tl_wadd_i64(i64 a,i64 b){return tl_u64_to_i64((u64)a+(u64)b);}\n"); }
    if c_refs_has(refs, "tl_wsub_i64") { out.push_str("static i64 tl_wsub_i64(i64 a,i64 b){return tl_u64_to_i64((u64)a-(u64)b);}\n"); }
    if c_refs_has(refs, "tl_wmul_i64") { out.push_str("static i64 tl_wmul_i64(i64 a,i64 b){return tl_u64_to_i64((u64)a*(u64)b);}\n"); }
    if c_refs_has(refs, "tl_bounds") { out.push_str("static void tl_bounds(u64 i,u64 n){if(i>=n){tl_a64_trap(6UL);}}\n"); }
    if c_refs_has(refs, "tl_bounds_range") { out.push_str("static void tl_bounds_range(u64 lo,u64 hi,u64 n){if(lo>hi||hi>n){tl_a64_trap(6UL);}}\n"); }

    if c_refs_has(refs, "tl_clz64") {
        out.push_str("static u64 tl_clz64(u64 x){if(x==0UL)return 64UL;u64 n=0UL;if((x>>32)==0UL){n+=32UL;x<<=32;}if((x>>48)==0UL){n+=16UL;x<<=16;}if((x>>56)==0UL){n+=8UL;x<<=8;}if((x>>60)==0UL){n+=4UL;x<<=4;}if((x>>62)==0UL){n+=2UL;x<<=2;}if((x>>63)==0UL){n+=1UL;}return n;}\n");
    }
    if c_refs_has(refs, "tl_rbit64") {
        out.push_str("static u64 tl_rbit64(u64 x){x=((x&0x5555555555555555UL)<<1)|((x>>1)&0x5555555555555555UL);x=((x&0x3333333333333333UL)<<2)|((x>>2)&0x3333333333333333UL);x=((x&0x0F0F0F0F0F0F0F0FUL)<<4)|((x>>4)&0x0F0F0F0F0F0F0F0FUL);x=((x&0x00FF00FF00FF00FFUL)<<8)|((x>>8)&0x00FF00FF00FF00FFUL);x=((x&0x0000FFFF0000FFFFUL)<<16)|((x>>16)&0x0000FFFF0000FFFFUL);return (x<<32)|(x>>32);}\n");
    }
    if c_refs_has(refs, "tl_popcnt64") {
        out.push_str("static u64 tl_popcnt64(u64 x){u64 c=0UL;while(x!=0UL){x&=x-1UL;c+=1UL;}return c;}\n");
    }
    if c_refs_has(refs, "tl_str_eq") {
        out.push_str("static u8 tl_str_eq(const u8 *a,const u8 *b){u64 la=tl_ld_u64(a+8),lb=tl_ld_u64(b+8);if(la!=lb)return 0u;if(la==0UL)return 1u;return tl_memcmp(tl_ld_ptr(a),tl_ld_ptr(b),(tl_usize)la)==0?1u:0u;}\n");
    }
    if c_refs_has(refs, "tl_str_cmp") {
        out.push_str("static u32 tl_str_cmp(const u8 *a,const u8 *b){u64 la=tl_ld_u64(a+8),lb=tl_ld_u64(b+8);u64 m=la<lb?la:lb;if(m>0UL){int r=tl_memcmp(tl_ld_ptr(a),tl_ld_ptr(b),(tl_usize)m);if(r<0)return 0u;if(r>0)return 2u;}if(la<lb)return 0u;if(la>lb)return 2u;return 1u;}\n");
    }
}

fn emit_c99_rodata_item(out: &mut String, item: &CRodataItem, is_static: bool) with Alloc {
    let bs = item.bytes.as_slice();
    let mut printable = bs.len() <= 2048usize;
    if printable {
        for i in 0usize..bs.len() {
            let b = bs[i];
            if !((b >= 0x20u8 && b <= 0x7eu8) || b == 9u8 || b == 10u8) {
                printable = false;
                break;
            }
        }
    }
    if is_static {
        out.push_str("static ");
    }
    out.push_str("const u8 ");
    out.push_str(item.sym.as_str());
    out.push_str("[]=");
    if printable {
        out.push('"');
        let mut prev_q = false;
        for i in 0usize..bs.len() {
            let b = bs[i];
            if b == b'"' {
                out.push_str("\\\"");
                prev_q = false;
            } else if b == b'\\' {
                out.push_str("\\\\");
                prev_q = false;
            } else if b == 10u8 {
                out.push_str("\\n");
                prev_q = false;
            } else if b == 9u8 {
                out.push_str("\\t");
                prev_q = false;
            } else if b == b'?' && prev_q {
                out.push_str("\\?");
                prev_q = false;
            } else {
                out.push(b as char);
                prev_q = b == b'?';
            }
        }
        out.push_str("\";\n");
    } else {
        out.push('{');
        for i in 0usize..bs.len() {
            if i > 0usize {
                out.push(',');
                if (i % 24usize) == 0usize {
                    out.push('\n');
                }
            }
            mono_push_u64_dec(out, bs[i] as u64);
        }
        if bs.len() > 0usize {
            out.push_str(",0");
        } else {
            out.push('0');
        }
        out.push_str("};\n");
    }
}

fn emit_c99_rodata_sorted(out: &mut String, items: &Vec<CRodataItem>, is_static: bool) with Alloc {
    let n = items.len();
    let mut keys: Vec<String> = Vec::with_capacity(n);
    let mut order: Vec<usize> = Vec::with_capacity(n);
    for i in 0usize..n {
        keys.push(items[i].sym.clone());
        order.push(i);
    }
    heapsort_str_indices(&keys, &mut order);
    for i in 0usize..n {
        emit_c99_rodata_item(out, &items[order[i]], is_static);
    }
}

// ---- Specialized C99 Emitters: Derives, Syscalls, FFI, ExtOps, Prims & Intrinsics -------------------

fn is_fieldless_enum(mod_st: &mut CModule, prog: &MonoProgram, ty_id: u32) -> bool with Alloc + div {
    match mod_st.wl.tys.get(ty_id) {
        MonoTy::Enum { .. } => {
            mod_st.wl.tys.ensure_layout(prog, ty_id);
            let nv = mod_st.wl.tys.layouts[ty_id as usize].variants.len();
            if nv == 0usize {
                return false;
            }
            for vi in 0usize..nv {
                if mod_st.wl.tys.layouts[ty_id as usize].variants[vi].payload_size > 0u32 {
                    return false;
                }
            }
            true
        }
        _ => false,
    }
}

fn compact_indent_and_unused_params(body: &str, param_names: &Vec<String>) -> String with Alloc {
    let mut refs: HashMap<String, bool> = HashMap::with_capacity(32usize);
    scan_c_idents(body, &mut refs);
    let mut voids = String::new();
    for i in 0usize..param_names.len() {
        if !refs.contains_key(&param_names[i]) {
            voids.push_str(" (void)");
            voids.push_str(param_names[i].as_str());
            voids.push_str(";\n");
        }
    }
    let bs = body.as_bytes();
    let mut out = String::with_capacity(voids.len() + bs.len());
    out.push_str(voids.as_str());
    let mut i: usize = 0usize;
    let n = bs.len();
    while i < n
        decreases n - i
    {
        // Compact leading 4-space runs per line to 1 space per indent level
        let mut spaces: usize = 0usize;
        while i + spaces < n && bs[i + spaces] == b' '
            decreases n - (i + spaces)
        {
            spaces += 1usize;
        }
        if spaces >= 4usize {
            let levels = spaces / 4usize;
            for _ in 0usize..levels {
                out.push(' ');
            }
            i += spaces;
        }
        while i < n
            decreases n - i
        {
            let b = bs[i];
            out.push(b as char);
            i += 1usize;
            if b == 10u8 {
                break;
            }
        }
    }
    out
}

fn build_c_fn_meta(
    prog: &MonoProgram,
    tys: &mut MonoTyArena,
    sym_name: &str,
    param_tys: &[u32],
    ret_ty: u32,
) -> (bool, Vec<String>, String, String) with Alloc + div {
    let rk = c_ty_kind(prog, tys, ret_ty);
    let ret_is_scalar = rk == CK_SCALAR;
    let mut proto = String::with_capacity(96usize);
    let mut sig = String::with_capacity(64usize);
    let mut pnames: Vec<String> = Vec::with_capacity(param_tys.len() + 1usize);
    if rk == CK_SCALAR {
        let rty_s = c_scalar_type_name(tys, ret_ty);
        proto.push_str(rty_s);
        proto.push(' ');
        sig.push_str(rty_s);
    } else {
        proto.push_str("void ");
        sig.push_str("void");
    }
    proto.push_str(sym_name);
    proto.push('(');
    sig.push('(');
    let mut n_emitted: usize = 0usize;
    if rk == CK_AGG {
        proto.push_str("u8 *__ret");
        sig.push_str("u8 *__ret");
        pnames.push(String::from_str("__ret"));
        n_emitted += 1usize;
    }
    for i in 0usize..param_tys.len() {
        let pk = c_ty_kind(prog, tys, param_tys[i]);
        if pk == CK_ZST {
            continue;
        }
        if n_emitted > 0usize {
            proto.push_str(", ");
            sig.push(',');
        }
        let mut pn = String::with_capacity(8usize);
        pn.push('p');
        mono_push_u64_dec(&mut pn, i as u64);
        if pk == CK_SCALAR {
            let ct = c_scalar_type_name(tys, param_tys[i]);
            proto.push_str(ct);
            if !tys.is_ref_or_ptr(param_tys[i]) {
                proto.push(' ');
            }
            proto.push_str(pn.as_str());
            sig.push_str(ct);
            if !tys.is_ref_or_ptr(param_tys[i]) {
                sig.push(' ');
            }
            sig.push_str(pn.as_str());
        } else {
            proto.push_str("const u8 *");
            proto.push_str(pn.as_str());
            sig.push_str("const u8 *");
            sig.push_str(pn.as_str());
        }
        pnames.push(pn);
        n_emitted += 1usize;
    }
    if n_emitted == 0usize {
        proto.push_str("void");
        sig.push_str("void");
    }
    proto.push(')');
    sig.push(')');
    (ret_is_scalar, pnames, sig, proto)
}

fn c_push_inst_fn(
    mod_st: &mut CModule,
    prog: &MonoProgram,
    inst_idx: usize,
    body: &str,
) with Alloc + div {
    let is_entry = inst_idx == mod_st.entry_inst_idx;
    let fidx = mod_st.wl.insts[inst_idx].file_idx;
    let mod_path = String::from_str(prog.file_mod_path(fidx));
    let sym = mod_st.c_sym_for_inst(prog, inst_idx);
    let desc = mod_st.desc_for_inst(prog, inst_idx);
    let ret_ty = mod_st.wl.insts[inst_idx].ret_ty;
    let mut ptys: Vec<u32> = Vec::with_capacity(mod_st.wl.insts[inst_idx].param_tys.len());
    for i in 0usize..mod_st.wl.insts[inst_idx].param_tys.len() {
        ptys.push(mod_st.wl.insts[inst_idx].param_tys[i]);
    }
    let (ret_is_scalar, param_names, sig_no_name, proto_no_static) =
        build_c_fn_meta(prog, &mut mod_st.wl.tys, sym.as_str(), ptys.as_slice(), ret_ty);
    let final_body = compact_indent_and_unused_params(body, &param_names);
    mod_st.push_emit_fn(CEmitFn {
        mod_path,
        sym,
        desc,
        is_static: false,
        is_entry,
        ret_is_scalar,
        param_names,
        sig_no_name,
        proto_no_static,
        body: final_body,
        icf_target: String::new(),
    });
}

/// Emits a call to fat closure at `fat_ptr_expr` returning directly out of the enclosing intrinsic fn.
fn emit_return_fat_closure_call_c(
    out: &mut String,
    prog: &MonoProgram,
    tys: &mut MonoTyArena,
    env_ptr_ty: u32,
    fat_ptr_expr: &str,
    user_arg_tys: &[u32],
    user_arg_exprs: &Vec<String>,
    ret_ty: u32,
) with Alloc + div {
    let mut full_ptys: Vec<u32> = Vec::with_capacity(user_arg_tys.len() + 1usize);
    full_ptys.push(env_ptr_ty);
    for i in 0usize..user_arg_tys.len() {
        full_ptys.push(user_arg_tys[i]);
    }
    let rk = c_ty_kind(prog, tys, ret_ty);
    out.push_str("    ");
    if rk == CK_SCALAR {
        out.push_str("return ");
    }
    out.push_str("((");
    emit_c_fn_ptr_type(out, prog, tys, full_ptys.as_slice(), ret_ty);
    out.push_str(")tl_ld_fn(");
    out.push_str(fat_ptr_expr);
    out.push_str("))(");
    let mut n_args: usize = 0usize;
    if rk == CK_AGG {
        out.push_str("__ret");
        n_args += 1usize;
    }
    if n_args > 0usize {
        out.push_str(", ");
    }
    out.push_str("tl_ld_ptr(");
    out.push_str(fat_ptr_expr);
    out.push_str(" + 8)");
    for i in 0usize..user_arg_tys.len() {
        let ak = c_ty_kind(prog, tys, user_arg_tys[i]);
        if ak == CK_ZST {
            continue;
        }
        out.push_str(", ");
        out.push_str(user_arg_exprs[i].as_str());
    }
    out.push_str(");\n");
}

// ---- Structural Comparison (`==`, `!=`, `<`, `<=`, `>`, `>=`) --------------------------------------
//
// `==` is structural equality: every field, the tag and the active variant's payload, every element,
// and what a reference points to. An order is lexicographic over the same parts. Each compared type
// gets one C helper, so recursive types compare too.

/// How the comparison operators see a value of one type.
enum CCmpClass {
    /// No runtime bytes: all values are equal.
    Zst,
    /// Integer, `bool` or `char`: compare the words.
    Word,
    /// Raw pointer: compare the addresses.
    Addr,
    /// `&T` or `&mut T`: compare the pointees.
    Ref(u32),
    /// `&str`.
    Str,
    /// Slice (`None`) or array (`Some(n)`) of one element type.
    Seq(u32, Option<u64>),
    /// Tuple or struct.
    Product,
    /// Enum with a `u32` tag.
    Sum,
    /// Function pointer: code addresses are not values (identical functions are folded).
    Fn,
}

/// Whether comparing or hashing a `ty` value that has no bytes (or is a variant's empty payload)
/// must still call a hand-written impl, its own or a part's.
fn c_zst_calls_impl(mod_st: &mut CModule, prog: &MonoProgram, ty: u32) -> bool with Alloc + div {
    if let MonoTy::Struct { .. } = mod_st.wl.tys.get(ty) {
        if let CCmpImpl::Explicit(_) = c_cmp_impl(mod_st, prog, ty, "eq", "Eq") { return true; }
        if let CCmpImpl::Explicit(_) = c_cmp_impl(mod_st, prog, ty, "cmp", "Ord") { return true; }
        if c_hash_impl(mod_st, prog, ty).is_some() { return true; }
    }
    c_zst_parts_call_impl(mod_st, prog, ty)
}

/// The same for the parts alone: fields, array elements and variant payloads.
fn c_zst_parts_call_impl(mod_st: &mut CModule, prog: &MonoProgram, ty: u32) -> bool with Alloc + div {
    let mut parts: Vec<u32> = Vec::new();
    match mod_st.wl.tys.get(ty) {
        MonoTy::Array(e, n) => {
            if *n > 0u64 { parts.push(*e); }
        }
        MonoTy::Tuple(_) | MonoTy::Struct { .. } | MonoTy::Enum { .. } => {
            mod_st.wl.tys.ensure_layout(prog, ty);
            let lay = &mod_st.wl.tys.layouts[ty as usize];
            for fi in 0usize..lay.fields.len() {
                if !lay.fields[fi].is_ghost { parts.push(lay.fields[fi].ty); }
            }
            for vi in 0usize..lay.variants.len() {
                for fi in 0usize..lay.variants[vi].fields.len() {
                    if !lay.variants[vi].fields[fi].is_ghost { parts.push(lay.variants[vi].fields[fi].ty); }
                }
            }
        }
        _ => {}
    }
    for i in 0usize..parts.len() {
        if mod_st.wl.tys.size_of(prog, parts[i]) == 0u32 && c_zst_calls_impl(mod_st, prog, parts[i]) {
            return true;
        }
    }
    false
}

/// A fieldless enum whose tags are all there is to compare.
fn c_is_tag_only(mod_st: &mut CModule, prog: &MonoProgram, ty: u32) -> bool with Alloc + div {
    is_fieldless_enum(mod_st, prog, ty) && !c_zst_parts_call_impl(mod_st, prog, ty)
}

fn c_cmp_class(mod_st: &mut CModule, prog: &MonoProgram, ty: u32) -> CCmpClass with Alloc + div {
    if mod_st.wl.tys.size_of(prog, ty) == 0u32 && !c_zst_calls_impl(mod_st, prog, ty) {
        return CCmpClass::Zst;
    }
    match mod_st.wl.tys.get(ty) {
        MonoTy::Unit | MonoTy::Never => CCmpClass::Zst,
        MonoTy::Bool
        | MonoTy::Char
        | MonoTy::U8
        | MonoTy::U16
        | MonoTy::U32
        | MonoTy::U64
        | MonoTy::Usize
        | MonoTy::I8
        | MonoTy::I16
        | MonoTy::I32
        | MonoTy::I64
        | MonoTy::Isize => CCmpClass::Word,
        MonoTy::Ptr(_) | MonoTy::MutPtr(_) => CCmpClass::Addr,
        MonoTy::Ref(e) | MonoTy::MutRef(e) => CCmpClass::Ref(*e),
        MonoTy::Str => CCmpClass::Str,
        MonoTy::Slice(e) | MonoTy::MutSlice(e) => CCmpClass::Seq(*e, Option::None),
        MonoTy::Array(e, n) => CCmpClass::Seq(*e, Option::Some(*n)),
        MonoTy::Tuple(_) | MonoTy::Struct { .. } => CCmpClass::Product,
        MonoTy::Enum { .. } => CCmpClass::Sum,
        MonoTy::FnPtr { .. } => CCmpClass::Fn,
    }
}

/// Where the comparison of a struct or enum type comes from.
enum CCmpImpl {
    /// Hand-written `impl Eq` or `impl Ord`: the value need not be its representation (`String`,
    /// `Vec`, `Box`), so comparisons call it.
    Explicit(usize),
    /// Derived or built in: compare the representation.
    Derived,
    /// No implementation.
    Missing,
}

/// Finds the `method` of `trait_name` for `ty`. The `lang` types that are plain data (their impls
/// only forward to the components) count as `Derived`, so they need no impl on a component.
fn c_cmp_impl(
    mod_st: &mut CModule,
    prog: &MonoProgram,
    ty: u32,
    method: &str,
    trait_name: &str,
) -> CCmpImpl with Alloc + div {
    let is_eq = method == "eq";
    let plain = match mod_st.wl.tys.get(ty) {
        MonoTy::Struct { mod_path, .. } | MonoTy::Enum { mod_path, .. } => {
            let m = mod_path.as_str();
            m == "lang::option"
                || m == "lang::result"
                || m == "lang::ordering"
                || (is_eq && (m == "lang::range" || m == "lang::try"))
        }
        _ => true,
    };
    if plain {
        return CCmpImpl::Derived;
    }
    let mut args: Vec<u32> = Vec::with_capacity(1usize);
    args.push(mod_st.wl.tys.intern(MonoTy::Ref(ty)));
    if let Option::Some(inst) = mod_st.wl.resolve_trait_impl(prog, ty, trait_name, method, &args) {
        return CCmpImpl::Explicit(inst);
    }
    let attrs = prog.type_item_attrs(mod_st.wl.tys.type_key(ty).as_str());
    let derives = if is_eq { attrs.derive_eq } else { attrs.derive_ord };
    if derives || is_fieldless_enum(mod_st, prog, ty) {
        CCmpImpl::Derived
    } else {
        CCmpImpl::Missing
    }
}

/// The scalar of type `ty` loaded from `addr`; a pointer loads as its address.
fn c_cmp_load(mod_st: &CModule, ty: u32, addr: &str) -> String with Alloc {
    let mut s = String::with_capacity(addr.len() + 24usize);
    if mod_st.wl.tys.is_ref_or_ptr(ty) {
        s.push_str("(tl_usize)");
    }
    s.push_str("tl_ld_");
    s.push_str(c_scalar_helper_suf(&mod_st.wl.tys, ty));
    s.push('(');
    s.push_str(addr);
    s.push(')');
    s
}

fn c_cmp_deref(addr: &str) -> String with Alloc {
    let mut s = String::from_str("tl_ld_ptr(");
    s.push_str(addr);
    s.push(')');
    s
}

fn c_cmp_call(sym: &str, a: &str, b: &str) -> String with Alloc {
    let mut s = String::with_capacity(sym.len() + a.len() + b.len() + 8usize);
    s.push_str(sym);
    s.push('(');
    s.push_str(a);
    s.push_str(", ");
    s.push_str(b);
    s.push(')');
    s
}

/// `{base} + off` as a `u8 *` expression.
fn c_cmp_at(base: &str, off: u32) -> String with Alloc {
    if off == 0u32 {
        return String::from_str(base);
    }
    let mut s = String::from_str("tl_ptr_add(");
    s.push_str(base);
    s.push_str(", ");
    mono_push_u32_dec(&mut s, off);
    s.push_str("UL)");
    s
}

/// Element `i` of the sequence starting at `base`.
fn c_cmp_elem(base: &str, stride: u32) -> String with Alloc {
    let mut s = String::from_str("tl_ptr_add(");
    s.push_str(base);
    s.push_str(", i * ");
    mono_push_u32_dec(&mut s, stride);
    s.push_str("UL)");
    s
}

/// A `u8` C expression, 1 iff the values of type `ty` at addresses `a` and `b` are equal.
fn c_eq_expr(mod_st: &mut CModule, prog: &MonoProgram, ty: u32, a: &str, b: &str) -> String with Alloc + div {
    let mut inline_words = false;
    match c_cmp_class(mod_st, prog, ty) {
        CCmpClass::Zst => return String::from_str("1u"),
        CCmpClass::Word | CCmpClass::Addr => {
            inline_words = true;
        }
        CCmpClass::Ref(inner) => {
            let pa = c_cmp_deref(a);
            let pb = c_cmp_deref(b);
            return c_eq_expr(mod_st, prog, inner, pa.as_str(), pb.as_str());
        }
        CCmpClass::Str => return c_cmp_call("tl_str_eq", a, b),
        _ => {}
    }
    let mut explicit: Option<usize> = Option::None;
    if !inline_words {
        if let CCmpImpl::Explicit(inst) = c_cmp_impl(mod_st, prog, ty, "eq", "Eq") {
            explicit = Option::Some(inst);
        }
    }
    let is_tag = !inline_words && explicit.is_none() && c_is_tag_only(mod_st, prog, ty);
    if inline_words || is_tag {
        let load_ty = if is_tag { TY_U32 } else { ty };
        let la = c_cmp_load(mod_st, load_ty, a);
        let lb = c_cmp_load(mod_st, load_ty, b);
        let mut s = String::from_str("(u8)(");
        s.push_str(la.as_str());
        s.push_str(" == ");
        s.push_str(lb.as_str());
        s.push_str(" ? 1u : 0u)");
        return s;
    }
    let sym = match explicit {
        Option::Some(inst) => mod_st.c_sym_for_inst(prog, inst),
        Option::None => c_cmp_helper(mod_st, prog, ty, false),
    };
    c_cmp_call(sym.as_str(), a, b)
}

/// A `u32` C expression ordering the values of type `ty` at `a` and `b` in `Ordering` tag order:
/// 0 less, 1 equal, 2 greater.
fn c_ord_expr(mod_st: &mut CModule, prog: &MonoProgram, ty: u32, a: &str, b: &str) -> String with Alloc + div {
    let mut inline_words = false;
    match c_cmp_class(mod_st, prog, ty) {
        CCmpClass::Zst => return String::from_str("1u"),
        CCmpClass::Word | CCmpClass::Addr => {
            inline_words = true;
        }
        CCmpClass::Ref(inner) => {
            let pa = c_cmp_deref(a);
            let pb = c_cmp_deref(b);
            return c_ord_expr(mod_st, prog, inner, pa.as_str(), pb.as_str());
        }
        CCmpClass::Str => return c_cmp_call("tl_str_cmp", a, b),
        _ => {}
    }
    let mut is_tag = false;
    if !inline_words && c_is_tag_only(mod_st, prog, ty) {
        if let CCmpImpl::Derived = c_cmp_impl(mod_st, prog, ty, "cmp", "Ord") {
            is_tag = true;
        }
    }
    if inline_words || is_tag {
        let load_ty = if is_tag { TY_U32 } else { ty };
        let la = c_cmp_load(mod_st, load_ty, a);
        let lb = c_cmp_load(mod_st, load_ty, b);
        let mut s = String::from_str("(u32)(");
        s.push_str(la.as_str());
        s.push_str(" < ");
        s.push_str(lb.as_str());
        s.push_str(" ? 0u : ");
        s.push_str(la.as_str());
        s.push_str(" > ");
        s.push_str(lb.as_str());
        s.push_str(" ? 2u : 1u)");
        return s;
    }
    let sym = c_cmp_helper(mod_st, prog, ty, true);
    c_cmp_call(sym.as_str(), a, b)
}

/// Symbol of the C helper comparing two values of type `ty` held at `p0` and `p1`: `u8` equality,
/// or with `ord` the `u32` order of `c_ord_expr`.
fn c_cmp_helper(mod_st: &mut CModule, prog: &MonoProgram, ty: u32, ord: bool) -> String with Alloc + div {
    let key = ((ty as u64) << 2u32) | (if ord { 1u64 } else { 0u64 });
    if let Option::Some(s) = mod_st.cmp_helpers.get(&key) {
        return s.clone();
    }
    let mut desc = String::from_str(if ord { "cmp " } else { "== " });
    canonical_mono_ty_desc(&mod_st.wl.tys, ty, &mut desc, 0u32);
    let mut sym = String::from_str(if ord { "tl_ord__" } else { "tl_eq__" });
    push_hex_u64_n(&mut sym, fnv1a_64(desc.as_str()), 16usize);
    let mut taken = false;
    if let Option::Some(prev) = mod_st.used_sym_keys.get(&sym) {
        taken = prev.as_str() != desc.as_str();
    }
    if taken {
        sym.push('_');
        mono_push_u32_dec(&mut sym, ty);
    }
    let _ = mod_st.used_sym_keys.insert(sym.clone(), desc.clone());
    // Registered before the body is built, so a recursive type calls itself.
    let _ = mod_st.cmp_helpers.insert(key, sym.clone());
    let body = if ord {
        c_ord_helper_body(mod_st, prog, ty)
    } else {
        c_eq_helper_body(mod_st, prog, ty)
    };
    let mut pnames: Vec<String> = Vec::with_capacity(2usize);
    pnames.push(String::from_str("p0"));
    pnames.push(String::from_str("p1"));
    let mut proto = String::from_str(if ord { "u32 " } else { "u8 " });
    proto.push_str(sym.as_str());
    proto.push_str("(u8 *p0, u8 *p1)");
    let final_body = compact_indent_and_unused_params(body.as_str(), &pnames);
    mod_st.push_emit_fn(CEmitFn {
        mod_path: String::from_str("tl_compare"),
        sym: sym.clone(),
        desc,
        is_static: false,
        is_entry: false,
        ret_is_scalar: true,
        param_names: pnames,
        sig_no_name: String::from_str(if ord { "u32(u8 *p0,u8 *p1)" } else { "u8(u8 *p0,u8 *p1)" }),
        proto_no_static: proto,
        body: final_body,
        icf_target: String::new(),
    });
    sym
}

/// Offset and type of each runtime field of a tuple or struct (`variant` `None`) or of one enum
/// variant, in declaration order.
fn c_cmp_fields(
    mod_st: &mut CModule,
    prog: &MonoProgram,
    ty: u32,
    variant: Option<usize>,
) -> Vec<(u32, u32)> with Alloc + div {
    let mut all: Vec<(u32, u32)> = Vec::new();
    match variant {
        Option::None => {
            let n = mod_st.wl.tys.layouts[ty as usize].fields.len();
            for fi in 0usize..n {
                let f = &mod_st.wl.tys.layouts[ty as usize].fields[fi];
                if !f.is_ghost {
                    all.push((f.offset, f.ty));
                }
            }
        }
        Option::Some(vi) => {
            let n = mod_st.wl.tys.layouts[ty as usize].variants[vi].fields.len();
            for fi in 0usize..n {
                let f = &mod_st.wl.tys.layouts[ty as usize].variants[vi].fields[fi];
                if !f.is_ghost {
                    all.push((f.offset, f.ty));
                }
            }
        }
    }
    let mut out: Vec<(u32, u32)> = Vec::new();
    for i in 0usize..all.len() {
        if mod_st.wl.tys.size_of(prog, all[i].1) > 0u32 || c_zst_calls_impl(mod_st, prog, all[i].1) {
            out.push(all[i]);
        }
    }
    out
}

/// One step per field of `ty` or of its `variant`, for a helper of `kind`: 0 `==`, 1 order, 2 hash.
fn c_push_field_steps(
    mod_st: &mut CModule,
    prog: &MonoProgram,
    out: &mut String,
    ty: u32,
    variant: Option<usize>,
    kind: u32,
) with Alloc + div {
    let fields = c_cmp_fields(mod_st, prog, ty, variant);
    for i in 0usize..fields.len() {
        let a = c_cmp_at("p0", fields[i].0);
        if kind == 2u32 {
            c_hash_update(mod_st, prog, out, fields[i].1, a.as_str());
            continue;
        }
        let b = c_cmp_at("p1", fields[i].0);
        if kind == 1u32 {
            out.push_str("    { u32 c = ");
            out.push_str(c_ord_expr(mod_st, prog, fields[i].1, a.as_str(), b.as_str()).as_str());
            out.push_str("; if (c != 1u) return c; }\n");
        } else {
            out.push_str("    if (!");
            out.push_str(c_eq_expr(mod_st, prog, fields[i].1, a.as_str(), b.as_str()).as_str());
            out.push_str(") return 0u;\n");
        }
    }
}

/// Appends a `case` with its field steps for each variant of `ty` that has fields, and closes the
/// `switch` on the tag.
fn c_push_variant_cases(mod_st: &mut CModule, prog: &MonoProgram, out: &mut String, ty: u32, kind: u32) with Alloc + div {
    let nv = mod_st.wl.tys.layouts[ty as usize].variants.len();
    for vi in 0usize..nv {
        if c_cmp_fields(mod_st, prog, ty, Option::Some(vi)).len() == 0usize {
            continue;
        }
        out.push_str("    case ");
        mono_push_u64_dec(out, mod_st.wl.tys.layouts[ty as usize].variants[vi].discr);
        out.push_str("u:\n");
        c_push_field_steps(mod_st, prog, out, ty, Option::Some(vi), kind);
        out.push_str("        break;\n");
    }
    out.push_str("    default: break;\n    }\n");
}

fn c_eq_helper_body(mod_st: &mut CModule, prog: &MonoProgram, ty: u32) -> String with Alloc + div {
    let mut body = String::with_capacity(256usize);
    let mut leaf = false;
    match c_cmp_class(mod_st, prog, ty) {
        CCmpClass::Zst | CCmpClass::Word | CCmpClass::Addr | CCmpClass::Ref(_) | CCmpClass::Str => {
            leaf = true;
        }
        CCmpClass::Fn => {
            mod_st.record_err("C back end: `==` on a function pointer would compare code addresses");
            body.push_str("    return 0u;\n");
        }
        CCmpClass::Seq(elem, count) => {
            let esz = mod_st.wl.tys.size_of(prog, elem);
            let stride = mono_align_up(esz, mod_st.wl.tys.align_of(prog, elem));
            match count {
                Option::Some(n) => {
                    body.push_str("    u64 n = ");
                    mono_push_u64_dec(&mut body, n);
                    body.push_str("UL;\n    u8 *x = p0, *y = p1;\n");
                }
                Option::None => {
                    body.push_str("    u64 n = tl_ld_u64(tl_ptr_add(p0, 8UL));\n");
                    body.push_str("    if (n != tl_ld_u64(tl_ptr_add(p1, 8UL))) return 0u;\n");
                    body.push_str("    u8 *x = tl_ld_ptr(p0), *y = tl_ld_ptr(p1);\n");
                }
            }
            let mut words = false;
            if let CCmpClass::Word = c_cmp_class(mod_st, prog, elem) {
                words = true;
            }
            if esz == 0u32 && !c_zst_calls_impl(mod_st, prog, elem) {
                body.push_str("    (void)n; (void)x; (void)y; return 1u;\n");
            } else if words {
                body.push_str("    return (u8)(tl_memcmp(x, y, (tl_usize)(n * ");
                mono_push_u32_dec(&mut body, esz);
                body.push_str("UL)) == 0 ? 1u : 0u);\n");
            } else {
                let ea = c_cmp_elem("x", stride);
                let eb = c_cmp_elem("y", stride);
                let e = c_eq_expr(mod_st, prog, elem, ea.as_str(), eb.as_str());
                body.push_str("    for (u64 i = 0UL; i < n; i++) {\n        if (!");
                body.push_str(e.as_str());
                body.push_str(") return 0u;\n    }\n    return 1u;\n");
            }
        }
        CCmpClass::Product => {
            mod_st.wl.tys.ensure_layout(prog, ty);
            c_push_field_steps(mod_st, prog, &mut body, ty, Option::None, 0u32);
            body.push_str("    return 1u;\n");
        }
        CCmpClass::Sum => {
            mod_st.wl.tys.ensure_layout(prog, ty);
            body.push_str("    u32 t = tl_ld_u32(p0);\n    if (t != tl_ld_u32(p1)) return 0u;\n");
            body.push_str("    switch (t) {\n");
            c_push_variant_cases(mod_st, prog, &mut body, ty, 0u32);
            body.push_str("    return 1u;\n");
        }
    }
    if leaf {
        let e = c_eq_expr(mod_st, prog, ty, "p0", "p1");
        body.push_str("    return ");
        body.push_str(e.as_str());
        body.push_str(";\n");
    }
    body
}

fn c_ord_helper_body(mod_st: &mut CModule, prog: &MonoProgram, ty: u32) -> String with Alloc + div {
    let mut body = String::with_capacity(256usize);
    let mut leaf = false;
    let mut nominal = false;
    match c_cmp_class(mod_st, prog, ty) {
        CCmpClass::Zst | CCmpClass::Word | CCmpClass::Addr | CCmpClass::Ref(_) | CCmpClass::Str => {
            leaf = true;
        }
        CCmpClass::Fn => {
            mod_st.record_err("C back end: ordering function pointers would order code addresses");
            body.push_str("    return 1u;\n");
        }
        CCmpClass::Seq(elem, count) => {
            let esz = mod_st.wl.tys.size_of(prog, elem);
            let stride = mono_align_up(esz, mod_st.wl.tys.align_of(prog, elem));
            match count {
                Option::Some(n) => {
                    body.push_str("    u64 n0 = ");
                    mono_push_u64_dec(&mut body, n);
                    body.push_str("UL, n1 = n0;\n    u8 *x = p0, *y = p1;\n");
                }
                Option::None => {
                    body.push_str("    u64 n0 = tl_ld_u64(tl_ptr_add(p0, 8UL)), n1 = tl_ld_u64(tl_ptr_add(p1, 8UL));\n");
                    body.push_str("    u8 *x = tl_ld_ptr(p0), *y = tl_ld_ptr(p1);\n");
                }
            }
            if esz > 0u32 || c_zst_calls_impl(mod_st, prog, elem) {
                let ea = c_cmp_elem("x", stride);
                let eb = c_cmp_elem("y", stride);
                let e = c_ord_expr(mod_st, prog, elem, ea.as_str(), eb.as_str());
                body.push_str("    for (u64 i = 0UL; i < n0 && i < n1; i++) {\n        u32 c = ");
                body.push_str(e.as_str());
                body.push_str(";\n        if (c != 1u) return c;\n    }\n");
            } else {
                body.push_str("    (void)x; (void)y;\n");
            }
            body.push_str("    return (u32)(n0 < n1 ? 0u : n0 > n1 ? 2u : 1u);\n");
        }
        CCmpClass::Product | CCmpClass::Sum => {
            nominal = true;
        }
    }
    if leaf {
        let e = c_ord_expr(mod_st, prog, ty, "p0", "p1");
        body.push_str("    return ");
        body.push_str(e.as_str());
        body.push_str(";\n");
    }
    if !nominal {
        return body;
    }
    match c_cmp_impl(mod_st, prog, ty, "cmp", "Ord") {
        CCmpImpl::Explicit(inst) => {
            let csym = mod_st.c_sym_for_inst(prog, inst);
            body.push_str("    u64 o[1];\n    ");
            body.push_str(csym.as_str());
            body.push_str("((u8 *)o, p0, p1);\n    return tl_ld_u32((u8 *)o);\n");
            return body;
        }
        CCmpImpl::Missing => {
            mod_st.record_err("C back end: ordering a type with no `Ord` implementation or derive");
            body.push_str("    return 1u;\n");
            return body;
        }
        CCmpImpl::Derived => {}
    }
    mod_st.wl.tys.ensure_layout(prog, ty);
    let mut is_sum = false;
    if let CCmpClass::Sum = c_cmp_class(mod_st, prog, ty) {
        is_sum = true;
    }
    if !is_sum {
        c_push_field_steps(mod_st, prog, &mut body, ty, Option::None, 1u32);
        body.push_str("    return 1u;\n");
        return body;
    }
    body.push_str("    u32 t = tl_ld_u32(p0), u = tl_ld_u32(p1);\n");
    body.push_str("    if (t != u) return (u32)(t < u ? 0u : 2u);\n    switch (t) {\n");
    c_push_variant_cases(mod_st, prog, &mut body, ty, 1u32);
    body.push_str("    return 1u;\n");
    body
}

/// The hand-written `impl Hash` the derived hash of a `ty` value inside another calls, if the type
/// has one; anything else hashes the representation.
fn c_hash_impl(mod_st: &mut CModule, prog: &MonoProgram, ty: u32) -> Option<usize> with Alloc + div {
    let plain = match mod_st.wl.tys.get(ty) {
        MonoTy::Struct { mod_path, .. } | MonoTy::Enum { mod_path, .. } => {
            let m = mod_path.as_str();
            m == "lang::option" || m == "lang::result" || m == "lang::ordering"
        }
        _ => true,
    };
    if plain {
        return Option::None;
    }
    let mut args: Vec<u32> = Vec::with_capacity(1usize);
    args.push(mod_st.wl.tys.intern(MonoTy::Struct {
        mod_path: String::from_str("std::hash"),
        name: String::from_str("FxHasher"),
        targs: Vec::new(),
    }));
    mod_st.wl.resolve_trait_impl(prog, ty, "Hash", "hash", &args)
}

/// FNV-1a over the `n` bytes at `addr`, into `h`.
fn c_hash_bytes(out: &mut String, addr: &str, n: u32) with Alloc {
    out.push_str("    for (u64 k = 0UL; k < ");
    mono_push_u32_dec(out, n);
    out.push_str("UL; k++) h = (h ^ (u64)(");
    out.push_str(addr);
    out.push_str(")[k]) * 1099511628211UL;\n");
}

/// Appends the statements that fold the value of type `ty` at `addr` into the hash state `h`.
/// Values that compare equal fold alike: no address, padding or other variant's bytes go in.
fn c_hash_update(
    mod_st: &mut CModule,
    prog: &MonoProgram,
    out: &mut String,
    ty: u32,
    addr: &str,
) with Alloc + div {
    match c_cmp_class(mod_st, prog, ty) {
        CCmpClass::Zst => return,
        CCmpClass::Word | CCmpClass::Addr => {
            let n = mod_st.wl.tys.size_of(prog, ty);
            c_hash_bytes(out, addr, n);
            return;
        }
        CCmpClass::Ref(inner) => {
            let pa = c_cmp_deref(addr);
            c_hash_update(mod_st, prog, out, inner, pa.as_str());
            return;
        }
        CCmpClass::Fn => {
            mod_st.record_err("C back end: hashing a function pointer would hash its code address");
            return;
        }
        CCmpClass::Product | CCmpClass::Sum => {
            if let Option::Some(inst) = c_hash_impl(mod_st, prog, ty) {
                let csym = mod_st.c_sym_for_inst(prog, inst);
                out.push_str("    { u64 st[1], r[1]; st[0] = h; ");
                out.push_str(csym.as_str());
                out.push_str("((u8 *)r, ");
                out.push_str(addr);
                out.push_str(", (u8 *)st); h = r[0]; }\n");
                return;
            }
            if let CCmpImpl::Explicit(_) = c_cmp_impl(mod_st, prog, ty, "eq", "Eq") {
                mod_st.record_err("C back end: derived `Hash` over a type with a hand-written `==` needs its `Hash` impl");
                return;
            }
        }
        CCmpClass::Str | CCmpClass::Seq(_, _) => {}
    }
    let sym = c_hash_helper(mod_st, prog, ty);
    out.push_str("    h = ");
    out.push_str(sym.as_str());
    out.push('(');
    out.push_str(addr);
    out.push_str(", h);\n");
}

/// Symbol of the C helper `u64 f(u8 *p0, u64 h)` that folds the value of type `ty` at `p0` into
/// `h`, field by field.
fn c_hash_helper(mod_st: &mut CModule, prog: &MonoProgram, ty: u32) -> String with Alloc + div {
    let key = ((ty as u64) << 2u32) | 2u64;
    if let Option::Some(s) = mod_st.cmp_helpers.get(&key) {
        return s.clone();
    }
    let mut desc = String::from_str("hash ");
    canonical_mono_ty_desc(&mod_st.wl.tys, ty, &mut desc, 0u32);
    let mut sym = String::from_str("tl_hash__");
    push_hex_u64_n(&mut sym, fnv1a_64(desc.as_str()), 16usize);
    let mut taken = false;
    if let Option::Some(prev) = mod_st.used_sym_keys.get(&sym) {
        taken = prev.as_str() != desc.as_str();
    }
    if taken {
        sym.push('_');
        mono_push_u32_dec(&mut sym, ty);
    }
    let _ = mod_st.used_sym_keys.insert(sym.clone(), desc.clone());
    // Registered before the body is built, so a recursive type calls itself.
    let _ = mod_st.cmp_helpers.insert(key, sym.clone());
    let mut body = String::with_capacity(256usize);
    match c_cmp_class(mod_st, prog, ty) {
        CCmpClass::Zst => {}
        CCmpClass::Word | CCmpClass::Addr | CCmpClass::Ref(_) | CCmpClass::Fn => {
            c_hash_update(mod_st, prog, &mut body, ty, "p0");
        }
        CCmpClass::Str => {
            body.push_str("    u64 n = tl_ld_u64(tl_ptr_add(p0, 8UL));\n    u8 *x = tl_ld_ptr(p0);\n");
            body.push_str("    h = (h ^ n) * 1099511628211UL;\n");
            body.push_str("    for (u64 k = 0UL; k < n; k++) h = (h ^ (u64)x[k]) * 1099511628211UL;\n");
        }
        CCmpClass::Seq(elem, count) => {
            let esz = mod_st.wl.tys.size_of(prog, elem);
            let stride = mono_align_up(esz, mod_st.wl.tys.align_of(prog, elem));
            match count {
                Option::Some(n) => {
                    body.push_str("    u64 n = ");
                    mono_push_u64_dec(&mut body, n);
                    body.push_str("UL;\n    u8 *x = p0;\n");
                }
                Option::None => {
                    body.push_str("    u64 n = tl_ld_u64(tl_ptr_add(p0, 8UL));\n    u8 *x = tl_ld_ptr(p0);\n");
                }
            }
            body.push_str("    h = (h ^ n) * 1099511628211UL;\n");
            if esz > 0u32 || c_zst_calls_impl(mod_st, prog, elem) {
                let ea = c_cmp_elem("x", stride);
                body.push_str("    for (u64 i = 0UL; i < n; i++) {\n");
                c_hash_update(mod_st, prog, &mut body, elem, ea.as_str());
                body.push_str("    }\n");
            } else {
                body.push_str("    (void)x;\n");
            }
        }
        CCmpClass::Product => {
            mod_st.wl.tys.ensure_layout(prog, ty);
            c_push_field_steps(mod_st, prog, &mut body, ty, Option::None, 2u32);
        }
        CCmpClass::Sum => {
            mod_st.wl.tys.ensure_layout(prog, ty);
            body.push_str("    u32 t = tl_ld_u32(p0);\n    h = (h ^ (u64)t) * 1099511628211UL;\n");
            body.push_str("    switch (t) {\n");
            c_push_variant_cases(mod_st, prog, &mut body, ty, 2u32);
        }
    }
    body.push_str("    return h;\n");
    let mut pnames: Vec<String> = Vec::with_capacity(2usize);
    pnames.push(String::from_str("p0"));
    pnames.push(String::from_str("h"));
    let mut proto = String::from_str("u64 ");
    proto.push_str(sym.as_str());
    proto.push_str("(u8 *p0, u64 h)");
    let final_body = compact_indent_and_unused_params(body.as_str(), &pnames);
    mod_st.push_emit_fn(CEmitFn {
        mod_path: String::from_str("tl_compare"),
        sym: sym.clone(),
        desc,
        is_static: false,
        is_entry: false,
        ret_is_scalar: true,
        param_names: pnames,
        sig_no_name: String::from_str("u64(u8 *p0,u64 h)"),
        proto_no_static: proto,
        body: final_body,
        icf_target: String::new(),
    });
    sym
}

fn emit_derived_eq_c(mod_st: &mut CModule, prog: &MonoProgram, inst_idx: usize, ty_id: u32) with Alloc + div {
    let sym = c_cmp_helper(mod_st, prog, ty_id, false);
    let mut body = String::from_str("    return ");
    body.push_str(sym.as_str());
    body.push_str("(p0, p1);\n");
    c_push_inst_fn(mod_st, prog, inst_idx, body.as_str());
}

fn emit_c_field_clone_step(
    mod_st: &mut CModule,
    prog: &MonoProgram,
    out: &mut String,
    src_expr: &str,
    dst_expr: &str,
    fty: u32,
) with Alloc + div {
    mod_st.wl.tys.ensure_layout(prog, fty);
    if !mod_st.wl.tys.layouts[fty as usize].has_drop {
        return;
    }
    let empty_t: Vec<(String, u32)> = Vec::new();
    let empty_c: Vec<(String, u64)> = Vec::new();
    let empty_a: Vec<u32> = Vec::new();
    c_refuse_shadowed(mod_st, prog, fty, "clone");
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
        let csym = mod_st.c_sym_for_inst(prog, rm.inst_idx);
        let fk = c_ty_kind(prog, &mut mod_st.wl.tys, fty);
        if fk == CK_AGG {
            out.push_str("    ");
            out.push_str(csym.as_str());
            out.push('(');
            out.push_str(dst_expr);
            out.push_str(", ");
            out.push_str(src_expr);
            out.push_str(");\n");
        } else if fk == CK_SCALAR {
            let suf = c_scalar_helper_suf(&mod_st.wl.tys, fty);
            out.push_str("    tl_st_");
            out.push_str(suf);
            out.push('(');
            out.push_str(dst_expr);
            out.push_str(", ");
            out.push_str(csym.as_str());
            out.push('(');
            out.push_str(src_expr);
            out.push_str("));\n");
        }
    } else {
        // Keeping the bytewise copy would share what the field owns, and drop it twice.
        mod_st.record_err("C back end: derived `Clone`: a field that owns memory has no `clone`");
    }
}

fn emit_derived_clone_c(
    mod_st: &mut CModule,
    prog: &MonoProgram,
    inst_idx: usize,
    ty_id: u32,
    is_copy: bool,
) with Alloc + div {
    mod_st.wl.tys.ensure_layout(prog, ty_id);
    let sz = mod_st.wl.tys.layouts[ty_id as usize].size;
    let tk = c_ty_kind(prog, &mut mod_st.wl.tys, ty_id);
    let mut body = String::with_capacity(256usize);
    if tk == CK_ZST {
        body.push_str("    (void)p0;\n");
        c_push_inst_fn(mod_st, prog, inst_idx, body.as_str());
        return;
    }
    if tk == CK_SCALAR {
        let suf = c_scalar_helper_suf(&mod_st.wl.tys, ty_id);
        body.push_str("    return tl_ld_");
        body.push_str(suf);
        body.push_str("(p0);\n");
        c_push_inst_fn(mod_st, prog, inst_idx, body.as_str());
        return;
    }
    body.push_str("    tl_memcpy(__ret, p0, ");
    mono_push_u32_dec(&mut body, sz);
    body.push_str("u);\n");
    let has_drop = mod_st.wl.tys.layouts[ty_id as usize].has_drop;
    if is_copy || !has_drop {
        c_push_inst_fn(mod_st, prog, inst_idx, body.as_str());
        return;
    }
    let mut arr_info: Option<(u32, u64)> = Option::None;
    if let MonoTy::Array(e, n) = mod_st.wl.tys.get(ty_id) {
        arr_info = Option::Some((*e, *n));
    }
    if let Option::Some((elem_ty, count)) = arr_info {
        let esz = mod_st.wl.tys.size_of(prog, elem_ty);
        let eal = mod_st.wl.tys.align_of(prog, elem_ty);
        let stride = mono_align_up(esz, eal);
        if count > 0u64 && esz > 0u32 {
            body.push_str("    for (u64 _i = 0UL; _i < ");
            mono_push_u64_dec(&mut body, count);
            body.push_str("UL; _i++) {\n");
            let mut se = String::from_str("tl_ptr_add(p0, _i * ");
            mono_push_u32_dec(&mut se, stride);
            se.push_str("UL)");
            let mut de = String::from_str("tl_ptr_add(__ret, _i * ");
            mono_push_u32_dec(&mut de, stride);
            de.push_str("UL)");
            emit_c_field_clone_step(mod_st, prog, &mut body, se.as_str(), de.as_str(), elem_ty);
            body.push_str("    }\n");
        }
        c_push_inst_fn(mod_st, prog, inst_idx, body.as_str());
        return;
    }
    let tag_size = mod_st.wl.tys.layouts[ty_id as usize].tag_size;
    let n_fields = mod_st.wl.tys.layouts[ty_id as usize].fields.len();
    let n_vars = mod_st.wl.tys.layouts[ty_id as usize].variants.len();
    if tag_size == 0u32 {
        for fi in 0usize..n_fields {
            let is_g = mod_st.wl.tys.layouts[ty_id as usize].fields[fi].is_ghost;
            let fty = mod_st.wl.tys.layouts[ty_id as usize].fields[fi].ty;
            let foff = mod_st.wl.tys.layouts[ty_id as usize].fields[fi].offset;
            let fsz = mod_st.wl.tys.layouts[ty_id as usize].fields[fi].size;
            if is_g || fsz == 0u32 {
                continue;
            }
            let mut se = String::from_str("tl_ptr_add(p0, ");
            mono_push_u32_dec(&mut se, foff);
            se.push_str("UL)");
            let mut de = String::from_str("tl_ptr_add(__ret, ");
            mono_push_u32_dec(&mut de, foff);
            de.push_str("UL)");
            emit_c_field_clone_step(mod_st, prog, &mut body, se.as_str(), de.as_str(), fty);
        }
    } else {
        body.push_str("    switch (tl_ld_u32(p0)) {\n");
        for vi in 0usize..n_vars {
            let vdiscr = mod_st.wl.tys.layouts[ty_id as usize].variants[vi].discr;
            let vflen = mod_st.wl.tys.layouts[ty_id as usize].variants[vi].fields.len();
            if vflen == 0usize {
                continue;
            }
            body.push_str("    case ");
            mono_push_u64_dec(&mut body, vdiscr);
            body.push_str("u:\n");
            for fi in 0usize..vflen {
                let is_g = mod_st.wl.tys.layouts[ty_id as usize].variants[vi].fields[fi].is_ghost;
                let fty = mod_st.wl.tys.layouts[ty_id as usize].variants[vi].fields[fi].ty;
                let foff = mod_st.wl.tys.layouts[ty_id as usize].variants[vi].fields[fi].offset;
                let fsz = mod_st.wl.tys.layouts[ty_id as usize].variants[vi].fields[fi].size;
                if is_g || fsz == 0u32 {
                    continue;
                }
                let mut se = String::from_str("tl_ptr_add(p0, ");
                mono_push_u32_dec(&mut se, foff);
                se.push_str("UL)");
                let mut de = String::from_str("tl_ptr_add(__ret, ");
                mono_push_u32_dec(&mut de, foff);
                de.push_str("UL)");
                emit_c_field_clone_step(mod_st, prog, &mut body, se.as_str(), de.as_str(), fty);
            }
            body.push_str("        break;\n");
        }
        body.push_str("    default: break;\n    }\n");
    }
    c_push_inst_fn(mod_st, prog, inst_idx, body.as_str());
}

fn emit_derived_hash_c(mod_st: &mut CModule, prog: &MonoProgram, inst_idx: usize, ty_id: u32) with Alloc + div {
    // The state is `FxHasher`'s one word; `resolve_method_call` derives for no other hasher.
    let sym = c_hash_helper(mod_st, prog, ty_id);
    let mut body = String::from_str("    u64 _h = tl_ld_u64(p1) ^ 14695981039346656037UL;\n    tl_st_u64(__ret, ");
    body.push_str(sym.as_str());
    body.push_str("(p0, _h));\n");
    c_push_inst_fn(mod_st, prog, inst_idx, body.as_str());
}

fn emit_derived_ord_c(mod_st: &mut CModule, prog: &MonoProgram, inst_idx: usize, ty_id: u32) with Alloc + div {
    let sym = c_cmp_helper(mod_st, prog, ty_id, true);
    let mut body = String::from_str("    tl_st_u32(__ret, ");
    body.push_str(sym.as_str());
    body.push_str("(p0, p1));\n");
    c_push_inst_fn(mod_st, prog, inst_idx, body.as_str());
}

fn emit_c_field_default_init(
    mod_st: &mut CModule,
    prog: &MonoProgram,
    out: &mut String,
    dst_expr: &str,
    fty: u32,
) with Alloc + div {
    let is_zero_prim = mod_st.wl.tys.is_int(fty) || fty == TY_BOOL || fty == TY_CHAR || fty == TY_STR;
    if is_zero_prim {
        return;
    }
    let empty_t: Vec<(String, u32)> = Vec::new();
    let empty_c: Vec<(String, u64)> = Vec::new();
    let empty_args: Vec<u32> = Vec::new();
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
        let csym = mod_st.c_sym_for_inst(prog, def_idx);
        let fk = c_ty_kind(prog, &mut mod_st.wl.tys, fty);
        if fk == CK_AGG {
            out.push_str("    ");
            out.push_str(csym.as_str());
            out.push('(');
            out.push_str(dst_expr);
            out.push_str(");\n");
        } else if fk == CK_SCALAR {
            let suf = c_scalar_helper_suf(&mod_st.wl.tys, fty);
            out.push_str("    tl_st_");
            out.push_str(suf);
            out.push('(');
            out.push_str(dst_expr);
            out.push_str(", ");
            out.push_str(csym.as_str());
            out.push_str("());\n");
        }
    }
}

fn emit_derived_default_c(mod_st: &mut CModule, prog: &MonoProgram, inst_idx: usize, ty_id: u32) with Alloc + div {
    // Zeroed storage is variant 0, which need not be the default one; `derive` refuses enums too.
    if let MonoTy::Enum { .. } = mod_st.wl.tys.get(ty_id) {
        mod_st.record_err("C back end: derived `Default` on an enum is not supported");
    }
    mod_st.wl.tys.ensure_layout(prog, ty_id);
    let sz = mod_st.wl.tys.layouts[ty_id as usize].size;
    let tk = c_ty_kind(prog, &mut mod_st.wl.tys, ty_id);
    let mut body = String::with_capacity(200usize);
    if tk == CK_ZST {
        c_push_inst_fn(mod_st, prog, inst_idx, "");
        return;
    }
    if tk == CK_SCALAR {
        body.push_str("    return ");
        body.push_str(c_scalar_zero_lit(&mod_st.wl.tys, ty_id));
        body.push_str(";\n");
        c_push_inst_fn(mod_st, prog, inst_idx, body.as_str());
        return;
    }
    body.push_str("    memset(__ret, 0, ");
    mono_push_u32_dec(&mut body, sz);
    body.push_str("u);\n");
    let mut arr_info: Option<(u32, u64)> = Option::None;
    if let MonoTy::Array(e, n) = mod_st.wl.tys.get(ty_id) {
        arr_info = Option::Some((*e, *n));
    }
    if let Option::Some((elem_ty, count)) = arr_info {
        let esz = mod_st.wl.tys.size_of(prog, elem_ty);
        let eal = mod_st.wl.tys.align_of(prog, elem_ty);
        let stride = mono_align_up(esz, eal);
        let is_zero_prim = mod_st.wl.tys.is_int(elem_ty) || elem_ty == TY_BOOL || elem_ty == TY_CHAR || elem_ty == TY_STR;
        if count > 0u64 && esz > 0u32 && !is_zero_prim {
            body.push_str("    for (u64 _i = 0UL; _i < ");
            mono_push_u64_dec(&mut body, count);
            body.push_str("UL; _i++) {\n");
            let mut de = String::from_str("tl_ptr_add(__ret, _i * ");
            mono_push_u32_dec(&mut de, stride);
            de.push_str("UL)");
            emit_c_field_default_init(mod_st, prog, &mut body, de.as_str(), elem_ty);
            body.push_str("    }\n");
        }
        c_push_inst_fn(mod_st, prog, inst_idx, body.as_str());
        return;
    }
    let n_fields = mod_st.wl.tys.layouts[ty_id as usize].fields.len();
    for fi in 0usize..n_fields {
        let is_g = mod_st.wl.tys.layouts[ty_id as usize].fields[fi].is_ghost;
        let fty = mod_st.wl.tys.layouts[ty_id as usize].fields[fi].ty;
        let foff = mod_st.wl.tys.layouts[ty_id as usize].fields[fi].offset;
        let fsz = mod_st.wl.tys.layouts[ty_id as usize].fields[fi].size;
        if is_g || fsz == 0u32 {
            continue;
        }
        let mut de = String::from_str("tl_ptr_add(__ret, ");
        mono_push_u32_dec(&mut de, foff);
        de.push_str("UL)");
        emit_c_field_default_init(mod_st, prog, &mut body, de.as_str(), fty);
    }
    c_push_inst_fn(mod_st, prog, inst_idx, body.as_str());
}

fn emit_scalar_prim_c(
    mod_st: &mut CModule,
    prog: &MonoProgram,
    inst_idx: usize,
    ty_id: u32,
    op: &str,
    src_ty_opt: Option<u32>,
    ret_ty: u32,
) with Alloc + div {
    let mut body = String::with_capacity(128usize);
    let n_params = mod_st.wl.insts[inst_idx].param_tys.len();
    let p0_ok = n_params >= 1usize
        && c_ty_kind(prog, &mut mod_st.wl.tys, mod_st.wl.insts[inst_idx].param_tys[0usize]) == CK_SCALAR;
    let p1_ok = n_params >= 2usize
        && c_ty_kind(prog, &mut mod_st.wl.tys, mod_st.wl.insts[inst_idx].param_tys[1usize]) == CK_SCALAR;
    let rk = c_ty_kind(prog, &mut mod_st.wl.tys, ret_ty);
    let is_unary = op == "not"
        || op == "bitnot"
        || op == "neg_chk"
        || op == "wrapping_neg"
        || op == "widen"
        || op == "narrow"
        || op == "truncate"
        || op == "cast_signed"
        || op == "cast_unsigned"
        || op == "wrap_to_u8"
        || op == "wrap_to_u32"
        || op == "wrap_to_u64";
    if (is_unary && !p0_ok) || (!is_unary && (!p0_ok || !p1_ok)) || rk != CK_SCALAR {
        body.push_str("    tl_a64_trap(1UL);\n");
        if rk == CK_SCALAR {
            body.push_str("    return ");
            body.push_str(c_scalar_zero_lit(&mod_st.wl.tys, ret_ty));
            body.push_str(";\n");
        }
        c_push_inst_fn(mod_st, prog, inst_idx, body.as_str());
        return;
    }
    if op == "eq" || op == "ne" || op == "lt" || op == "le" {
        let bop = if op == "eq" {
            BinOp::Eq
        } else if op == "ne" {
            BinOp::Ne
        } else if op == "lt" {
            BinOp::Lt
        } else {
            BinOp::Le
        };
        let e = c_scalar_binop_expr(&mod_st.wl.tys, ty_id, bop, false, "p0", "p1");
        body.push_str("    return ");
        body.push_str(e.as_str());
        body.push_str(";\n");
    } else if op == "not" {
        body.push_str("    return (u8)(p0 == 0u ? 1u : 0u);\n");
    } else if op == "bitnot" {
        let suf = c_scalar_helper_suf(&mod_st.wl.tys, ty_id);
        body.push_str("    return tl_bnot_");
        body.push_str(suf);
        body.push_str("(p0);\n");
    } else if op == "neg_chk" || op == "wrapping_neg" {
        let suf = c_scalar_helper_suf(&mod_st.wl.tys, ty_id);
        body.push_str(if op == "neg_chk" { "    return tl_neg_" } else { "    return tl_wneg_" });
        body.push_str(suf);
        body.push_str("(p0);\n");
    } else if op == "bitand" || op == "bitor" || op == "bitxor"
        || op == "add_chk" || op == "wrapping_add"
        || op == "sub_chk" || op == "wrapping_sub"
        || op == "mul_chk" || op == "wrapping_mul"
        || op == "div_chk" || op == "wrapping_div"
        || op == "rem_chk" || op == "wrapping_rem"
        || op == "shl_chk" || op == "wrapping_shl"
        || op == "shr_chk" || op == "wrapping_shr"
    {
        let bop = if op == "bitand" {
            BinOp::BitAnd
        } else if op == "bitor" {
            BinOp::BitOr
        } else if op == "bitxor" {
            BinOp::BitXor
        } else if op == "add_chk" || op == "wrapping_add" {
            BinOp::Add
        } else if op == "sub_chk" || op == "wrapping_sub" {
            BinOp::Sub
        } else if op == "mul_chk" || op == "wrapping_mul" {
            BinOp::Mul
        } else if op == "div_chk" || op == "wrapping_div" {
            BinOp::Div
        } else if op == "rem_chk" || op == "wrapping_rem" {
            BinOp::Rem
        } else if op == "shl_chk" || op == "wrapping_shl" {
            BinOp::Shl
        } else {
            BinOp::Shr
        };
        let e = c_scalar_binop_expr(&mod_st.wl.tys, ty_id, bop, op.starts_with("wrapping_"), "p0", "p1");
        body.push_str("    return ");
        body.push_str(e.as_str());
        body.push_str(";\n");
    } else if op == "widen"
        || op == "narrow"
        || op == "truncate"
        || op == "cast_signed"
        || op == "cast_unsigned"
        || op == "wrap_to_u8"
        || op == "wrap_to_u32"
        || op == "wrap_to_u64"
    {
        let src_ty = match src_ty_opt { Option::Some(t) => t, Option::None => ty_id };
        if op == "narrow" {
            let fails = c_narrow_fails(&mod_st.wl.tys, src_ty, ret_ty);
            if !fails.is_empty() {
                body.push_str("    if (");
                body.push_str(fails.as_str());
                body.push_str(") tl_a64_trap(7UL);\n");
            }
        }
        let e = c_scalar_cast_expr(&mod_st.wl.tys, src_ty, ret_ty, "p0");
        body.push_str("    return ");
        body.push_str(e.as_str());
        body.push_str(";\n");
    } else {
        body.push_str("    tl_a64_trap(1UL);\n");
        if c_ty_kind(prog, &mut mod_st.wl.tys, ret_ty) == CK_SCALAR {
            body.push_str("    return ");
            body.push_str(c_scalar_zero_lit(&mod_st.wl.tys, ret_ty));
            body.push_str(";\n");
        }
    }
    c_push_inst_fn(mod_st, prog, inst_idx, body.as_str());
}

fn emit_ptr_load_c(mod_st: &mut CModule, prog: &MonoProgram, inst_idx: usize, elem_ty: u32) with Alloc + div {
    let ek = c_ty_kind(prog, &mut mod_st.wl.tys, elem_ty);
    let sz = mod_st.wl.tys.size_of(prog, elem_ty);
    let mut body = String::with_capacity(64usize);
    if ek == CK_ZST {
        body.push_str("    (void)p0;\n");
    } else if ek == CK_SCALAR {
        let suf = c_scalar_helper_suf(&mod_st.wl.tys, elem_ty);
        body.push_str("    return tl_ld_");
        body.push_str(suf);
        body.push_str("(p0);\n");
    } else {
        body.push_str("    tl_memcpy(__ret, p0, ");
        mono_push_u32_dec(&mut body, sz);
        body.push_str("u);\n");
    }
    c_push_inst_fn(mod_st, prog, inst_idx, body.as_str());
}

fn emit_ptr_store_c(mod_st: &mut CModule, prog: &MonoProgram, inst_idx: usize, elem_ty: u32) with Alloc + div {
    let ek = c_ty_kind(prog, &mut mod_st.wl.tys, elem_ty);
    let sz = mod_st.wl.tys.size_of(prog, elem_ty);
    let mut body = String::with_capacity(64usize);
    if ek == CK_ZST {
        body.push_str("    (void)p0;\n");
    } else if ek == CK_SCALAR {
        let suf = c_scalar_helper_suf(&mod_st.wl.tys, elem_ty);
        body.push_str("    tl_st_");
        body.push_str(suf);
        body.push_str("(p0, p1);\n");
    } else {
        body.push_str("    tl_memmove(p0, p1, ");
        mono_push_u32_dec(&mut body, sz);
        body.push_str("u);\n");
    }
    c_push_inst_fn(mod_st, prog, inst_idx, body.as_str());
}

fn emit_mem_replace_c(mod_st: &mut CModule, prog: &MonoProgram, inst_idx: usize, elem_ty: u32) with Alloc + div {
    let ek = c_ty_kind(prog, &mut mod_st.wl.tys, elem_ty);
    let sz = mod_st.wl.tys.size_of(prog, elem_ty);
    let mut body = String::with_capacity(160usize);
    if ek == CK_ZST {
        body.push_str("    (void)p0;\n");
    } else if ek == CK_SCALAR {
        let cty = c_scalar_type_name(&mod_st.wl.tys, elem_ty);
        let suf = c_scalar_helper_suf(&mod_st.wl.tys, elem_ty);
        body.push_str("    ");
        body.push_str(cty);
        body.push_str(" _old = tl_ld_");
        body.push_str(suf);
        body.push_str("(p0);\n    tl_st_");
        body.push_str(suf);
        body.push_str("(p0, p1);\n    return _old;\n");
    } else {
        let words = (sz + 7u32) / 8u32;
        body.push_str("    u64 _tmp[");
        mono_push_u32_dec(&mut body, if words == 0u32 { 1u32 } else { words });
        body.push_str("];\n    tl_memcpy(_tmp, p0, ");
        mono_push_u32_dec(&mut body, sz);
        body.push_str("u);\n    tl_memmove(p0, p1, ");
        mono_push_u32_dec(&mut body, sz);
        body.push_str("u);\n    tl_memcpy(__ret, _tmp, ");
        mono_push_u32_dec(&mut body, sz);
        body.push_str("u);\n");
    }
    c_push_inst_fn(mod_st, prog, inst_idx, body.as_str());
}

fn emit_mem_swap_c(mod_st: &mut CModule, prog: &MonoProgram, inst_idx: usize, elem_ty: u32) with Alloc + div {
    let sz = mod_st.wl.tys.size_of(prog, elem_ty);
    let mut body = String::with_capacity(160usize);
    if sz == 0u32 {
        body.push_str("    (void)p0; (void)p1;\n");
    } else {
        let words = (sz + 7u32) / 8u32;
        body.push_str("    u64 _tmp[");
        mono_push_u32_dec(&mut body, if words == 0u32 { 1u32 } else { words });
        body.push_str("];\n    tl_memcpy(_tmp, p0, ");
        mono_push_u32_dec(&mut body, sz);
        body.push_str("u);\n    tl_memmove(p0, p1, ");
        mono_push_u32_dec(&mut body, sz);
        body.push_str("u);\n    tl_memcpy(p1, _tmp, ");
        mono_push_u32_dec(&mut body, sz);
        body.push_str("u);\n");
    }
    c_push_inst_fn(mod_st, prog, inst_idx, body.as_str());
}

fn emit_array_splat_c(
    mod_st: &mut CModule,
    prog: &MonoProgram,
    inst_idx: usize,
    elem_ty: u32,
    count: u64,
    ret_ty: u32,
) with Alloc + div {
    let total_sz = mod_st.wl.tys.size_of(prog, ret_ty);
    let esz = mod_st.wl.tys.size_of(prog, elem_ty);
    let eal = mod_st.wl.tys.align_of(prog, elem_ty);
    let stride = mono_align_up(esz, eal);
    let ek = c_ty_kind(prog, &mut mod_st.wl.tys, elem_ty);
    let mut body = String::with_capacity(160usize);
    if total_sz == 0u32 || count == 0u64 || esz == 0u32 {
        if ek != CK_ZST {
            body.push_str("    (void)p0;\n");
        }
        c_push_inst_fn(mod_st, prog, inst_idx, body.as_str());
        return;
    }
    if ek == CK_SCALAR && esz == 1u32 {
        body.push_str("    memset(__ret, (int)(u8)p0, ");
        mono_push_u64_dec(&mut body, count);
        body.push_str("u);\n");
    } else {
        body.push_str("    for (u64 _i = 0UL; _i < ");
        mono_push_u64_dec(&mut body, count);
        body.push_str("UL; _i++) {\n");
        if ek == CK_SCALAR {
            let suf = c_scalar_helper_suf(&mod_st.wl.tys, elem_ty);
            body.push_str("        tl_st_");
            body.push_str(suf);
            body.push_str("(tl_ptr_add(__ret, _i * ");
            mono_push_u32_dec(&mut body, stride);
            body.push_str("UL), p0);\n");
        } else {
            body.push_str("        tl_memcpy(tl_ptr_add(__ret, _i * ");
            mono_push_u32_dec(&mut body, stride);
            body.push_str("UL), p0, ");
            mono_push_u32_dec(&mut body, esz);
            body.push_str("u);\n");
        }
        body.push_str("    }\n");
    }
    c_push_inst_fn(mod_st, prog, inst_idx, body.as_str());
}

fn emit_option_take_or_replace_c(
    mod_st: &mut CModule,
    prog: &MonoProgram,
    inst_idx: usize,
    opt_ty: u32,
    is_replace: bool,
) with Alloc + div {
    mod_st.wl.tys.ensure_layout(prog, opt_ty);
    let sz = mod_st.wl.tys.layouts[opt_ty as usize].size;
    let mut none_discr: u64 = 0u64;
    let mut some_discr: u64 = 1u64;
    let mut some_off: u32 = 4u32;
    let mut some_ty: u32 = TY_UNIT;
    let mut some_sz: u32 = 0u32;
    for vi in 0usize..mod_st.wl.tys.layouts[opt_ty as usize].variants.len() {
        let vl = &mod_st.wl.tys.layouts[opt_ty as usize].variants[vi];
        if vl.name.as_str() == "None" {
            none_discr = vl.discr;
        } else if vl.name.as_str() == "Some" {
            some_discr = vl.discr;
            some_off = vl.payload_off;
            if vl.fields.len() > 0usize {
                some_off = vl.fields[0usize].offset;
                some_ty = vl.fields[0usize].ty;
                some_sz = vl.fields[0usize].size;
            }
        }
    }
    let words = (sz + 7u32) / 8u32;
    let mut body = String::with_capacity(256usize);
    body.push_str("    u64 _old[");
    mono_push_u32_dec(&mut body, if words == 0u32 { 1u32 } else { words });
    body.push_str("];\n    tl_memcpy(_old, p0, ");
    mono_push_u32_dec(&mut body, sz);
    body.push_str("u);\n    memset(p0, 0, ");
    mono_push_u32_dec(&mut body, sz);
    body.push_str("u);\n");
    if !is_replace {
        body.push_str("    tl_st_u32(p0, ");
        mono_push_u64_dec(&mut body, none_discr);
        body.push_str("u);\n");
    } else {
        body.push_str("    tl_st_u32(p0, ");
        mono_push_u64_dec(&mut body, some_discr);
        body.push_str("u);\n");
        let sk = c_ty_kind(prog, &mut mod_st.wl.tys, some_ty);
        if sk == CK_SCALAR {
            let suf = c_scalar_helper_suf(&mod_st.wl.tys, some_ty);
            body.push_str("    tl_st_");
            body.push_str(suf);
            body.push_str("(tl_ptr_add(p0, ");
            mono_push_u32_dec(&mut body, some_off);
            body.push_str("UL), p1);\n");
        } else if sk == CK_AGG && some_sz > 0u32 {
            body.push_str("    tl_memmove(tl_ptr_add(p0, ");
            mono_push_u32_dec(&mut body, some_off);
            body.push_str("UL), p1, ");
            mono_push_u32_dec(&mut body, some_sz);
            body.push_str("u);\n");
        }
    }
    body.push_str("    tl_memcpy(__ret, _old, ");
    mono_push_u32_dec(&mut body, sz);
    body.push_str("u);\n");
    c_push_inst_fn(mod_st, prog, inst_idx, body.as_str());
}

/// Attempts to lower a `MonoFnInst` as a derived method, syscall, FFI, `#[ext_op]`, `#[prim]`,
/// or `lang/*` / `std/ptr` intrinsic. Returns `true` if emitted.
fn try_lower_special_fn_c(
    mod_st: &mut CModule,
    prog: &MonoProgram,
    inst_idx: usize,
) -> bool with Alloc + div {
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
        emit_derived_eq_c(mod_st, prog, inst_idx, st);
        return true;
    }
    if is_d_copy || is_d_clone {
        let st = match self_ty_opt { Option::Some(t) => t, Option::None => TY_UNIT };
        emit_derived_clone_c(mod_st, prog, inst_idx, st, is_d_copy);
        return true;
    }
    if is_d_hash {
        let st = match self_ty_opt { Option::Some(t) => t, Option::None => TY_UNIT };
        emit_derived_hash_c(mod_st, prog, inst_idx, st);
        return true;
    }
    if is_d_ord {
        let st = match self_ty_opt { Option::Some(t) => t, Option::None => TY_UNIT };
        emit_derived_ord_c(mod_st, prog, inst_idx, st);
        return true;
    }
    if is_d_default {
        let st = match self_ty_opt { Option::Some(t) => t, Option::None => TY_UNIT };
        emit_derived_default_c(mod_st, prog, inst_idx, st);
        return true;
    }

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
        let mut body = String::with_capacity(128usize);
        if sc == "write" {
            body.push_str("    return (i64)tl_a64_sys_write(p0, tl_ld_ptr(p1), (tl_usize)tl_ld_u64(p1 + 8));\n");
        } else if sc == "read" {
            body.push_str("    return (i64)tl_a64_sys_read(p0, tl_ld_ptr(p1), (tl_usize)tl_ld_u64(p1 + 8));\n");
        } else if sc == "close" {
            body.push_str("    return tl_a64_sys_close(p0);\n");
        } else if sc == "openat" {
            body.push_str("    return tl_a64_sys_openat(p0, p1, p2, p3);\n");
        } else if sc == "open" {
            body.push_str("    return tl_a64_sys_open(p0, p1, p2);\n");
        } else if sc == "fstat" {
            body.push_str("    return tl_a64_sys_fstat(p0, p1);\n");
        } else if sc == "clock_gettime" {
            body.push_str("    return tl_a64_sys_clock_gettime(p0, (void *)p1);\n");
        } else if sc == "getrlimit" {
            body.push_str("    return tl_a64_sys_getrlimit(p0, (void *)p1);\n");
        } else if sc == "getrandom" {
            body.push_str("    return (i64)tl_a64_sys_getrandom(tl_ld_ptr(p0), (tl_usize)tl_ld_u64(p0 + 8), p1);\n");
        } else if sc == "mmap" {
            body.push_str("    return (u64)(tl_usize)tl_a64_sys_mmap((void *)(tl_usize)p0, (tl_usize)p1, (u32)p2, (u32)p3, (i32)p4, (i64)p5);\n");
        } else if sc == "munmap" {
            body.push_str("    return (u64)(i64)tl_a64_sys_munmap((void *)(tl_usize)p0, (tl_usize)p1);\n");
        } else if sc == "exit" || sc == "exit_group" {
            body.push_str("    tl_a64_sys_exit(p0);\n");
        } else {
            return false;
        }
        c_push_inst_fn(mod_st, prog, inst_idx, body.as_str());
        return true;
    }

    // 2. `#[ffi("...")]` (bodiless foreign functions)
    if !ffi_tag.is_empty() && !has_body {
        let ff = ffi_tag.as_str();
        let mut body = String::with_capacity(128usize);
        if ff == "__tl_rt_mkdirat" {
            body.push_str("    return tl_a64_rt_mkdirat(p0, p1, p2);\n");
        } else if ff == "__tl_rt_unlinkat" {
            body.push_str("    return tl_a64_rt_unlinkat(p0, p1, p2);\n");
        } else if ff == "__tl_rt_renameat" {
            body.push_str("    return tl_a64_rt_renameat(p0, p1, p2, p3);\n");
        } else if ff == "__tl_rt_readdir" {
            body.push_str("    return (i64)tl_a64_rt_readdir(p0, tl_ld_ptr(p1), (tl_usize)tl_ld_u64(p1 + 8));\n");
        } else if ff == "__tl_rt_getcwd" {
            body.push_str("    return (i64)tl_a64_rt_getcwd(tl_ld_ptr(p0), (tl_usize)tl_ld_u64(p0 + 8));\n");
        } else if ff == "__tl_rt_current_exe" {
            body.push_str("    return (i64)tl_a64_rt_current_exe(tl_ld_ptr(p0), (tl_usize)tl_ld_u64(p0 + 8));\n");
        } else if ff == "__tl_rt_argv" {
            body.push_str("    tl_slice_argv _r = tl_a64_rt_argv();\n");
            body.push_str("    tl_st_ptr(__ret, (u8 *)(tl_usize)_r.ptr);\n");
            body.push_str("    tl_st_u64(__ret + 8, (u64)_r.len);\n");
        } else if ff == "__tl_rt_envp" {
            body.push_str("    tl_slice_envp _r = tl_a64_rt_envp();\n");
            body.push_str("    tl_st_ptr(__ret, (u8 *)(tl_usize)_r.ptr);\n");
            body.push_str("    tl_st_u64(__ret + 8, (u64)_r.len);\n");
        } else if ff == "__tl_rt_exec" {
            body.push_str("    return tl_a64_rt_exec(p0, (tl_usize)p1);\n");
        } else {
            // Generic external C symbol forwarder
            let mut ptys: Vec<u32> = Vec::with_capacity(mod_st.wl.insts[inst_idx].param_tys.len());
            for i in 0usize..mod_st.wl.insts[inst_idx].param_tys.len() {
                ptys.push(mod_st.wl.insts[inst_idx].param_tys[i]);
            }
            let ffk = String::from_str(ff);
            if !mod_st.extra_extern_map.contains_key(&ffk) {
                let mut decl = String::from_str("extern ");
                emit_c_fn_header(&mut decl, prog, &mut mod_st.wl.tys, false, ff, ptys.as_slice(), ret_ty);
                decl.push_str(";\n");
                mod_st.extra_externs.push((ffk.clone(), decl));
                let _ = mod_st.extra_extern_map.insert(ffk, true);
            }
            let rk = c_ty_kind(prog, &mut mod_st.wl.tys, ret_ty);
            body.push_str("    ");
            if rk == CK_SCALAR {
                body.push_str("return ");
            }
            body.push_str(ff);
            body.push('(');
            let mut na: usize = 0usize;
            if rk == CK_AGG {
                body.push_str("__ret");
                na += 1usize;
            }
            for i in 0usize..ptys.len() {
                if c_ty_kind(prog, &mut mod_st.wl.tys, ptys[i]) == CK_ZST {
                    continue;
                }
                if na > 0usize {
                    body.push_str(", ");
                }
                body.push('p');
                mono_push_u64_dec(&mut body, i as u64);
                na += 1usize;
            }
            body.push_str(");\n");
        }
        c_push_inst_fn(mod_st, prog, inst_idx, body.as_str());
        return true;
    }

    // 3. `#[ext_op(...)]`
    if !extra_attrs.ext_op.is_empty() {
        let eo = extra_attrs.ext_op.as_str();
        let t_arg = lookup_ty_subst(&mod_st.wl.insts[inst_idx].ty_subst, "T");
        let n_arg = lookup_const_subst(&mod_st.wl.insts[inst_idx].const_subst, "N");
        if eo == "size_of_def" {
            let t = match t_arg { Option::Some(x) => x, Option::None => TY_UNIT };
            let sz = mod_st.wl.tys.size_of(prog, t);
            let mut body = String::from_str("    return ");
            mono_push_u32_dec(&mut body, sz);
            body.push_str("UL;\n");
            c_push_inst_fn(mod_st, prog, inst_idx, body.as_str());
            return true;
        }
        if eo == "align_of_def" {
            let t = match t_arg { Option::Some(x) => x, Option::None => TY_UNIT };
            let al = mod_st.wl.tys.align_of(prog, t);
            let mut body = String::from_str("    return ");
            mono_push_u32_dec(&mut body, al);
            body.push_str("UL;\n");
            c_push_inst_fn(mod_st, prog, inst_idx, body.as_str());
            return true;
        }
        if eo == "needs_drop_def" {
            c_push_inst_fn(mod_st, prog, inst_idx, "    return 0u;\n");
            return true;
        }
        if eo == "mem_swap_def" {
            let t = match t_arg { Option::Some(x) => x, Option::None => TY_UNIT };
            emit_mem_swap_c(mod_st, prog, inst_idx, t);
            return true;
        }
        if eo == "mem_replace_def" {
            let t = match t_arg { Option::Some(x) => x, Option::None => TY_UNIT };
            emit_mem_replace_c(mod_st, prog, inst_idx, t);
            return true;
        }
        if eo == "ptr_as_ref_at_def" {
            let t = match t_arg { Option::Some(x) => x, Option::None => TY_U8 };
            let esz = mod_st.wl.tys.size_of(prog, t);
            let mut body = String::from_str("    return tl_ptr_add(p0, p1 * ");
            mono_push_u32_dec(&mut body, esz);
            body.push_str("UL);\n");
            c_push_inst_fn(mod_st, prog, inst_idx, body.as_str());
            return true;
        }
        if eo == "ptr_sub_def" {
            let t = match t_arg { Option::Some(x) => x, Option::None => TY_U8 };
            let esz = mod_st.wl.tys.size_of(prog, t);
            let mut body = String::from_str("    return tl_ptr_sub(p0, p1 * ");
            mono_push_u32_dec(&mut body, esz);
            body.push_str("UL);\n");
            c_push_inst_fn(mod_st, prog, inst_idx, body.as_str());
            return true;
        }
        if eo == "str_as_ptr_def" {
            c_push_inst_fn(mod_st, prog, inst_idx, "    return tl_ld_ptr(p0);\n");
            return true;
        }
        if eo == "from_utf8_proved_def" {
            c_push_inst_fn(mod_st, prog, inst_idx, "    tl_memcpy(__ret, p0, 16u);\n");
            return true;
        }
        if eo == "array_from_ref_def" {
            c_push_inst_fn(mod_st, prog, inst_idx, "    return p0;\n");
            return true;
        }
        if eo == "clz64_def" {
            c_push_inst_fn(mod_st, prog, inst_idx, "    return tl_clz64(p0);\n");
            return true;
        }
        if eo == "rbit64_def" {
            c_push_inst_fn(mod_st, prog, inst_idx, "    return tl_rbit64(p0);\n");
            return true;
        }
        if eo == "popcnt64_def" {
            c_push_inst_fn(mod_st, prog, inst_idx, "    return tl_popcnt64(p0);\n");
            return true;
        }
        if eo == "slice_split_at_mut_def" {
            // (xs: &mut [T] in p0, mid: usize in p1, f: fat in p2) -> R
            let t = match t_arg { Option::Some(x) => x, Option::None => TY_U8 };
            let esz = mod_st.wl.tys.size_of(prog, t);
            let msl_ty = mod_st.wl.tys.intern(MonoTy::MutSlice(t));
            let env_ty = mod_st.env_ptr_ty;
            let mut body = String::with_capacity(256usize);
            body.push_str("    u8 *_bp = tl_ld_ptr(p0); u64 _bl = tl_ld_u64(p0 + 8);\n");
            body.push_str("    u64 _sl0[2], _sl1[2];\n");
            body.push_str("    tl_st_ptr((u8 *)_sl0, _bp); tl_st_u64((u8 *)_sl0 + 8, p1);\n");
            body.push_str("    tl_st_ptr((u8 *)_sl1, tl_ptr_add(_bp, p1 * ");
            mono_push_u32_dec(&mut body, esz);
            body.push_str("UL)); tl_st_u64((u8 *)_sl1 + 8, _bl - p1);\n");
            let u_tys: [u32; 2] = [msl_ty, msl_ty];
            let mut u_ex: Vec<String> = Vec::with_capacity(2usize);
            u_ex.push(String::from_str("(const u8 *)_sl0"));
            u_ex.push(String::from_str("(const u8 *)_sl1"));
            emit_return_fat_closure_call_c(
                &mut body,
                prog,
                &mut mod_st.wl.tys,
                env_ty,
                "p2",
                u_tys.as_slice(),
                &u_ex,
                ret_ty,
            );
            c_push_inst_fn(mod_st, prog, inst_idx, body.as_str());
            return true;
        }
        if eo == "array_update_slice_def" {
            // (xs: &mut [T; N] in p0, f: fat in p1) -> R
            let t = match t_arg { Option::Some(x) => x, Option::None => TY_U8 };
            let n = match n_arg { Option::Some(v) => v, Option::None => 0u64 };
            let msl_ty = mod_st.wl.tys.intern(MonoTy::MutSlice(t));
            let env_ty = mod_st.env_ptr_ty;
            let mut body = String::with_capacity(200usize);
            body.push_str("    u64 _sl[2];\n");
            body.push_str("    tl_st_ptr((u8 *)_sl, p0); tl_st_u64((u8 *)_sl + 8, ");
            mono_push_u64_dec(&mut body, n);
            body.push_str("UL);\n");
            let u_tys: [u32; 1] = [msl_ty];
            let mut u_ex: Vec<String> = Vec::with_capacity(1usize);
            u_ex.push(String::from_str("(const u8 *)_sl"));
            emit_return_fat_closure_call_c(
                &mut body,
                prog,
                &mut mod_st.wl.tys,
                env_ty,
                "p1",
                u_tys.as_slice(),
                &u_ex,
                ret_ty,
            );
            c_push_inst_fn(mod_st, prog, inst_idx, body.as_str());
            return true;
        }
    }

    // 4. `#[prim("...")]`
    if !prim_tag.is_empty() {
        let p = prim_tag.as_str();
        if p == "trap" || p == "unreachable" {
            c_push_inst_fn(mod_st, prog, inst_idx, "    tl_a64_trap(0UL);\n");
            return true;
        }
        if p == "select" {
            let rk = c_ty_kind(prog, &mut mod_st.wl.tys, ret_ty);
            let sz = mod_st.wl.tys.size_of(prog, ret_ty);
            let n_params = mod_st.wl.insts[inst_idx].param_tys.len();
            let p0_ok = n_params >= 1usize
                && c_ty_kind(prog, &mut mod_st.wl.tys, mod_st.wl.insts[inst_idx].param_tys[0usize]) == CK_SCALAR;
            let p1_ok = n_params >= 2usize
                && c_ty_kind(prog, &mut mod_st.wl.tys, mod_st.wl.insts[inst_idx].param_tys[1usize]) != CK_ZST;
            let p2_ok = n_params >= 3usize
                && c_ty_kind(prog, &mut mod_st.wl.tys, mod_st.wl.insts[inst_idx].param_tys[2usize]) != CK_ZST;
            let mut body = String::with_capacity(64usize);
            if rk == CK_ZST {
                if p0_ok {
                    body.push_str("    (void)p0;\n");
                }
            } else if !p0_ok || !p1_ok || !p2_ok {
                body.push_str("    tl_a64_trap(1UL);\n");
                if rk == CK_SCALAR {
                    body.push_str("    return ");
                    body.push_str(c_scalar_zero_lit(&mod_st.wl.tys, ret_ty));
                    body.push_str(";\n");
                }
            } else if rk == CK_SCALAR {
                body.push_str("    return p0 != 0u ? p1 : p2;\n");
            } else {
                body.push_str("    tl_memcpy(__ret, p0 != 0u ? p1 : p2, ");
                mono_push_u32_dec(&mut body, sz);
                body.push_str("u);\n");
            }
            c_push_inst_fn(mod_st, prog, inst_idx, body.as_str());
            return true;
        }

        let (ty_p, op) = parse_prim_split(p);
        if let Option::Some(sty) = prim_prefix_to_ty(ty_p.as_str()) {
            let p0_opt: Option<u32> = if mod_st.wl.insts[inst_idx].param_tys.len() > 0usize {
                Option::Some(mod_st.wl.insts[inst_idx].param_tys[0usize])
            } else {
                Option::None
            };
            emit_scalar_prim_c(mod_st, prog, inst_idx, sty, op.as_str(), p0_opt, ret_ty);
            return true;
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
                c_push_inst_fn(mod_st, prog, inst_idx, "    return (u64)(tl_usize)p0;\n");
                return true;
            }
            if op.as_str() == "add" {
                let mut body = String::from_str("    return tl_ptr_add(p0, p1 * ");
                mono_push_u32_dec(&mut body, esz);
                body.push_str("UL);\n");
                c_push_inst_fn(mod_st, prog, inst_idx, body.as_str());
                return true;
            }
            if op.as_str() == "load" {
                emit_ptr_load_c(mod_st, prog, inst_idx, elem_ty);
                return true;
            }
            if op.as_str() == "store" {
                emit_ptr_store_c(mod_st, prog, inst_idx, elem_ty);
                return true;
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
            if op.as_str() == "len" {
                c_push_inst_fn(mod_st, prog, inst_idx, "    return tl_ld_u64(p0 + 8);\n");
                return true;
            }
            if op.as_str() == "index_chk" || op.as_str() == "get_unchecked" {
                let mut body = String::from_str("    tl_bounds(p1, tl_ld_u64(p0 + 8));\n    return tl_ptr_add(tl_ld_ptr(p0), p1 * ");
                mono_push_u32_dec(&mut body, esz);
                body.push_str("UL);\n");
                c_push_inst_fn(mod_st, prog, inst_idx, body.as_str());
                return true;
            }
            if op.as_str() == "update_chk" || op.as_str() == "update_unchecked" {
                let ek = c_ty_kind(prog, &mut mod_st.wl.tys, elem_ty);
                let mut body = String::with_capacity(128usize);
                body.push_str("    tl_bounds(p1, tl_ld_u64(p0 + 8));\n");
                if ek == CK_SCALAR {
                    let suf = c_scalar_helper_suf(&mod_st.wl.tys, elem_ty);
                    body.push_str("    tl_st_");
                    body.push_str(suf);
                    body.push_str("(tl_ptr_add(tl_ld_ptr(p0), p1 * ");
                    mono_push_u32_dec(&mut body, esz);
                    body.push_str("UL), p2);\n");
                } else if ek != CK_ZST {
                    body.push_str("    tl_memmove(tl_ptr_add(tl_ld_ptr(p0), p1 * ");
                    mono_push_u32_dec(&mut body, esz);
                    body.push_str("UL), p2, ");
                    mono_push_u32_dec(&mut body, esz);
                    body.push_str("u);\n");
                }
                c_push_inst_fn(mod_st, prog, inst_idx, body.as_str());
                return true;
            }
            if op.as_str() == "sub_slice_chk" || op.as_str() == "sub_slice_unchecked" {
                let mut body = String::with_capacity(128usize);
                body.push_str("    tl_bounds_range(p1, p2, tl_ld_u64(p0 + 8));\n    tl_st_ptr(__ret, tl_ptr_add(tl_ld_ptr(p0), p1 * ");
                mono_push_u32_dec(&mut body, esz);
                body.push_str("UL));\n    tl_st_u64(__ret + 8, p2 - p1);\n");
                c_push_inst_fn(mod_st, prog, inst_idx, body.as_str());
                return true;
            }
        }
        if ty_p.as_str() == "str" {
            if op.as_str() == "len" {
                c_push_inst_fn(mod_st, prog, inst_idx, "    return tl_ld_u64(p0 + 8);\n");
                return true;
            }
            if op.as_str() == "as_bytes" {
                c_push_inst_fn(mod_st, prog, inst_idx, "    tl_memcpy(__ret, p0, 16u);\n");
                return true;
            }
            if op.as_str() == "sub_slice_chk" {
                c_push_inst_fn(
                    mod_st,
                    prog,
                    inst_idx,
                    "    tl_bounds_range(p1, p2, tl_ld_u64(p0 + 8));\n    tl_st_ptr(__ret, tl_ptr_add(tl_ld_ptr(p0), p1));\n    tl_st_u64(__ret + 8, p2 - p1);\n",
                );
                return true;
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
                let mut body = String::from_str("    (void)p0; return ");
                mono_push_u64_dec(&mut body, count);
                body.push_str("UL;\n");
                c_push_inst_fn(mod_st, prog, inst_idx, body.as_str());
                return true;
            }
            if op.as_str() == "index_chk" {
                let mut body = String::from_str("    tl_bounds(p1, ");
                mono_push_u64_dec(&mut body, count);
                body.push_str("UL);\n    return tl_ptr_add(p0, p1 * ");
                mono_push_u32_dec(&mut body, esz);
                body.push_str("UL);\n");
                c_push_inst_fn(mod_st, prog, inst_idx, body.as_str());
                return true;
            }
            if op.as_str() == "splat" {
                emit_array_splat_c(mod_st, prog, inst_idx, elem_ty, count, ret_ty);
                return true;
            }
        }
        if ty_p.as_str() == "tok" {
            let n_params = mod_st.wl.insts[inst_idx].param_tys.len();
            if op.as_str() == "slice_of" {
                if n_params == 2usize {
                    c_push_inst_fn(
                        mod_st,
                        prog,
                        inst_idx,
                        "    tl_st_ptr(__ret, p0);\n    tl_st_u64(__ret + 8, p1);\n",
                    );
                    return true;
                }
                if n_params == 3usize {
                    // with_mut_slice_raw(ptr: p0, len: p1, f: p2) -> R
                    let t = match lookup_ty_subst(&mod_st.wl.insts[inst_idx].ty_subst, "T") {
                        Option::Some(e) => e,
                        Option::None => TY_U8,
                    };
                    let msl_ty = mod_st.wl.tys.intern(MonoTy::MutSlice(t));
                    let env_ty = mod_st.env_ptr_ty;
                    let mut body = String::with_capacity(200usize);
                    body.push_str("    u64 _sl[2];\n");
                    body.push_str("    tl_st_ptr((u8 *)_sl, p0); tl_st_u64((u8 *)_sl + 8, p1);\n");
                    let u_tys: [u32; 1] = [msl_ty];
                    let mut u_ex: Vec<String> = Vec::with_capacity(1usize);
                    u_ex.push(String::from_str("(const u8 *)_sl"));
                    emit_return_fat_closure_call_c(
                        &mut body,
                        prog,
                        &mut mod_st.wl.tys,
                        env_ty,
                        "p2",
                        u_tys.as_slice(),
                        &u_ex,
                        ret_ty,
                    );
                    c_push_inst_fn(mod_st, prog, inst_idx, body.as_str());
                    return true;
                }
            }
            c_push_inst_fn(mod_st, prog, inst_idx, "");
            return true;
        }
    }

    // 5. Special `lang/*` and `std/ptr` intrinsics
    if mod_path.as_str() == "lang::trap" && fn_name.as_str() == "todo" {
        c_push_inst_fn(mod_st, prog, inst_idx, "    tl_a64_trap(2UL);\n");
        return true;
    }
    if mod_path.as_str() == "lang::ptr" {
        if fn_name.as_str() == "null" || fn_name.as_str() == "null_mut" {
            c_push_inst_fn(mod_st, prog, inst_idx, "    return (u8 *)0;\n");
            return true;
        }
        if fn_name.as_str() == "dangling" || fn_name.as_str() == "dangling_mut" {
            let t = match lookup_ty_subst(&mod_st.wl.insts[inst_idx].ty_subst, "T") {
                Option::Some(x) => x,
                Option::None => TY_U8,
            };
            let al = mod_st.wl.tys.align_of(prog, t);
            let mut body = String::from_str("    return (u8 *)(tl_usize)");
            mono_push_u64_dec(&mut body, if al == 0u32 { 1u64 } else { al as u64 });
            body.push_str("UL;\n");
            c_push_inst_fn(mod_st, prog, inst_idx, body.as_str());
            return true;
        }
        if fn_name.as_str() == "cast"
            || fn_name.as_str() == "cast_mut"
            || fn_name.as_str() == "cast_const"
            || fn_name.as_str() == "as_ref"
        {
            c_push_inst_fn(mod_st, prog, inst_idx, "    return p0;\n");
            return true;
        }
        if fn_name.as_str() == "write" {
            let elem_ty = match self_ty_opt {
                Option::Some(st) => match mod_st.wl.tys.deref_inner(st) {
                    Option::Some(e) => e,
                    Option::None => TY_U8,
                },
                Option::None => TY_U8,
            };
            emit_ptr_store_c(mod_st, prog, inst_idx, elem_ty);
            return true;
        }
        if fn_name.as_str() == "with_mut" {
            // (self: *mut T in p0, f: fat in p1) -> R
            let env_ty = mod_st.env_ptr_ty;
            let mut body = String::with_capacity(160usize);
            let u_tys: [u32; 1] = [env_ty];
            let mut u_ex: Vec<String> = Vec::with_capacity(1usize);
            u_ex.push(String::from_str("p0"));
            emit_return_fat_closure_call_c(
                &mut body,
                prog,
                &mut mod_st.wl.tys,
                env_ty,
                "p1",
                u_tys.as_slice(),
                &u_ex,
                ret_ty,
            );
            c_push_inst_fn(mod_st, prog, inst_idx, body.as_str());
            return true;
        }
    }
    if mod_path.as_str() == "std::ptr"
        && (fn_name.as_str() == "move_nonoverlapping" || fn_name.as_str() == "copy_nonoverlapping")
    {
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
        let mut body = String::with_capacity(128usize);
        if esz == 0u32 {
            body.push_str("    (void)p0; (void)p1; (void)p2;\n");
        } else {
            body.push_str("    if (p2 > 0UL) tl_memmove(p1, p0, (tl_usize)(p2 * ");
            mono_push_u32_dec(&mut body, esz);
            body.push_str("UL));\n");
        }
        c_push_inst_fn(mod_st, prog, inst_idx, body.as_str());
        return true;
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
            emit_array_splat_c(mod_st, prog, inst_idx, elem_ty, count, ret_ty);
            return true;
        }
        if fn_name.as_str() == "copy" {
            emit_ptr_load_c(mod_st, prog, inst_idx, ret_ty);
            return true;
        }
        if fn_name.as_str() == "as_slice" {
            let mut body = String::from_str("    tl_st_ptr(__ret, p0);\n    tl_st_u64(__ret + 8, ");
            mono_push_u64_dec(&mut body, count);
            body.push_str("UL);\n");
            c_push_inst_fn(mod_st, prog, inst_idx, body.as_str());
            return true;
        }
        if fn_name.as_str() == "update" {
            // (self: &mut [T; N] in p0, i: usize in p1, f: fat in p2) -> R
            let env_ty = mod_st.env_ptr_ty;
            let mut body = String::with_capacity(160usize);
            let u_tys: [u32; 1] = [env_ty];
            let mut ep = String::from_str("tl_ptr_add(p0, p1 * ");
            mono_push_u32_dec(&mut ep, esz);
            ep.push_str("UL)");
            let mut u_ex: Vec<String> = Vec::with_capacity(1usize);
            u_ex.push(ep);
            emit_return_fat_closure_call_c(
                &mut body,
                prog,
                &mut mod_st.wl.tys,
                env_ty,
                "p2",
                u_tys.as_slice(),
                &u_ex,
                ret_ty,
            );
            c_push_inst_fn(mod_st, prog, inst_idx, body.as_str());
            return true;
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
        let env_ty = mod_st.env_ptr_ty;
        let mut body = String::with_capacity(200usize);
        if idx_ty == TY_USIZE {
            let u_tys: [u32; 1] = [env_ty];
            let mut ep = String::from_str("tl_ptr_add(tl_ld_ptr(p0), p1 * ");
            mono_push_u32_dec(&mut ep, esz);
            ep.push_str("UL)");
            let mut u_ex: Vec<String> = Vec::with_capacity(1usize);
            u_ex.push(ep);
            emit_return_fat_closure_call_c(
                &mut body,
                prog,
                &mut mod_st.wl.tys,
                env_ty,
                "p2",
                u_tys.as_slice(),
                &u_ex,
                ret_ty,
            );
        } else {
            let msl_ty = mod_st.wl.tys.intern(MonoTy::MutSlice(elem_ty));
            body.push_str("    u64 _st = tl_ld_u64(p1), _en = tl_ld_u64(p1 + 8);\n");
            body.push_str("    u64 _sl[2];\n");
            body.push_str("    tl_st_ptr((u8 *)_sl, tl_ptr_add(tl_ld_ptr(p0), _st * ");
            mono_push_u32_dec(&mut body, esz);
            body.push_str("UL)); tl_st_u64((u8 *)_sl + 8, _en - _st);\n");
            let u_tys: [u32; 1] = [msl_ty];
            let mut u_ex: Vec<String> = Vec::with_capacity(1usize);
            u_ex.push(String::from_str("(const u8 *)_sl"));
            emit_return_fat_closure_call_c(
                &mut body,
                prog,
                &mut mod_st.wl.tys,
                env_ty,
                "p2",
                u_tys.as_slice(),
                &u_ex,
                ret_ty,
            );
        }
        c_push_inst_fn(mod_st, prog, inst_idx, body.as_str());
        return true;
    }
    if mod_path.as_str() == "lang::option"
        && (fn_name.as_str() == "take" || fn_name.as_str() == "replace")
    {
        let opt_ty = match self_ty_opt { Option::Some(t) => t, Option::None => ret_ty };
        emit_option_take_or_replace_c(mod_st, prog, inst_idx, opt_ty, fn_name.as_str() == "replace");
        return true;
    }
    if mod_path.as_str() == "std::str" && fn_name.as_str() == "from_utf8_proved" {
        c_push_inst_fn(mod_st, prog, inst_idx, "    tl_memcpy(__ret, p0, 16u);\n");
        return true;
    }
    false
}

// ---- Per-Function C99 Lowering Context (`CFnCtx`) ---------------------------------------------------

const VAL_ZST: u8 = 0u8;
const VAL_SCALAR: u8 = 1u8;
const VAL_AGG: u8 = 2u8;
const VAL_PTR: u8 = 3u8;

#[derive(Copy, Clone, Eq)]
struct CVal {
    pub ty: u32,
    /// `0` = ZST/unit/never, `1` = scalar local `vK`, `2` = agg array `u64 vK[W]`, `3` = ptr `u8 *vK`.
    pub rep: u8,
    pub var_id: u32,
    pub is_lval: bool,
    pub is_never: bool,
}

impl CVal {
    fn unit() -> CVal {
        CVal { ty: TY_UNIT, rep: VAL_ZST, var_id: 0u32, is_lval: false, is_never: false }
    }

    fn never() -> CVal {
        CVal { ty: TY_NEVER, rep: VAL_ZST, var_id: 0u32, is_lval: false, is_never: true }
    }

    fn zst(ty: u32) -> CVal {
        CVal { ty, rep: VAL_ZST, var_id: 0u32, is_lval: false, is_never: false }
    }
}

const DECL_SCALAR: u8 = 1u8;
const DECL_AGG: u8 = 2u8;
const DECL_PTR: u8 = 3u8;
const DECL_EFF_FRAME: u8 = 4u8;
const DECL_FAIL_FRAME: u8 = 5u8;

#[derive(Copy, Clone, Eq)]
struct CDecl {
    pub kind: u8,
    pub ty_id: u32,
    pub words: u32,
    pub is_addr_taken: bool,
}

struct CLocal {
    pub name: String,
    pub ty: u32,
    pub rep: u8,
    pub var_id: u32,
    pub closure_ret: Option<u32>,
    pub closure_params: Vec<u32>,
}

impl Drop for CLocal {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let CLocal { name, ty: _, rep: _, var_id: _, closure_ret: _, closure_params } = self;
        let _ = (name, closure_params);
    }
}

struct CLoop {
    pub label: String,
    pub cont_lbl: u32,
    pub break_lbl: u32,
    pub has_break: bool,
    pub res_val: Option<CVal>,
    pub res_ty: u32,
    pub scope_depth: usize,
    /// A labelled block, which only a `break` naming it leaves.
    pub is_block: bool,
}

impl Drop for CLoop {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let CLoop {
            label,
            cont_lbl: _,
            break_lbl: _,
            has_break: _,
            res_val: _,
            res_ty: _,
            scope_depth: _,
            is_block: _,
        } = self;
        let _ = label;
    }
}

struct CFnCtx {
    pub file_idx: usize,
    pub item_id: ItemId,
    pub impl_member_idx: Option<usize>,
    pub self_ty: Option<u32>,
    pub ty_subst: Vec<(String, u32)>,
    pub const_subst: Vec<(String, u64)>,
    pub ret_ty: u32,
    pub mod_path: String,
    pub parent_sym: String,
    pub next_cl_seq: u32,
    pub next_eh_seq: u32,
    pub allow_infer_ret: bool,
    pub is_eff_handler: bool,
    pub may_fail: bool,
    pub fail_frame_stack: Vec<(u32, u32, usize)>,
    pub fn_unwind_lbl: Option<u32>,
    pub decls: Vec<CDecl>,
    pub body: String,
    pub next_lbl: u32,
    pub locals: Vec<CLocal>,
    pub scope_marks: Vec<usize>,
    pub defers: Vec<Vec<BlockId>>,
    pub loops: Vec<CLoop>,
    pub match_cached_tag_var: Option<u32>,
    pub err: String,
}

impl Drop for CFnCtx {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let CFnCtx {
            file_idx: _,
            item_id: _,
            impl_member_idx: _,
            self_ty: _,
            ty_subst,
            const_subst,
            ret_ty: _,
            mod_path,
            parent_sym,
            next_cl_seq: _,
            next_eh_seq: _,
            allow_infer_ret: _,
            is_eff_handler: _,
            may_fail: _,
            fail_frame_stack,
            fn_unwind_lbl: _,
            decls,
            body,
            next_lbl: _,
            locals,
            scope_marks,
            defers,
            loops,
            match_cached_tag_var: _,
            err,
        } = self;
        let _ = (
            ty_subst,
            const_subst,
            mod_path,
            parent_sym,
            fail_frame_stack,
            decls,
            body,
            locals,
            scope_marks,
            defers,
            loops,
            err,
        );
    }
}

fn c_var_name(id: u32) -> String with Alloc {
    let mut s = String::with_capacity(12usize);
    s.push('v');
    mono_push_u32_dec(&mut s, id);
    s
}

fn c_push_var(out: &mut String, id: u32) with Alloc {
    out.push('v');
    mono_push_u32_dec(out, id);
}

fn c_push_lbl(out: &mut String, id: u32) with Alloc {
    out.push('L');
    mono_push_u32_dec(out, id);
}

impl CFnCtx {
    fn new(
        file_idx: usize,
        item_id: ItemId,
        impl_member_idx: Option<usize>,
        self_ty: Option<u32>,
        ty_subst: Vec<(String, u32)>,
        const_subst: Vec<(String, u64)>,
        ret_ty: u32,
        mod_path: String,
        parent_sym: String,
        may_fail: bool,
    ) -> CFnCtx with Alloc {
        let mut scope_marks: Vec<usize> = Vec::with_capacity(8usize);
        scope_marks.push(0usize);
        let mut defers: Vec<Vec<BlockId>> = Vec::with_capacity(8usize);
        defers.push(Vec::new());
        CFnCtx {
            file_idx,
            item_id,
            impl_member_idx,
            self_ty,
            ty_subst,
            const_subst,
            ret_ty,
            mod_path,
            parent_sym,
            next_cl_seq: 0u32,
            next_eh_seq: 0u32,
            allow_infer_ret: false,
            is_eff_handler: false,
            may_fail,
            fail_frame_stack: Vec::new(),
            fn_unwind_lbl: Option::None,
            decls: Vec::with_capacity(32usize),
            body: String::with_capacity(512usize),
            next_lbl: 0u32,
            locals: Vec::with_capacity(32usize),
            scope_marks,
            defers,
            loops: Vec::new(),
            match_cached_tag_var: Option::None,
            err: String::new(),
        }
    }

    fn alloc_cl_sym(&mut self) -> String with Alloc {
        let seq = self.next_cl_seq;
        self.next_cl_seq += 1u32;
        let mut s = String::with_capacity(self.parent_sym.len() + 12usize);
        s.push_str(self.parent_sym.as_str());
        s.push_str("__cl");
        mono_push_u32_dec(&mut s, seq);
        s
    }

    fn alloc_eh_sym(&mut self) -> String with Alloc {
        let seq = self.next_eh_seq;
        self.next_eh_seq += 1u32;
        let mut s = String::with_capacity(self.parent_sym.len() + 12usize);
        s.push_str(self.parent_sym.as_str());
        s.push_str("__eh");
        mono_push_u32_dec(&mut s, seq);
        s
    }

    fn ensure_fn_unwind_lbl(&mut self) -> u32 {
        match self.fn_unwind_lbl {
            Option::Some(l) => l,
            Option::None => {
                let l = self.alloc_lbl();
                self.fn_unwind_lbl = Option::Some(l);
                l
            }
        }
    }

    fn cur_unwind_lbl(&mut self) -> u32 {
        if self.fail_frame_stack.len() > 0usize {
            self.fail_frame_stack[self.fail_frame_stack.len() - 1usize].1
        } else {
            self.ensure_fn_unwind_lbl()
        }
    }

    fn emit_fail_check_if_needed(&mut self) with Alloc {
        if self.may_fail || self.fail_frame_stack.len() > 0usize {
            let ulbl = self.cur_unwind_lbl();
            self.body.push_str("    if (tl_a64_fail_is_active()) goto ");
            c_push_lbl(&mut self.body, ulbl);
            self.body.push_str(";\n");
        }
    }

    fn emit_pop_all_fail_frames(&mut self) with Alloc {
        let mut i = self.fail_frame_stack.len();
        while i > 0usize
            decreases i
        {
            i -= 1usize;
            let ff_vid = self.fail_frame_stack[i].0;
            self.body.push_str("    tl_a64_fail_pop(&");
            c_push_var(&mut self.body, ff_vid);
            self.body.push_str(");\n");
        }
    }

    fn emit_return_zero(&mut self, prog: &MonoProgram, tys: &mut MonoTyArena) with Alloc + div {
        if c_ty_kind(prog, tys, self.ret_ty) == CK_SCALAR {
            self.body.push_str("    return ");
            self.body.push_str(c_scalar_zero_lit(tys, self.ret_ty));
            self.body.push_str(";\n");
        } else {
            self.body.push_str("    return;\n");
        }
    }

    fn emit_fn_unwind_epilogue(&mut self, prog: &MonoProgram, tys: &mut MonoTyArena) with Alloc + div {
        if let Option::Some(ulbl) = self.fn_unwind_lbl {
            self.emit_lbl(ulbl);
            self.emit_return_zero(prog, tys);
        }
    }

    /// `set_err`, naming the value's type and the slot's.
    fn set_slot_err(&mut self, mod_st: &CModule, msg: &str, val_ty: u32, slot_ty: u32) with Alloc + div {
        if !self.err.is_empty() {
            return;
        }
        let mut full = String::from_str(msg);
        full.push_str(" (value ");
        canonical_mono_ty_desc(&mod_st.wl.tys, val_ty, &mut full, 0u32);
        full.push_str(", slot ");
        canonical_mono_ty_desc(&mod_st.wl.tys, slot_ty, &mut full, 0u32);
        full.push(')');
        self.err = full;
    }

    fn set_err(&mut self, msg: &str) with Alloc {
        if self.err.is_empty() {
            self.err = String::from_str(msg);
        }
    }

    fn alloc_lbl(&mut self) -> u32 {
        let id = self.next_lbl;
        self.next_lbl += 1u32;
        id
    }

    fn emit_lbl(&mut self, lbl: u32) with Alloc {
        c_push_lbl(&mut self.body, lbl);
        self.body.push_str(": ;\n");
    }

    fn emit_goto(&mut self, lbl: u32) with Alloc {
        self.body.push_str("    goto ");
        c_push_lbl(&mut self.body, lbl);
        self.body.push_str(";\n");
    }

    fn alloc_scalar_var(&mut self, ty_id: u32) -> u32 with Alloc {
        let id = u32::truncate(self.decls.len());
        self.decls.push(CDecl { kind: DECL_SCALAR, ty_id, words: 0u32, is_addr_taken: false });
        id
    }

    fn alloc_agg_var(&mut self, size_bytes: u32) -> u32 with Alloc {
        let words = if size_bytes == 0u32 { 1u32 } else { (size_bytes + 7u32) / 8u32 };
        let id = u32::truncate(self.decls.len());
        self.decls.push(CDecl { kind: DECL_AGG, ty_id: TY_UNIT, words, is_addr_taken: false });
        id
    }

    fn alloc_ptr_var(&mut self) -> u32 with Alloc {
        let id = u32::truncate(self.decls.len());
        self.decls.push(CDecl { kind: DECL_PTR, ty_id: TY_UNIT, words: 0u32, is_addr_taken: false });
        id
    }

    fn alloc_eff_frame_var(&mut self) -> u32 with Alloc {
        let id = u32::truncate(self.decls.len());
        self.decls.push(CDecl { kind: DECL_EFF_FRAME, ty_id: TY_UNIT, words: 0u32, is_addr_taken: false });
        id
    }

    fn alloc_fail_frame_var(&mut self) -> u32 with Alloc {
        let id = u32::truncate(self.decls.len());
        self.decls.push(CDecl { kind: DECL_FAIL_FRAME, ty_id: TY_UNIT, words: 0u32, is_addr_taken: false });
        id
    }

    fn alloc_ty_val(&mut self, mod_st: &mut CModule, prog: &MonoProgram, ty_id: u32) -> CVal with Alloc + div {
        let k = c_ty_kind(prog, &mut mod_st.wl.tys, ty_id);
        if k == CK_ZST {
            return CVal::zst(ty_id);
        }
        if k == CK_SCALAR {
            let vid = self.alloc_scalar_var(ty_id);
            return CVal { ty: ty_id, rep: VAL_SCALAR, var_id: vid, is_lval: false, is_never: false };
        }
        let sz = mod_st.wl.tys.size_of(prog, ty_id);
        let vid = self.alloc_agg_var(sz);
        CVal { ty: ty_id, rep: VAL_AGG, var_id: vid, is_lval: false, is_never: false }
    }

    /// The slot a value of type `ty` is built in. A caller's slot that cannot hold the value was
    /// typed from part of the program only: refuse instead of writing past it or dropping data.
    fn dst_or_alloc(
        &mut self,
        mod_st: &mut CModule,
        prog: &MonoProgram,
        dst_opt: Option<CVal>,
        ty: u32,
    ) -> CVal with Alloc + div {
        let Option::Some(d) = dst_opt else { return self.alloc_ty_val(mod_st, prog, ty); };
        if d.ty != ty
            && !(is_c_scalar_ty(&mod_st.wl.tys, d.ty) && is_c_scalar_ty(&mod_st.wl.tys, ty))
            && !c_copy_keeps_value(mod_st, prog, ty, d.ty, 0u32)
        {
            self.set_slot_err(mod_st, "C back end: a value would be built into a slot of a smaller or differently laid out type; annotate the type", ty, d.ty);
        }
        d
    }

    fn push_scope(&mut self) with Alloc {
        self.scope_marks.push(self.locals.len());
        self.defers.push(Vec::new());
    }

    fn pop_scope(&mut self) {
        if let Option::Some(mark) = self.scope_marks.pop() {
            while self.locals.len() > mark
                decreases self.locals.len() - mark
            {
                let _ = self.locals.pop();
            }
        }
        let _ = self.defers.pop();
    }

    fn bind_local(&mut self, name: String, ty: u32, rep: u8, var_id: u32) with Alloc {
        self.locals.push(CLocal {
            name,
            ty,
            rep,
            var_id,
            closure_ret: Option::None,
            closure_params: Vec::new(),
        });
    }

    fn bind_local_closure(
        &mut self,
        name: String,
        ty: u32,
        rep: u8,
        var_id: u32,
        cl_ret: u32,
        cl_params: Vec<u32>,
    ) with Alloc {
        self.locals.push(CLocal {
            name,
            ty,
            rep,
            var_id,
            closure_ret: Option::Some(cl_ret),
            closure_params: cl_params,
        });
    }

    fn lookup_local(&self, name: &str) -> Option<CVal> {
        let mut i = self.locals.len();
        while i > 0usize
            decreases i
        {
            i -= 1usize;
            if self.locals[i].name.as_str() == name {
                return Option::Some(CVal {
                    ty: self.locals[i].ty,
                    rep: self.locals[i].rep,
                    var_id: self.locals[i].var_id,
                    is_lval: true,
                    is_never: false,
                });
            }
        }
        Option::None
    }

    fn lookup_local_closure_info(&self, name: &str) -> Option<(u32, Vec<u32>)> with Alloc {
        let mut i = self.locals.len();
        while i > 0usize
            decreases i
        {
            i -= 1usize;
            if self.locals[i].name.as_str() == name {
                if let Option::Some(rt) = self.locals[i].closure_ret {
                    let mut ps: Vec<u32> = Vec::with_capacity(self.locals[i].closure_params.len());
                    for k in 0usize..self.locals[i].closure_params.len() {
                        ps.push(self.locals[i].closure_params[k]);
                    }
                    return Option::Some((rt, ps));
                }
                return Option::None;
            }
        }
        Option::None
    }

    fn addr_of_val(&mut self, val: CVal) -> String with Alloc {
        if val.rep == VAL_ZST {
            return String::from_str("((u8 *)0)");
        }
        if val.rep == VAL_SCALAR {
            let idx = val.var_id as usize;
            if idx < self.decls.len() {
                self.decls.update(idx, |d| {
                    d.is_addr_taken = true;
                });
            }
            let mut s = String::from_str("(u8 *)&");
            c_push_var(&mut s, val.var_id);
            return s;
        }
        if val.rep == VAL_AGG {
            let mut s = String::from_str("(u8 *)");
            c_push_var(&mut s, val.var_id);
            return s;
        }
        c_var_name(val.var_id)
    }

    fn load_scalar_expr(&mut self, mod_st: &mut CModule, prog: &MonoProgram, val: CVal) -> String with Alloc + div {
        if val.rep == VAL_ZST {
            return String::from_str("0u");
        }
        if val.rep == VAL_SCALAR {
            return c_var_name(val.var_id);
        }
        let addr = self.addr_of_val(val);
        let suf = if is_c_scalar_ty(&mod_st.wl.tys, val.ty) {
            c_scalar_helper_suf(&mod_st.wl.tys, val.ty)
        } else {
            let _ = prog;
            "u32"
        };
        let mut s = String::with_capacity(addr.len() + 16usize);
        s.push_str("tl_ld_");
        s.push_str(suf);
        s.push('(');
        s.push_str(addr.as_str());
        s.push(')');
        s
    }

    fn emit_store_scalar(&mut self, mod_st: &CModule, dst: CVal, expr: &str) with Alloc {
        if dst.rep == VAL_ZST {
            return;
        }
        if dst.rep == VAL_SCALAR {
            let vn = c_var_name(dst.var_id);
            if vn.as_str() == expr {
                return;
            }
            self.body.push_str("    ");
            self.body.push_str(vn.as_str());
            self.body.push_str(" = ");
            self.body.push_str(expr);
            self.body.push_str(";\n");
            return;
        }
        let addr = self.addr_of_val(dst);
        let suf = if is_c_scalar_ty(&mod_st.wl.tys, dst.ty) {
            c_scalar_helper_suf(&mod_st.wl.tys, dst.ty)
        } else {
            "u32"
        };
        self.body.push_str("    tl_st_");
        self.body.push_str(suf);
        self.body.push('(');
        self.body.push_str(addr.as_str());
        self.body.push_str(", ");
        self.body.push_str(expr);
        self.body.push_str(");\n");
    }

    fn emit_copy_val_to_dst(
        &mut self,
        mod_st: &mut CModule,
        prog: &MonoProgram,
        src: CVal,
        dst: CVal,
    ) with Alloc + div {
        if src.is_never || src.rep == VAL_ZST {
            return;
        }
        if dst.rep == VAL_ZST {
            if mod_st.wl.tys.size_of(prog, src.ty) > 0u32 {
                self.set_err("C back end: a value would be dropped into a `()` slot; annotate the type");
            }
            return;
        }
        if src.rep == dst.rep && src.var_id == dst.var_id && (dst.rep == VAL_SCALAR || dst.rep == VAL_AGG) {
            return;
        }
        if c_int_clash(&mod_st.wl.tys, src.ty, dst.ty)
            || (src.ty != dst.ty
            && !(is_c_scalar_ty(&mod_st.wl.tys, src.ty) && is_c_scalar_ty(&mod_st.wl.tys, dst.ty))
            && !c_copy_keeps_value(mod_st, prog, src.ty, dst.ty, 0u32))
        {
            self.set_slot_err(mod_st, "C back end: copying a value into a slot of a smaller or differently laid out type would lose data; annotate the type", src.ty, dst.ty);
        }
        if dst.rep == VAL_SCALAR {
            let se = self.load_scalar_expr(mod_st, prog, src);
            let cast_se = if is_c_scalar_ty(&mod_st.wl.tys, src.ty) && src.ty != dst.ty {
                c_scalar_cast_expr(&mod_st.wl.tys, src.ty, dst.ty, se.as_str())
            } else {
                se
            };
            self.emit_store_scalar(mod_st, dst, cast_se.as_str());
            return;
        }
        if src.rep == VAL_SCALAR {
            let src_name = c_var_name(src.var_id);
            let cast_se = if is_c_scalar_ty(&mod_st.wl.tys, dst.ty) && src.ty != dst.ty {
                c_scalar_cast_expr(&mod_st.wl.tys, src.ty, dst.ty, src_name.as_str())
            } else {
                src_name
            };
            self.emit_store_scalar(mod_st, dst, cast_se.as_str());
            return;
        }
        let sz = mod_st.wl.tys.size_of(prog, dst.ty);
        if sz == 0u32 {
            return;
        }
        let d_addr = self.addr_of_val(dst);
        let s_addr = self.addr_of_val(src);
        if d_addr.as_str() == s_addr.as_str() {
            return;
        }
        // A smaller value (`Option::None` typed without its payload) fills its own bytes only.
        let ssz = mod_st.wl.tys.size_of(prog, src.ty);
        let n = if ssz < sz { ssz } else { sz };
        self.body.push_str("    tl_memmove(");
        self.body.push_str(d_addr.as_str());
        self.body.push_str(", ");
        self.body.push_str(s_addr.as_str());
        self.body.push_str(", ");
        mono_push_u32_dec(&mut self.body, n);
        self.body.push_str("u);\n");
        if n < sz {
            self.body.push_str("    memset(tl_ptr_add(");
            self.body.push_str(d_addr.as_str());
            self.body.push_str(", ");
            mono_push_u32_dec(&mut self.body, n);
            self.body.push_str("UL), 0, ");
            mono_push_u32_dec(&mut self.body, sz - n);
            self.body.push_str("u);\n");
        }
    }

    fn materialize_val(
        &mut self,
        mod_st: &mut CModule,
        prog: &MonoProgram,
        val: CVal,
        dst_opt: Option<CVal>,
    ) -> CVal with Alloc + div {
        if val.is_never {
            return val;
        }
        if let Option::Some(dst) = dst_opt {
            self.emit_copy_val_to_dst(mod_st, prog, val, dst);
            return dst;
        }
        if val.rep != VAL_PTR {
            return val;
        }
        let dst = self.alloc_ty_val(mod_st, prog, val.ty);
        self.emit_copy_val_to_dst(mod_st, prog, val, dst);
        dst
    }

    /// A copy of `val` taken here, which later writes to where it was read from do not change.
    fn snapshot_val(&mut self, mod_st: &mut CModule, prog: &MonoProgram, val: CVal) -> CVal with Alloc + div {
        if val.is_never || val.rep == VAL_ZST {
            return val;
        }
        let tmp = self.alloc_ty_val(mod_st, prog, val.ty);
        self.emit_copy_val_to_dst(mod_st, prog, val, tmp);
        tmp
    }

    /// Moves the code emitted since `mark` back to `at`, so that it runs before what was emitted
    /// between them.
    fn hoist_code(&mut self, at: usize, mark: usize) with Alloc + div {
        let whole = std::mem::replace(&mut self.body, String::new());
        let bs = whole.as_str().as_bytes();
        let mut out: Vec<u8> = Vec::with_capacity(bs.len());
        out.extend_from_slice(&bs[0usize..at]);
        out.extend_from_slice(&bs[mark..bs.len()]);
        out.extend_from_slice(&bs[at..mark]);
        match String::from_utf8(out) {
            Result::Ok(s) => { self.body = s; }
            Result::Err(_) => { self.set_err("c_lower: function body is not UTF-8"); }
        }
    }

    /// Deferred blocks run after a value is computed and may change what it was read from, so a
    /// value that outlives them (scopes `depth..`) is copied out first.
    fn detach_from_defers(&mut self, mod_st: &mut CModule, prog: &MonoProgram, val: CVal, depth: usize) -> CVal with Alloc + div {
        let mut pending = false;
        for d in depth..self.defers.len() {
            if self.defers[d].len() > 0usize {
                pending = true;
            }
        }
        if !pending {
            return val;
        }
        self.snapshot_val(mod_st, prog, val)
    }

    fn emit_defers_for_top(&mut self, mod_st: &mut CModule, prog: &MonoProgram) with Alloc + div {
        if self.defers.len() == 0usize {
            return;
        }
        let top = self.defers.len() - 1usize;
        let mut blks: Vec<BlockId> = Vec::with_capacity(self.defers[top].len());
        for i in 0usize..self.defers[top].len() {
            blks.push(self.defers[top][i]);
        }
        let mut i = blks.len();
        while i > 0usize
            decreases i
        {
            i -= 1usize;
            let _ = self.lower_block(mod_st, prog, blks[i], Option::None, Option::None);
        }
    }

    fn emit_defers_down_to(&mut self, mod_st: &mut CModule, prog: &MonoProgram, target_depth: usize) with Alloc + div {
        let mut d = self.defers.len();
        while d > target_depth
            decreases d - target_depth
        {
            d -= 1usize;
            let mut blks: Vec<BlockId> = Vec::with_capacity(self.defers[d].len());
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

    fn coerce_val(
        &mut self,
        mod_st: &mut CModule,
        prog: &MonoProgram,
        val: CVal,
        target_ty: u32,
        dst_opt: Option<CVal>,
    ) -> CVal with Alloc + div {
        if !val.is_never && c_int_clash(&mod_st.wl.tys, val.ty, target_ty) {
            self.set_slot_err(mod_st, "C back end: an integer type was inferred wrongly; annotate it", val.ty, target_ty);
        }
        // A `()` slot keeps nothing: a value stored there came from a badly inferred type.
        if !val.is_never && target_ty == TY_UNIT && dst_opt.is_some() && mod_st.wl.tys.size_of(prog, val.ty) > 0u32 {
            self.set_err("C back end: a value would be dropped into a `()` slot; annotate the type");
        }
        if val.is_never || target_ty == TY_UNIT || val.ty == target_ty {
            if let Option::Some(dst) = dst_opt {
                if !val.is_never && target_ty != TY_UNIT {
                    self.emit_copy_val_to_dst(mod_st, prog, val, dst);
                    return dst;
                }
            }
            return val;
        }

        let mut same_bits = false;
        let mut ref_array_info: Option<(u32, u64)> = Option::None;
        let mut ref_vec_inner: Option<u32> = Option::None;
        let mut ref_string_to_str = false;

        if mod_st.wl.tys.is_ref_or_ptr(val.ty) && mod_st.wl.tys.is_ref_or_ptr(target_ty) {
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
                self.emit_copy_val_to_dst(mod_st, prog, out, dst);
                return dst;
            }
            return out;
        }

        if let Option::Some((_, count)) = ref_array_info {
            let dst = self.dst_or_alloc(mod_st, prog, dst_opt, target_ty);
            let da = self.addr_of_val(dst);
            if count == 0u64 {
                self.body.push_str("    tl_st_ptr(");
                self.body.push_str(da.as_str());
                self.body.push_str(", (u8 *)(tl_usize)16UL);\n");
            } else {
                let pe = self.load_scalar_expr(mod_st, prog, val);
                self.body.push_str("    tl_st_ptr(");
                self.body.push_str(da.as_str());
                self.body.push_str(", ");
                self.body.push_str(pe.as_str());
                self.body.push_str(");\n");
            }
            self.body.push_str("    tl_st_u64(");
            self.body.push_str(da.as_str());
            self.body.push_str(" + 8, ");
            mono_push_u64_dec(&mut self.body, count);
            self.body.push_str("UL);\n");
            return dst;
        }

        if let Option::Some(vec_ty) = ref_vec_inner {
            let dst = self.dst_or_alloc(mod_st, prog, dst_opt, target_ty);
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
            let vp = self.load_scalar_expr(mod_st, prog, val);
            let da = self.addr_of_val(dst);
            self.body.push_str("    { u8 *_vp = ");
            self.body.push_str(vp.as_str());
            self.body.push_str("; tl_st_ptr(");
            self.body.push_str(da.as_str());
            self.body.push_str(", tl_ld_ptr(tl_ptr_add(_vp, ");
            mono_push_u32_dec(&mut self.body, ptr_off);
            self.body.push_str("UL))); tl_st_u64(");
            self.body.push_str(da.as_str());
            self.body.push_str(" + 8, tl_ld_u64(tl_ptr_add(_vp, ");
            mono_push_u32_dec(&mut self.body, len_off);
            self.body.push_str("UL))); }\n");
            return dst;
        }

        if ref_string_to_str {
            let dst = self.dst_or_alloc(mod_st, prog, dst_opt, target_ty);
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
                let sp = self.load_scalar_expr(mod_st, prog, val);
                let da = self.addr_of_val(dst);
                self.body.push_str("    { u8 *_sp = ");
                self.body.push_str(sp.as_str());
                self.body.push_str("; tl_st_ptr(");
                self.body.push_str(da.as_str());
                self.body.push_str(", tl_ld_ptr(tl_ptr_add(_sp, ");
                mono_push_u32_dec(&mut self.body, bytes_off + ptr_off);
                self.body.push_str("UL))); tl_st_u64(");
                self.body.push_str(da.as_str());
                self.body.push_str(" + 8, tl_ld_u64(tl_ptr_add(_sp, ");
                mono_push_u32_dec(&mut self.body, bytes_off + len_off);
                self.body.push_str("UL))); }\n");
                return dst;
            }
        }

        if mod_st.wl.tys.is_int(val.ty) && mod_st.wl.tys.is_int(target_ty) {
            let dst = self.dst_or_alloc(mod_st, prog, dst_opt, target_ty);
            let se = self.load_scalar_expr(mod_st, prog, val);
            let ce = c_scalar_cast_expr(&mod_st.wl.tys, val.ty, target_ty, se.as_str());
            self.emit_store_scalar(mod_st, dst, ce.as_str());
            return dst;
        }

        if let Option::Some(dst) = dst_opt {
            self.emit_copy_val_to_dst(mod_st, prog, val, dst);
            return dst;
        }
        // The caller reads the result as a `target_ty`, so it must get a value that holds one.
        if !(is_c_scalar_ty(&mod_st.wl.tys, val.ty) && is_c_scalar_ty(&mod_st.wl.tys, target_ty)) {
            if !c_copy_keeps_value(mod_st, prog, val.ty, target_ty, 0u32) {
                self.set_slot_err(mod_st, "C back end: a value would be read as a larger or differently laid out type; annotate the type", val.ty, target_ty);
            } else if mod_st.wl.tys.size_of(prog, val.ty) < mod_st.wl.tys.size_of(prog, target_ty) {
                let tmp = self.alloc_ty_val(mod_st, prog, target_ty);
                self.emit_copy_val_to_dst(mod_st, prog, val, tmp);
                return tmp;
            }
        }
        val
    }

    fn emit_direct_call(
        &mut self,
        mod_st: &mut CModule,
        prog: &MonoProgram,
        callee_sym: &str,
        param_tys: &[u32],
        arg_vals: &[CVal],
        ret_ty: u32,
        dst_opt: Option<CVal>,
    ) -> CVal with Alloc + div {
        // Coerce all arguments BEFORE emitting the call so any helper statements run cleanly
        let mut coerced: Vec<CVal> = Vec::with_capacity(param_tys.len());
        for i in 0usize..param_tys.len() {
            let pty = param_tys[i];
            if i < arg_vals.len() {
                let cv = self.coerce_val(mod_st, prog, arg_vals[i], pty, Option::None);
                coerced.push(cv);
            } else {
                coerced.push(CVal::zst(pty));
            }
        }
        let rk = c_ty_kind(prog, &mut mod_st.wl.tys, ret_ty);
        let res_val = if rk == CK_ZST {
            CVal::zst(ret_ty)
        } else {
            self.dst_or_alloc(mod_st, prog, dst_opt, ret_ty)
        };
        let mut arg_strs: Vec<String> = Vec::with_capacity(param_tys.len());
        for i in 0usize..param_tys.len() {
            let pk = c_ty_kind(prog, &mut mod_st.wl.tys, param_tys[i]);
            if pk == CK_ZST {
                arg_strs.push(String::new());
            } else if pk == CK_SCALAR {
                let se = self.load_scalar_expr(mod_st, prog, coerced[i]);
                let cast_se = if is_c_scalar_ty(&mod_st.wl.tys, coerced[i].ty) && coerced[i].ty != param_tys[i] {
                    c_scalar_cast_expr(&mod_st.wl.tys, coerced[i].ty, param_tys[i], se.as_str())
                } else {
                    se
                };
                arg_strs.push(cast_se);
            } else {
                arg_strs.push(self.addr_of_val(coerced[i]));
            }
        }

        if rk == CK_SCALAR {
            let mut call_e = String::with_capacity(64usize);
            call_e.push_str(callee_sym);
            call_e.push('(');
            let mut na: usize = 0usize;
            for i in 0usize..param_tys.len() {
                if c_ty_kind(prog, &mut mod_st.wl.tys, param_tys[i]) == CK_ZST {
                    continue;
                }
                if na > 0usize {
                    call_e.push_str(", ");
                }
                call_e.push_str(arg_strs[i].as_str());
                na += 1usize;
            }
            call_e.push(')');
            self.emit_store_scalar(mod_st, res_val, call_e.as_str());
            self.emit_fail_check_if_needed();
        } else {
            // For CK_AGG return: if `res_val` could alias any agg arg, write to a fresh temp then copy!
            let mut call_dst = res_val;
            let mut need_copy_back = false;
            if rk == CK_AGG && dst_opt.is_some() {
                call_dst = self.alloc_ty_val(mod_st, prog, ret_ty);
                need_copy_back = true;
            }
            let ret_addr = if rk == CK_AGG { self.addr_of_val(call_dst) } else { String::new() };
            self.body.push_str("    ");
            self.body.push_str(callee_sym);
            self.body.push('(');
            let mut na: usize = 0usize;
            if rk == CK_AGG {
                self.body.push_str(ret_addr.as_str());
                na += 1usize;
            }
            for i in 0usize..param_tys.len() {
                if c_ty_kind(prog, &mut mod_st.wl.tys, param_tys[i]) == CK_ZST {
                    continue;
                }
                if na > 0usize {
                    self.body.push_str(", ");
                }
                self.body.push_str(arg_strs[i].as_str());
                na += 1usize;
            }
            self.body.push_str(");\n");
            self.emit_fail_check_if_needed();
            if need_copy_back {
                self.emit_copy_val_to_dst(mod_st, prog, call_dst, res_val);
            }
        }
        if ret_ty == TY_NEVER {
            CVal::never()
        } else {
            res_val
        }
    }

    fn emit_closure_call(
        &mut self,
        mod_st: &mut CModule,
        prog: &MonoProgram,
        fat_val: CVal,
        param_tys: &[u32],
        arg_vals: &[CVal],
        ret_ty: u32,
        dst_opt: Option<CVal>,
    ) -> CVal with Alloc + div {
        // `param_tys` includes env_ptr at index 0; `arg_vals` are user args (index 0 -> param_tys[1])
        let fat_addr = self.addr_of_val(fat_val);
        let mut coerced: Vec<CVal> = Vec::with_capacity(arg_vals.len());
        for i in 0usize..arg_vals.len() {
            let pty = if (i + 1usize) < param_tys.len() { param_tys[i + 1usize] } else { arg_vals[i].ty };
            let cv = self.coerce_val(mod_st, prog, arg_vals[i], pty, Option::None);
            coerced.push(cv);
        }
        let mut arg_strs: Vec<String> = Vec::with_capacity(coerced.len());
        for i in 0usize..coerced.len() {
            let pty = if (i + 1usize) < param_tys.len() { param_tys[i + 1usize] } else { coerced[i].ty };
            let pk = c_ty_kind(prog, &mut mod_st.wl.tys, pty);
            if pk == CK_ZST {
                arg_strs.push(String::new());
            } else if pk == CK_SCALAR {
                let se = self.load_scalar_expr(mod_st, prog, coerced[i]);
                let cast_se = if is_c_scalar_ty(&mod_st.wl.tys, coerced[i].ty) && coerced[i].ty != pty {
                    c_scalar_cast_expr(&mod_st.wl.tys, coerced[i].ty, pty, se.as_str())
                } else {
                    se
                };
                arg_strs.push(cast_se);
            } else {
                arg_strs.push(self.addr_of_val(coerced[i]));
            }
        }
        let rk = c_ty_kind(prog, &mut mod_st.wl.tys, ret_ty);
        let res_val = if rk == CK_ZST {
            CVal::zst(ret_ty)
        } else {
            self.dst_or_alloc(mod_st, prog, dst_opt, ret_ty)
        };
        let mut fptr_ty = String::with_capacity(64usize);
        emit_c_fn_ptr_type(&mut fptr_ty, prog, &mut mod_st.wl.tys, param_tys, ret_ty);

        if rk == CK_SCALAR {
            let mut call_e = String::with_capacity(128usize);
            call_e.push_str("((");
            call_e.push_str(fptr_ty.as_str());
            call_e.push_str(")tl_ld_fn(");
            call_e.push_str(fat_addr.as_str());
            call_e.push_str("))(tl_ld_ptr(");
            call_e.push_str(fat_addr.as_str());
            call_e.push_str(" + 8)");
            for i in 0usize..coerced.len() {
                let pty = if (i + 1usize) < param_tys.len() { param_tys[i + 1usize] } else { coerced[i].ty };
                if c_ty_kind(prog, &mut mod_st.wl.tys, pty) == CK_ZST {
                    continue;
                }
                call_e.push_str(", ");
                call_e.push_str(arg_strs[i].as_str());
            }
            call_e.push(')');
            self.emit_store_scalar(mod_st, res_val, call_e.as_str());
            self.emit_fail_check_if_needed();
        } else {
            let mut call_dst = res_val;
            let mut need_copy_back = false;
            if rk == CK_AGG && dst_opt.is_some() {
                call_dst = self.alloc_ty_val(mod_st, prog, ret_ty);
                need_copy_back = true;
            }
            let ret_addr = if rk == CK_AGG { self.addr_of_val(call_dst) } else { String::new() };
            self.body.push_str("    ((");
            self.body.push_str(fptr_ty.as_str());
            self.body.push_str(")tl_ld_fn(");
            self.body.push_str(fat_addr.as_str());
            self.body.push_str("))(");
            if rk == CK_AGG {
                self.body.push_str(ret_addr.as_str());
                self.body.push_str(", ");
            }
            self.body.push_str("tl_ld_ptr(");
            self.body.push_str(fat_addr.as_str());
            self.body.push_str(" + 8)");
            for i in 0usize..coerced.len() {
                let pty = if (i + 1usize) < param_tys.len() { param_tys[i + 1usize] } else { coerced[i].ty };
                if c_ty_kind(prog, &mut mod_st.wl.tys, pty) == CK_ZST {
                    continue;
                }
                self.body.push_str(", ");
                self.body.push_str(arg_strs[i].as_str());
            }
            self.body.push_str(");\n");
            self.emit_fail_check_if_needed();
            if need_copy_back {
                self.emit_copy_val_to_dst(mod_st, prog, call_dst, res_val);
            }
        }
        if ret_ty == TY_NEVER {
            CVal::never()
        } else {
            res_val
        }
    }

    fn emit_return_val(&mut self, mod_st: &mut CModule, prog: &MonoProgram, val: CVal) with Alloc + div {
        if val.is_never {
            return;
        }
        if self.allow_infer_ret {
            self.ret_ty = val.ty;
            self.allow_infer_ret = false;
        }
        let rty = self.ret_ty;
        let cv = self.coerce_val(mod_st, prog, val, rty, Option::None);
        let rk = c_ty_kind(prog, &mut mod_st.wl.tys, rty);
        if rk == CK_ZST {
            self.body.push_str("    return;\n");
        } else if rk == CK_SCALAR {
            let se = self.load_scalar_expr(mod_st, prog, cv);
            let cast_se = if is_c_scalar_ty(&mod_st.wl.tys, cv.ty) && cv.ty != rty {
                c_scalar_cast_expr(&mod_st.wl.tys, cv.ty, rty, se.as_str())
            } else {
                se
            };
            self.body.push_str("    return ");
            self.body.push_str(cast_se.as_str());
            self.body.push_str(";\n");
        } else {
            let sz = mod_st.wl.tys.size_of(prog, rty);
            let sa = self.addr_of_val(cv);
            self.body.push_str("    tl_memcpy(__ret, ");
            self.body.push_str(sa.as_str());
            self.body.push_str(", ");
            mono_push_u32_dec(&mut self.body, sz);
            self.body.push_str("u);\n    return;\n");
        }
    }

    /// Assembles compacted, peephole-cleaned local C99 declarations (`ctx.decls`) + `ctx.body`.
    fn render_decls_and_body(&self, tys: &MonoTyArena) -> String with Alloc {
        render_c_fn_decls_and_body(&self.decls, self.body.as_str(), self.next_lbl, tys)
    }
}

fn c_is_ident_byte(b: u8) -> bool {
    (b >= b'A' && b <= b'Z') || (b >= b'a' && b <= b'z') || (b >= b'0' && b <= b'9') || b == b'_'
}

fn c_parse_u32_bytes(bs: &[u8], lo: usize, hi: usize) -> Option<u32> {
    if lo >= hi {
        return Option::None;
    }
    let mut v: u64 = 0u64;
    for i in lo..hi {
        let b = bs[i];
        if b < b'0' || b > b'9' {
            return Option::None;
        }
        v = v * 10u64 + ((b - b'0') as u64);
        if v > 100_000_000u64 {
            return Option::None;
        }
    }
    Option::Some(u32::truncate(v))
}

/// Checks if `line` (without trailing `\n`) is a simple single-statement assignment `" v<A> = <rhs>;"`.
/// Returns `Option::Some((var_id, rhs_start, rhs_end))` where `line[rhs_start..rhs_end]` is `<rhs>`.
fn c_parse_simple_var_assign(bs: &[u8]) -> Option<(u32, usize, usize)> {
    let n = bs.len();
    if n < 7usize || bs[0usize] != b' ' || bs[1usize] != b'v' || bs[n - 1usize] != b';' {
        return Option::None;
    }
    let mut p: usize = 2usize;
    while p < n && bs[p] >= b'0' && bs[p] <= b'9'
        decreases n - p
    {
        p += 1usize;
    }
    let Option::Some(vid) = c_parse_u32_bytes(bs, 2usize, p) else {
        return Option::None;
    };
    if p + 3usize >= n || bs[p] != b' ' || bs[p + 1usize] != b'=' || bs[p + 2usize] != b' ' {
        return Option::None;
    }
    let rhs_lo = p + 3usize;
    let rhs_hi = n - 1usize;
    for i in rhs_lo..rhs_hi {
        if bs[i] == b';' || bs[i] == b'{' || bs[i] == b'}' {
            return Option::None;
        }
    }
    Option::Some((vid, rhs_lo, rhs_hi))
}

/// Checks if `bs[lo..hi]` is `"v<B>"`, `"(u8 *)v<B>"`, `"(u8 *)&v<B>"`, `"((u8 *)v<B>)"`,
/// `"((u8 *)&v<B>)"`, or `"p<N>"`.
/// Returns `Option::Some((kind, id))` where kind `1`=`vB`, `2`=`(u8 *)vB`, `3`=`(u8 *)&vB`, `4`=`pN`.
fn c_classify_pure_alias_rhs(bs: &[u8], lo: usize, hi: usize) -> Option<(u8, u32)> {
    if lo >= hi {
        return Option::None;
    }
    if bs[lo] == b'v' {
        if let Option::Some(id) = c_parse_u32_bytes(bs, lo + 1usize, hi) {
            return Option::Some((1u8, id));
        }
    }
    if bs[lo] == b'p' {
        if let Option::Some(id) = c_parse_u32_bytes(bs, lo + 1usize, hi) {
            return Option::Some((4u8, id));
        }
    }
    let mut s = lo;
    let mut e = hi;
    if e - s >= 2usize && bs[s] == b'(' && bs[e - 1usize] == b')' && bs[s + 1usize] == b'(' {
        s += 1usize;
        e -= 1usize;
    }
    let len = e - s;
    // "(u8 *)v" = 7 bytes + digits
    if len >= 8usize
        && bs[s] == b'('
        && bs[s + 1usize] == b'u'
        && bs[s + 2usize] == b'8'
        && bs[s + 3usize] == b' '
        && bs[s + 4usize] == b'*'
        && bs[s + 5usize] == b')'
    {
        if bs[s + 6usize] == b'v' {
            if let Option::Some(id) = c_parse_u32_bytes(bs, s + 7usize, e) {
                return Option::Some((2u8, id));
            }
        }
        if len >= 9usize && bs[s + 6usize] == b'&' && bs[s + 7usize] == b'v' {
            if let Option::Some(id) = c_parse_u32_bytes(bs, s + 8usize, e) {
                return Option::Some((3u8, id));
            }
        }
    }
    Option::None
}

fn c_decl_c_type_bucket(tys: &MonoTyArena, d: CDecl) -> usize {
    if d.kind == DECL_PTR {
        8usize
    } else if d.kind == DECL_SCALAR {
        c_scalar_decl_bucket(tys, d.ty_id)
    } else {
        99usize
    }
}

fn c_bytes_starts_with(bs: &[u8], lo: usize, hi: usize, pref: &[u8]) -> bool {
    if hi - lo < pref.len() {
        return false;
    }
    for i in 0usize..pref.len() {
        if bs[lo + i] != pref[i] {
            return false;
        }
    }
    true
}

/// Returns true iff `bs[lo..hi]` is guaranteed side-effect-free (no memory writes, no traps, no calls
/// other than pure pointer arithmetic / casts / wrapping arithmetic).
fn c_rhs_is_pure_expr(bs: &[u8], lo: usize, hi: usize) -> bool {
    if lo >= hi {
        return false;
    }
    let mut i = lo;
    while i < hi
        decreases hi - i
    {
        let c = bs[i];
        let is_start = (c >= b'A' && c <= b'Z') || (c >= b'a' && c <= b'z') || c == b'_';
        if is_start {
            let s = i;
            i += 1usize;
            while i < hi && c_is_ident_byte(bs[i])
                decreases hi - i
            {
                i += 1usize;
            }
            if c_bytes_starts_with(bs, s, i, b"tl_") {
                let ok = c_bytes_starts_with(bs, s, i, b"tl_ptr_")
                    || c_bytes_starts_with(bs, s, i, b"tl_usize")
                    || c_bytes_starts_with(bs, s, i, b"tl_u8_to_i8")
                    || c_bytes_starts_with(bs, s, i, b"tl_u16_to_i16")
                    || c_bytes_starts_with(bs, s, i, b"tl_u32_to_i32")
                    || c_bytes_starts_with(bs, s, i, b"tl_u64_to_i64")
                    || c_bytes_starts_with(bs, s, i, b"tl_wadd_")
                    || c_bytes_starts_with(bs, s, i, b"tl_wsub_")
                    || c_bytes_starts_with(bs, s, i, b"tl_wmul_")
                    || c_bytes_starts_with(bs, s, i, b"tl_and_")
                    || c_bytes_starts_with(bs, s, i, b"tl_or_")
                    || c_bytes_starts_with(bs, s, i, b"tl_xor_")
                    || c_bytes_starts_with(bs, s, i, b"tl_wshl_")
                    || c_bytes_starts_with(bs, s, i, b"tl_wshr_")
                    || c_bytes_starts_with(bs, s, i, b"tl_wneg_")
                    || c_bytes_starts_with(bs, s, i, b"tl_bnot_");
                if !ok {
                    return false;
                }
            } else if i < hi && bs[i] == b'(' {
                // Any non-`tl_` function call is disallowed
                return false;
            }
        } else {
            i += 1usize;
        }
    }
    true
}

fn c_rhs_needs_parens(bs: &[u8], lo: usize, hi: usize) -> bool {
    if lo >= hi {
        return false;
    }
    if c_classify_pure_alias_rhs(bs, lo, hi).is_some() {
        return false;
    }
    if bs[lo] == b'(' && bs[hi - 1usize] == b')' {
        let mut depth: i32 = 0i32;
        let mut wraps_all = true;
        for i in lo..hi {
            if bs[i] == b'(' { depth += 1i32; }
            else if bs[i] == b')' {
                depth -= 1i32;
                if depth == 0i32 && i + 1usize < hi {
                    wraps_all = false;
                    break;
                }
            }
        }
        if wraps_all {
            return false;
        }
    }
    // Single function call like `tl_ptr_add(...)`
    if c_is_ident_byte(bs[lo]) && bs[hi - 1usize] == b')' {
        let mut p = lo;
        while p < hi && c_is_ident_byte(bs[p])
            decreases hi - p
        {
            p += 1usize;
        }
        if p < hi && bs[p] == b'(' {
            let mut depth: i32 = 0i32;
            let mut wraps_all = true;
            for i in p..hi {
                if bs[i] == b'(' { depth += 1i32; }
                else if bs[i] == b')' {
                    depth -= 1i32;
                    if depth == 0i32 && i + 1usize < hi {
                        wraps_all = false;
                        break;
                    }
                }
            }
            if wraps_all {
                return false;
            }
        }
    }
    // Simple integer literal like `0u`, `1UL`, `42UL`
    if bs[lo] >= b'0' && bs[lo] <= b'9' {
        let mut all_lit = true;
        for i in lo..hi {
            if !c_is_ident_byte(bs[i]) {
                all_lit = false;
                break;
            }
        }
        if all_lit {
            return false;
        }
    }
    true
}

fn c_is_noop_memmove_line(bs: &[u8]) -> bool {
    // Matches " tl_memmove(A, B, ...);" where A == B
    let prefix = b" tl_memmove(";
    if bs.len() <= prefix.len() + 4usize {
        return false;
    }
    for i in 0usize..prefix.len() {
        if bs[i] != prefix[i] {
            return false;
        }
    }
    let a_lo = prefix.len();
    let mut depth: u32 = 0u32;
    let mut c1: Option<usize> = Option::None;
    let mut c2: Option<usize> = Option::None;
    for i in a_lo..bs.len() {
        let b = bs[i];
        if b == b'(' {
            depth += 1u32;
        } else if b == b')' {
            if depth == 0u32 {
                break;
            }
            depth -= 1u32;
        } else if b == b',' && depth == 0u32 {
            if c1.is_none() {
                c1 = Option::Some(i);
            } else {
                c2 = Option::Some(i);
                break;
            }
        }
    }
    let (Option::Some(p1), Option::Some(p2)) = (c1, c2) else {
        return false;
    };
    let mut b_lo = p1 + 1usize;
    while b_lo < p2 && bs[b_lo] == b' '
        decreases p2 - b_lo
    {
        b_lo += 1usize;
    }
    let a_len = p1 - a_lo;
    let b_len = p2 - b_lo;
    if a_len == 0usize || a_len != b_len {
        return false;
    }
    for i in 0usize..a_len {
        if bs[a_lo + i] != bs[b_lo + i] {
            return false;
        }
    }
    true
}

/// True when `bs[lo..hi]` reads a variable whose address is taken (`&vN` names only the address),
/// so that a later call or store may change what the expression yields.
fn c_rhs_reads_addr_taken_var(bs: &[u8], lo: usize, hi: usize, addr_taken: &Vec<bool>) -> bool {
    let mut i = lo;
    while i < hi
        decreases hi - i
    {
        if bs[i] == b'v' && (i == lo || (!c_is_ident_byte(bs[i - 1usize]) && bs[i - 1usize] != b'&')) {
            let mut j = i + 1usize;
            while j < hi && bs[j] >= b'0' && bs[j] <= b'9'
                decreases hi - j
            {
                j += 1usize;
            }
            if j > i + 1usize && (j == hi || !c_is_ident_byte(bs[j])) {
                if let Option::Some(vid) = c_parse_u32_bytes(bs, i + 1usize, j) {
                    if (vid as usize) < addr_taken.len() && addr_taken[vid as usize] {
                        return true;
                    }
                }
            }
            i = j;
        } else {
            i += 1usize;
        }
    }
    false
}

fn c_scan_line_var_tokens(bs: &[u8], lo: usize, hi: usize, counts: &mut Vec<u32>, addr_taken: &mut Vec<bool>) {
    let n_decls = counts.len();
    let mut i = lo;
    while i < hi
        decreases hi - i
    {
        if bs[i] == b'v' && (i == lo || !c_is_ident_byte(bs[i - 1usize])) {
            let mut j = i + 1usize;
            while j < hi && bs[j] >= b'0' && bs[j] <= b'9'
                decreases hi - j
            {
                j += 1usize;
            }
            if j > i + 1usize && (j == hi || !c_is_ident_byte(bs[j])) {
                if let Option::Some(vid) = c_parse_u32_bytes(bs, i + 1usize, j) {
                    let idx = vid as usize;
                    if idx < n_decls {
                        let cur = counts[idx];
                        counts.update(idx, |c| { *c = cur + 1u32; });
                        if i > lo && bs[i - 1usize] == b'&' {
                            addr_taken.update(idx, |a| { *a = true; });
                        }
                    }
                }
            }
            i = j;
        } else {
            i += 1usize;
        }
    }
}

/// If `line` is a single simple statement (no `{`, `}`, label, or multi-`;`) that references `target_vid`
/// exactly once (not at LHS of assignment and not preceded by `&`), returns a new String with that
/// occurrence replaced by `repl`.
fn c_try_subst_single_var_in_line(line: &str, target_vid: u32, repl: &str) -> Option<String> with Alloc {
    let bs = line.as_bytes();
    let n = bs.len();
    if n < 3usize || bs[0usize] != b' ' || bs[n - 1usize] != b';' {
        return Option::None;
    }
    for i in 0usize..(n - 1usize) {
        if bs[i] == b';' || bs[i] == b'{' || bs[i] == b'}' {
            return Option::None;
        }
    }
    let lhs_vid_opt = match c_parse_simple_var_assign(bs) {
        Option::Some((lv, _, _)) => Option::Some(lv),
        Option::None => Option::None,
    };
    if let Option::Some(lv) = lhs_vid_opt {
        if lv == target_vid {
            return Option::None;
        }
    }
    let mut found_pos: Option<(usize, usize)> = Option::None;
    let mut i: usize = 0usize;
    while i < n
        decreases n - i
    {
        if bs[i] == b'v' && (i == 0usize || !c_is_ident_byte(bs[i - 1usize])) {
            let mut j = i + 1usize;
            while j < n && bs[j] >= b'0' && bs[j] <= b'9'
                decreases n - j
            {
                j += 1usize;
            }
            if j > i + 1usize && (j == n || !c_is_ident_byte(bs[j])) {
                if let Option::Some(vid) = c_parse_u32_bytes(bs, i + 1usize, j) {
                    if vid == target_vid {
                        if i > 0usize && bs[i - 1usize] == b'&' {
                            return Option::None;
                        }
                        if found_pos.is_some() {
                            return Option::None;
                        }
                        found_pos = Option::Some((i, j));
                    }
                }
            }
            i = j;
        } else {
            i += 1usize;
        }
    }
    let Option::Some((p_lo, p_hi)) = found_pos else {
        return Option::None;
    };
    let mut out = String::with_capacity(n + repl.len());
    for k in 0usize..p_lo {
        out.push(bs[k] as char);
    }
    out.push_str(repl);
    for k in p_hi..n {
        out.push(bs[k] as char);
    }
    Option::Some(out)
}

fn c_scalar_decl_bucket(tys: &MonoTyArena, ty_id: u32) -> usize {
    match tys.get(ty_id) {
        MonoTy::Bool | MonoTy::U8 => 0usize,
        MonoTy::I8 => 1usize,
        MonoTy::U16 => 2usize,
        MonoTy::I16 => 3usize,
        MonoTy::U32 | MonoTy::Char => 4usize,
        MonoTy::I32 => 5usize,
        MonoTy::U64 | MonoTy::Usize => 6usize,
        MonoTy::I64 | MonoTy::Isize => 7usize,
        MonoTy::Ref(_) | MonoTy::MutRef(_) | MonoTy::Ptr(_) | MonoTy::MutPtr(_) => 8usize,
        _ => 6usize,
    }
}

fn emit_grouped_var_decls(out: &mut String, ty_prefix: &str, star_each: bool, init_zero: bool, ids: &Vec<u32>, per_line: usize) with Alloc {
    let n = ids.len();
    let mut i: usize = 0usize;
    while i < n
        decreases n - i
    {
        out.push(' ');
        out.push_str(ty_prefix);
        out.push(' ');
        let lim = if i + per_line < n { i + per_line } else { n };
        for k in i..lim {
            if k > i {
                out.push(',');
            }
            if star_each {
                out.push('*');
            }
            c_push_var(out, ids[k]);
            if init_zero {
                out.push_str("=0");
            }
        }
        out.push_str(";\n");
        i = lim;
    }
}

fn c_rhs_has_any_var_or_param(bs: &[u8], lo: usize, hi: usize) -> bool {
    let mut i = lo;
    while i < hi
        decreases hi - i
    {
        if (bs[i] == b'v' || bs[i] == b'p') && (i == lo || !c_is_ident_byte(bs[i - 1usize])) {
            let mut j = i + 1usize;
            while j < hi && bs[j] >= b'0' && bs[j] <= b'9'
                decreases hi - j
            {
                j += 1usize;
            }
            if j > i + 1usize && (j == hi || !c_is_ident_byte(bs[j])) {
                return true;
            }
            i = j;
        } else {
            i += 1usize;
        }
    }
    false
}

fn c_subst_global_vars_in_line(line: &str, gsubst: &Vec<String>) -> String with Alloc {
    let bs = line.as_bytes();
    let n = bs.len();
    let nd = gsubst.len();
    let mut changed = false;
    let mut out = String::new();
    let mut last_copied: usize = 0usize;
    let mut i: usize = 0usize;
    while i < n
        decreases n - i
    {
        if bs[i] == b'v' && (i == 0usize || !c_is_ident_byte(bs[i - 1usize])) {
            let mut j = i + 1usize;
            while j < n && bs[j] >= b'0' && bs[j] <= b'9'
                decreases n - j
            {
                j += 1usize;
            }
            if j > i + 1usize && (j == n || !c_is_ident_byte(bs[j])) {
                if let Option::Some(vid) = c_parse_u32_bytes(bs, i + 1usize, j) {
                    let vidx = vid as usize;
                    if vidx < nd && !gsubst[vidx].is_empty() {
                        if !changed {
                            out = String::with_capacity(n + 32usize);
                            changed = true;
                        }
                        for k in last_copied..i {
                            out.push(bs[k] as char);
                        }
                        out.push_str(gsubst[vidx].as_str());
                        last_copied = j;
                    }
                }
            }
            i = j;
        } else {
            i += 1usize;
        }
    }
    if !changed {
        return String::from_str(line);
    }
    for k in last_copied..n {
        out.push(bs[k] as char);
    }
    out
}

fn c_line_is_lbl_id(bs: &[u8]) -> Option<u32> {
    let n = bs.len();
    if n >= 4usize && bs[0usize] == b'L' && bs[n - 3usize] == b':' && bs[n - 2usize] == b' ' && bs[n - 1usize] == b';' {
        c_parse_u32_bytes(bs, 1usize, n - 3usize)
    } else {
        Option::None
    }
}

fn c_line_is_uncond_goto_id(bs: &[u8]) -> Option<u32> {
    let n = bs.len();
    if n >= 8usize
        && bs[0usize] == b' '
        && bs[1usize] == b'g'
        && bs[2usize] == b'o'
        && bs[3usize] == b't'
        && bs[4usize] == b'o'
        && bs[5usize] == b' '
        && bs[6usize] == b'L'
        && bs[n - 1usize] == b';'
    {
        c_parse_u32_bytes(bs, 7usize, n - 1usize)
    } else {
        Option::None
    }
}

fn c_line_is_simple_return(bs: &[u8]) -> bool {
    bs.len() >= 8usize
        && bs[0usize] == b' '
        && bs[1usize] == b'r'
        && bs[2usize] == b'e'
        && bs[3usize] == b't'
        && bs[4usize] == b'u'
        && bs[5usize] == b'r'
        && bs[6usize] == b'n'
        && (bs[7usize] == b';' || bs[7usize] == b' ')
}

fn c_line_has_var_id(bs: &[u8], target_vid: u32) -> bool {
    let n = bs.len();
    let mut i: usize = 0usize;
    while i < n
        decreases n - i
    {
        if bs[i] == b'v' && (i == 0usize || !c_is_ident_byte(bs[i - 1usize])) {
            let mut j = i + 1usize;
            while j < n && bs[j] >= b'0' && bs[j] <= b'9'
                decreases n - j
            {
                j += 1usize;
            }
            if j > i + 1usize && (j == n || !c_is_ident_byte(bs[j])) {
                if let Option::Some(vid) = c_parse_u32_bytes(bs, i + 1usize, j) {
                    if vid == target_vid {
                        return true;
                    }
                }
            }
            i = j;
        } else {
            i += 1usize;
        }
    }
    false
}

fn c_line_is_bb_barrier(bs: &[u8]) -> bool {
    let n = bs.len();
    if n == 0usize || bs[0usize] == b'L' {
        return true;
    }
    if c_bytes_starts_with(bs, 0usize, n, b" if ")
        || c_bytes_starts_with(bs, 0usize, n, b" goto ")
        || c_bytes_starts_with(bs, 0usize, n, b" return")
        || c_bytes_starts_with(bs, 0usize, n, b" switch")
        || c_bytes_starts_with(bs, 0usize, n, b" case ")
        || c_bytes_starts_with(bs, 0usize, n, b" default:")
        || c_bytes_starts_with(bs, 0usize, n, b" for ")
        || c_bytes_starts_with(bs, 0usize, n, b" while ")
    {
        return true;
    }
    for i in 0usize..n {
        if bs[i] == b'{' || bs[i] == b'}' {
            return true;
        }
    }
    false
}

fn c_compact_body_line_ws(line: &str) -> String with Alloc {
    let bs = line.as_bytes();
    let n = bs.len();
    let mut out = String::with_capacity(n);
    let mut i: usize = 0usize;
    while i < n
        decreases n - i
    {
        if i + 2usize < n && bs[i] == b' ' && bs[i + 1usize] == b'=' && bs[i + 2usize] == b' ' {
            out.push('=');
            i += 3usize;
        } else if i + 3usize < n
            && bs[i] == b' '
            && (bs[i + 1usize] == b'=' || bs[i + 1usize] == b'!' || bs[i + 1usize] == b'<' || bs[i + 1usize] == b'>')
            && bs[i + 2usize] == b'='
            && bs[i + 3usize] == b' '
        {
            out.push(bs[i + 1usize] as char);
            out.push('=');
            i += 4usize;
        } else if i + 1usize < n && bs[i] == b',' && bs[i + 1usize] == b' ' {
            out.push(',');
            i += 2usize;
        } else if i + 5usize < n
            && bs[i] == b'('
            && bs[i + 1usize] == b'u'
            && bs[i + 2usize] == b'8'
            && bs[i + 3usize] == b' '
            && bs[i + 4usize] == b'*'
            && bs[i + 5usize] == b')'
        {
            out.push_str("(u8*)");
            i += 6usize;
        } else if i + 9usize < n
            && bs[i] == b' '
            && bs[i + 1usize] == b'?'
            && bs[i + 2usize] == b' '
            && bs[i + 3usize] == b'1'
            && bs[i + 4usize] == b'u'
            && bs[i + 5usize] == b' '
            && bs[i + 6usize] == b':'
            && bs[i + 7usize] == b' '
            && bs[i + 8usize] == b'0'
            && bs[i + 9usize] == b'u'
        {
            out.push_str("?1u:0u");
            i += 10usize;
        } else if i + 2usize < n && bs[i] == b':' && bs[i + 1usize] == b' ' && bs[i + 2usize] == b';' {
            out.push_str(":;");
            i += 3usize;
        } else if i + 3usize < n && bs[i] == b' ' && bs[i + 1usize] == b'i' && bs[i + 2usize] == b'f' && bs[i + 3usize] == b' ' {
            out.push_str(" if");
            i += 4usize;
        } else if i + 2usize < n && bs[i] == b' ' && bs[i + 1usize] == b'+' && bs[i + 2usize] == b' ' {
            out.push('+');
            i += 3usize;
        } else if i + 2usize < n && bs[i] == b' ' && bs[i + 1usize] == b'*' && bs[i + 2usize] == b' ' {
            out.push('*');
            i += 3usize;
        } else if i + 2usize < n && bs[i] == b' ' && (bs[i + 1usize] == b'<' || bs[i + 1usize] == b'>') && bs[i + 2usize] == b' ' {
            out.push(bs[i + 1usize] as char);
            i += 3usize;
        } else {
            out.push(bs[i] as char);
            i += 1usize;
        }
    }
    out
}

fn render_c_fn_decls_and_body(
    decls: &Vec<CDecl>,
    body: &str,
    next_lbl: u32,
    tys: &MonoTyArena,
) -> String with Alloc {
    let bs = body.as_bytes();
    let n = bs.len();

    // Pass 1: split lines, compact indentation, drop self-assign & noop memmove & dead goto after return
    let mut raw_lines: Vec<String> = Vec::with_capacity(64usize);
    let mut li: usize = 0usize;
    while li < n
        decreases n - li
    {
        let start = li;
        while li < n && bs[li] != 10u8
            decreases n - li
        {
            li += 1usize;
        }
        let end = li;
        if li < n && bs[li] == 10u8 {
            li += 1usize;
        }
        if start == end {
            continue;
        }
        let mut spaces: usize = 0usize;
        while start + spaces < end && bs[start + spaces] == b' '
            decreases end - (start + spaces)
        {
            spaces += 1usize;
        }
        let mut line = String::with_capacity(end - start);
        if spaces >= 4usize {
            let levels = spaces / 4usize;
            for _ in 0usize..levels {
                line.push(' ');
            }
            for k in (start + spaces)..end {
                line.push(bs[k] as char);
            }
        } else {
            for k in start..end {
                line.push(bs[k] as char);
            }
        }
        let lbs = line.as_bytes();
        if c_is_noop_memmove_line(lbs) {
            continue;
        }
        if let Option::Some((vid, r_lo, r_hi)) = c_parse_simple_var_assign(lbs) {
            if let Option::Some((1u8, rhs_vid)) = c_classify_pure_alias_rhs(lbs, r_lo, r_hi) {
                if vid == rhs_vid {
                    continue;
                }
            }
        }
        // Drop unreachable `goto L..;` immediately after a `return` line
        if raw_lines.len() > 0usize
            && c_line_is_uncond_goto_id(lbs).is_some()
            && c_line_is_simple_return(raw_lines[raw_lines.len() - 1usize].as_bytes())
        {
            continue;
        }
        raw_lines.push(line);
    }

    // Pass 2: count writes & reads per declared variable, then fold function-invariant
    // prologue param copies (`vA = pN;`) and pure single-write constants (`vA = 10u;`).
    let n_decls = decls.len();
    let mut writes: Vec<u32> = Vec::with_capacity(n_decls);
    let mut reads: Vec<u32> = Vec::with_capacity(n_decls);
    let mut addr_taken: Vec<bool> = Vec::with_capacity(n_decls);
    for i in 0usize..n_decls {
        writes.push(0u32);
        reads.push(0u32);
        addr_taken.push(decls[i].is_addr_taken);
    }
    for i in 0usize..raw_lines.len() {
        let lbs = raw_lines[i].as_bytes();
        if let Option::Some((vid, r_lo, r_hi)) = c_parse_simple_var_assign(lbs) {
            if (vid as usize) < n_decls {
                let cur = writes[vid as usize];
                writes.update(vid as usize, |w| { *w = cur + 1u32; });
            }
            c_scan_line_var_tokens(lbs, r_lo, r_hi, &mut reads, &mut addr_taken);
        } else {
            c_scan_line_var_tokens(lbs, 0usize, lbs.len(), &mut reads, &mut addr_taken);
        }
    }

    let mut gsubst: Vec<String> = Vec::with_capacity(n_decls);
    for _ in 0usize..n_decls {
        gsubst.push(String::new());
    }
    let mut any_gsubst = false;
    let mut seen_label = false;
    let mut lines: Vec<String> = Vec::with_capacity(raw_lines.len());
    for i in 0usize..raw_lines.len() {
        let lbs = raw_lines[i].as_bytes();
        if lbs.len() > 0usize && lbs[0usize] == b'L' {
            seen_label = true;
        }
        let mut dropped_for_gsubst = false;
        if let Option::Some((vid, r_lo, r_hi)) = c_parse_simple_var_assign(lbs) {
            let vidx = vid as usize;
            if vidx < n_decls
                && !addr_taken[vidx]
                && writes[vidx] == 1u32
                && reads[vidx] > 0u32
                && (decls[vidx].kind == DECL_SCALAR || decls[vidx].kind == DECL_PTR)
            {
                let mut is_inv = false;
                if !seen_label {
                    if let Option::Some((4u8, _)) = c_classify_pure_alias_rhs(lbs, r_lo, r_hi) {
                        if decls[vidx].kind == DECL_SCALAR {
                            is_inv = true;
                        }
                    }
                }
                if !is_inv
                    && (r_hi - r_lo) <= 28usize
                    && !c_rhs_has_any_var_or_param(lbs, r_lo, r_hi)
                    && c_rhs_is_pure_expr(lbs, r_lo, r_hi)
                {
                    is_inv = true;
                }
                if is_inv {
                    let mut rhs = String::with_capacity(r_hi - r_lo + 2usize);
                    let need_p = c_rhs_needs_parens(lbs, r_lo, r_hi);
                    if need_p { rhs.push('('); }
                    for k in r_lo..r_hi {
                        rhs.push(lbs[k] as char);
                    }
                    if need_p { rhs.push(')'); }
                    gsubst.update(vidx, |s| { *s = rhs; });
                    any_gsubst = true;
                    dropped_for_gsubst = true;
                }
            }
        }
        if !dropped_for_gsubst {
            lines.push(raw_lines[i].clone());
        }
    }
    if any_gsubst {
        for i in 0usize..lines.len() {
            let nl = c_subst_global_vars_in_line(lines[i].as_str(), &gsubst);
            lines.update(i, |s| { *s = nl; });
        }
    }

    // Pass 3: single-pass peephole (dead writes, adjacent return/assign/if fold, and 8-line BB pure-expr fold)
    let mut kept: Vec<String> = Vec::with_capacity(lines.len());
    let mut idx: usize = 0usize;
    while idx < lines.len()
        decreases lines.len() - idx
    {
        let mut handled = false;
        let cur_line = lines[idx].clone();
        let lbs = cur_line.as_bytes();
        let assign_info = c_parse_simple_var_assign(lbs);
        if let Option::Some((vid, r_lo, r_hi)) = assign_info {
            let vidx = vid as usize;
            if vidx < n_decls && !addr_taken[vidx]
                && (decls[vidx].kind == DECL_SCALAR || decls[vidx].kind == DECL_PTR)
            {
                let mut rhs = String::with_capacity(r_hi - r_lo);
                let mut rhs_has_call = false;
                for k in r_lo..r_hi {
                    let b = lbs[k];
                    if b == b'(' {
                        rhs_has_call = true;
                    }
                    rhs.push(b as char);
                }

                // 3a. Unused-but-set variable write (`reads == 0`)
                if reads[vidx] == 0u32 {
                    if rhs_has_call {
                        let mut void_stmt = String::with_capacity(rhs.len() + 12usize);
                        void_stmt.push_str(" (void)(");
                        void_stmt.push_str(rhs.as_str());
                        void_stmt.push_str(");");
                        kept.push(void_stmt);
                    }
                    handled = true;
                    idx += 1usize;
                } else if writes[vidx] == 1u32 && reads[vidx] == 1u32 && (idx + 1usize) < lines.len() {
                    let next_owned = lines[idx + 1usize].clone();
                    let next_s = next_owned.as_str();
                    let next_bs = next_s.as_bytes();
                    // 3b. Adjacent `vA = <rhs>;` -> `return vA;`
                    let mut exp_ret = String::with_capacity(16usize);
                    exp_ret.push_str(" return ");
                    c_push_var(&mut exp_ret, vid);
                    exp_ret.push(';');
                    if next_s == exp_ret.as_str() {
                        let mut merged = String::with_capacity(rhs.len() + 10usize);
                        merged.push_str(" return ");
                        merged.push_str(rhs.as_str());
                        merged.push(';');
                        kept.push(merged);
                        handled = true;
                        idx += 2usize;
                    } else if next_s.len() + rhs.len() <= 240usize {
                        // 3c. Adjacent `vA = <any_rhs>;` -> `vB = vA;` or `if ((vA) == 0u) goto L;` or `if ((vA) != 0u) goto L;`
                        let mut adj_any_ok = false;
                        if let Option::Some((bvid, nr_lo, nr_hi)) = c_parse_simple_var_assign(next_bs) {
                            if let Option::Some((1u8, rv)) = c_classify_pure_alias_rhs(next_bs, nr_lo, nr_hi) {
                                let bidx = bvid as usize;
                                if rv == vid
                                    && bidx < n_decls
                                    && c_decl_c_type_bucket(tys, decls[vidx])
                                        == c_decl_c_type_bucket(tys, decls[bidx])
                                {
                                    adj_any_ok = true;
                                }
                            }
                        } else if c_bytes_starts_with(next_bs, 0usize, next_bs.len(), b" if ((") {
                            let mut pat_eq = String::with_capacity(24usize);
                            pat_eq.push_str(" if ((");
                            c_push_var(&mut pat_eq, vid);
                            pat_eq.push_str(") == 0u) goto ");
                            let mut pat_ne = String::with_capacity(24usize);
                            pat_ne.push_str(" if ((");
                            c_push_var(&mut pat_ne, vid);
                            pat_ne.push_str(") != 0u) goto ");
                            if c_bytes_starts_with(next_bs, 0usize, next_bs.len(), pat_eq.as_bytes())
                                || c_bytes_starts_with(next_bs, 0usize, next_bs.len(), pat_ne.as_bytes())
                            {
                                adj_any_ok = true;
                            }
                        }
                        if adj_any_ok {
                            let repl = if c_rhs_needs_parens(lbs, r_lo, r_hi) {
                                let mut w = String::with_capacity(rhs.len() + 2usize);
                                w.push('(');
                                w.push_str(rhs.as_str());
                                w.push(')');
                                w
                            } else {
                                rhs.clone()
                            };
                            if let Option::Some(new_next) =
                                c_try_subst_single_var_in_line(next_s, vid, repl.as_str())
                            {
                                lines.update(idx + 1usize, |s| { *s = new_next; });
                                handled = true;
                                idx += 1usize;
                            }
                        }
                    }

                    // 3d. Straight-line basic-block lookahead (up to 8 lines) for pure expr / alias
                    if !handled {
                        let mut is_pure = false;
                        if let Option::Some((akind, aid)) = c_classify_pure_alias_rhs(lbs, r_lo, r_hi) {
                            if akind == 2u8 || akind == 3u8 {
                                is_pure = c_decl_c_type_bucket(tys, decls[vidx]) == 8usize;
                            } else if akind == 1u8 {
                                let bidx = aid as usize;
                                is_pure = bidx < n_decls
                                    && c_decl_c_type_bucket(tys, decls[vidx])
                                        == c_decl_c_type_bucket(tys, decls[bidx]);
                            } else {
                                is_pure = true;
                            }
                        } else if c_rhs_is_pure_expr(lbs, r_lo, r_hi) {
                            is_pure = true;
                        }
                        if is_pure {
                            let repl = if c_rhs_needs_parens(lbs, r_lo, r_hi) {
                                let mut w = String::with_capacity(rhs.len() + 2usize);
                                w.push('(');
                                w.push_str(rhs.as_str());
                                w.push(')');
                                w
                            } else {
                                rhs.clone()
                            };
                            // A call or store in between may write a variable through its address;
                            // only the very next line is then safe.
                            let span_k = if c_rhs_reads_addr_taken_var(lbs, r_lo, r_hi, &addr_taken) {
                                2usize
                            } else {
                                9usize
                            };
                            let max_k = if idx + span_k < lines.len() { idx + span_k } else { lines.len() };
                            let mut k = idx + 1usize;
                            while k < max_k
                                decreases max_k - k
                            {
                                let k_owned = lines[k].clone();
                                let kbs = k_owned.as_bytes();
                                if c_line_has_var_id(kbs, vid) {
                                    if k_owned.len() + repl.len() <= 240usize {
                                        if let Option::Some(new_k) =
                                            c_try_subst_single_var_in_line(k_owned.as_str(), vid, repl.as_str())
                                        {
                                            lines.update(k, |s| { *s = new_k; });
                                            handled = true;
                                            idx += 1usize;
                                        }
                                    }
                                    break;
                                }
                                if c_line_is_bb_barrier(kbs) {
                                    break;
                                }
                                if let Option::Some((wvid, _, _)) = c_parse_simple_var_assign(kbs) {
                                    if c_line_has_var_id(rhs.as_bytes(), wvid) {
                                        break;
                                    }
                                }
                                k += 1usize;
                            }
                        }
                    }
                }
            }
        }
        if !handled {
            kept.push(cur_line);
            idx += 1usize;
        }
    }

    // Pass 4: drop fallthrough `goto L<k>;` when next line is `L<k>: ;`, then drop dead labels
    let mut kept2: Vec<String> = Vec::with_capacity(kept.len());
    for i in 0usize..kept.len() {
        if i + 1usize < kept.len() {
            if let Option::Some(gl) = c_line_is_uncond_goto_id(kept[i].as_bytes()) {
                if let Option::Some(nl) = c_line_is_lbl_id(kept[i + 1usize].as_bytes()) {
                    if gl == nl {
                        continue;
                    }
                }
            }
        }
        kept2.push(kept[i].clone());
    }

    let mut lbl_used: Vec<bool> = Vec::with_capacity(next_lbl as usize);
    for _ in 0u32..next_lbl {
        lbl_used.push(false);
    }
    for i in 0usize..kept2.len() {
        let lbs = kept2[i].as_bytes();
        let ln = lbs.len();
        let mut p: usize = 0usize;
        while p + 6usize < ln
            decreases ln - p
        {
            if lbs[p] == b'g'
                && lbs[p + 1usize] == b'o'
                && lbs[p + 2usize] == b't'
                && lbs[p + 3usize] == b'o'
                && lbs[p + 4usize] == b' '
                && lbs[p + 5usize] == b'L'
            {
                let mut j = p + 6usize;
                while j < ln && lbs[j] >= b'0' && lbs[j] <= b'9'
                    decreases ln - j
                {
                    j += 1usize;
                }
                if let Option::Some(lid) = c_parse_u32_bytes(lbs, p + 6usize, j) {
                    if (lid as usize) < lbl_used.len() {
                        lbl_used.update(lid as usize, |u| { *u = true; });
                    }
                }
                p = j;
            } else {
                p += 1usize;
            }
        }
    }

    let mut final_lines: Vec<String> = Vec::with_capacity(kept2.len());
    for i in 0usize..kept2.len() {
        if let Option::Some(lid) = c_line_is_lbl_id(kept2[i].as_bytes()) {
            if (lid as usize) < lbl_used.len() && !lbl_used[lid as usize] {
                continue;
            }
        }
        final_lines.push(kept2[i].clone());
    }

    // Pass 5: final scan of surviving lines to find actually referenced `vK` decls
    let mut final_counts: Vec<u32> = Vec::with_capacity(n_decls);
    let mut dummy_at: Vec<bool> = Vec::with_capacity(n_decls);
    for _ in 0usize..n_decls {
        final_counts.push(0u32);
        dummy_at.push(false);
    }
    let mut body_bytes_est: usize = 0usize;
    for i in 0usize..final_lines.len() {
        let lbs = final_lines[i].as_bytes();
        body_bytes_est += lbs.len() + 1usize;
        c_scan_line_var_tokens(lbs, 0usize, lbs.len(), &mut final_counts, &mut dummy_at);
    }

    let mut b_u8: Vec<u32> = Vec::new();
    let mut b_i8: Vec<u32> = Vec::new();
    let mut b_u16: Vec<u32> = Vec::new();
    let mut b_i16: Vec<u32> = Vec::new();
    let mut b_u32: Vec<u32> = Vec::new();
    let mut b_i32: Vec<u32> = Vec::new();
    let mut b_u64: Vec<u32> = Vec::new();
    let mut b_i64: Vec<u32> = Vec::new();
    let mut b_ptr: Vec<u32> = Vec::new();
    let mut b_agg: Vec<(u32, u32)> = Vec::new();
    let mut b_eff: Vec<u32> = Vec::new();
    let mut b_fail: Vec<u32> = Vec::new();

    for i in 0usize..n_decls {
        if final_counts[i] == 0u32 {
            continue;
        }
        let vid = u32::truncate(i);
        let d = decls[i];
        if d.kind == DECL_SCALAR {
            let b = c_scalar_decl_bucket(tys, d.ty_id);
            if b == 0usize { b_u8.push(vid); }
            else if b == 1usize { b_i8.push(vid); }
            else if b == 2usize { b_u16.push(vid); }
            else if b == 3usize { b_i16.push(vid); }
            else if b == 4usize { b_u32.push(vid); }
            else if b == 5usize { b_i32.push(vid); }
            else if b == 6usize { b_u64.push(vid); }
            else if b == 7usize { b_i64.push(vid); }
            else { b_ptr.push(vid); }
        } else if d.kind == DECL_PTR {
            b_ptr.push(vid);
        } else if d.kind == DECL_AGG {
            b_agg.push((vid, d.words));
        } else if d.kind == DECL_EFF_FRAME {
            b_eff.push(vid);
        } else if d.kind == DECL_FAIL_FRAME {
            b_fail.push(vid);
        }
    }

    let mut out = String::with_capacity(n_decls * 8usize + body_bytes_est + 32usize);
    emit_grouped_var_decls(&mut out, "u8", false, true, &b_u8, 16usize);
    emit_grouped_var_decls(&mut out, "i8", false, true, &b_i8, 16usize);
    emit_grouped_var_decls(&mut out, "u16", false, true, &b_u16, 16usize);
    emit_grouped_var_decls(&mut out, "i16", false, true, &b_i16, 16usize);
    emit_grouped_var_decls(&mut out, "u32", false, true, &b_u32, 16usize);
    emit_grouped_var_decls(&mut out, "i32", false, true, &b_i32, 16usize);
    emit_grouped_var_decls(&mut out, "u64", false, true, &b_u64, 16usize);
    emit_grouped_var_decls(&mut out, "i64", false, true, &b_i64, 16usize);
    emit_grouped_var_decls(&mut out, "u8", true, true, &b_ptr, 16usize);
    let n_agg = b_agg.len();
    let mut ai: usize = 0usize;
    while ai < n_agg
        decreases n_agg - ai
    {
        out.push_str(" u64 ");
        let lim = if ai + 12usize < n_agg { ai + 12usize } else { n_agg };
        for k in ai..lim {
            if k > ai {
                out.push(',');
            }
            c_push_var(&mut out, b_agg[k].0);
            out.push('[');
            mono_push_u32_dec(&mut out, b_agg[k].1);
            out.push(']');
        }
        out.push_str(";\n");
        ai = lim;
    }
    emit_grouped_var_decls(&mut out, "tl_eff_frame", false, false, &b_eff, 12usize);
    emit_grouped_var_decls(&mut out, "tl_fail_frame", false, false, &b_fail, 12usize);

    for i in 0usize..final_lines.len() {
        let cl = c_compact_body_line_ws(final_lines[i].as_str());
        out.push_str(cl.as_str());
        out.push('\n');
    }
    out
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
            let Option::Some(raw) = lit.value_u64 else {
                return Option::None;
            };
            if *neg { Option::Some(0u64.wrapping_sub(raw)) } else { Option::Some(raw) }
        }
        RangeEndAst::Char(c, _) => Option::Some((*c as u32) as u64),
        RangeEndAst::Byte(b, _) => Option::Some(*b as u64),
        RangeEndAst::Path(tp) => {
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

fn project_val_field(
    ctx: &mut CFnCtx,
    mod_st: &mut CModule,
    prog: &MonoProgram,
    base: CVal,
    foff: u32,
    fty: u32,
) -> CVal with Alloc + div {
    if c_ty_kind(prog, &mut mod_st.wl.tys, fty) == CK_ZST {
        return CVal { ty: fty, rep: VAL_ZST, var_id: 0u32, is_lval: base.is_lval, is_never: false };
    }
    let ba = ctx.addr_of_val(base);
    let pid = ctx.alloc_ptr_var();
    ctx.body.push_str("    ");
    c_push_var(&mut ctx.body, pid);
    if foff == 0u32 {
        ctx.body.push_str(" = ");
        ctx.body.push_str(ba.as_str());
        ctx.body.push_str(";\n");
    } else {
        ctx.body.push_str(" = tl_ptr_add(");
        ctx.body.push_str(ba.as_str());
        ctx.body.push_str(", ");
        mono_push_u32_dec(&mut ctx.body, foff);
        ctx.body.push_str("UL);\n");
    }
    CVal { ty: fty, rep: VAL_PTR, var_id: pid, is_lval: base.is_lval, is_never: false }
}

fn deref_val_once(ctx: &mut CFnCtx, mod_st: &mut CModule, prog: &MonoProgram, val: CVal, inner_ty: u32) -> CVal with Alloc + div {
    let pe = ctx.load_scalar_expr(mod_st, prog, val);
    let pid = ctx.alloc_ptr_var();
    ctx.body.push_str("    ");
    c_push_var(&mut ctx.body, pid);
    ctx.body.push_str(" = ");
    ctx.body.push_str(pe.as_str());
    ctx.body.push_str(";\n");
    CVal { ty: inner_ty, rep: VAL_PTR, var_id: pid, is_lval: true, is_never: false }
}

fn peel_ref_for_pat(
    ctx: &mut CFnCtx,
    mod_st: &mut CModule,
    prog: &MonoProgram,
    mut val: CVal,
    mut bind_mode: u8,
) -> (CVal, u8) with Alloc + div {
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
                val = deref_val_once(ctx, mod_st, prog, val, inner);
                bind_mode = bm;
                hops += 1u32;
            }
            Option::None => break,
        }
    }
    (val, bind_mode)
}

fn bind_pat_ident(
    ctx: &mut CFnCtx,
    mod_st: &mut CModule,
    prog: &MonoProgram,
    name: String,
    val: CVal,
    bind_mode: u8,
) with Alloc + div {
    if name.as_str() == "_" || name.is_empty() {
        return;
    }
    if bind_mode == 0u8 || mod_st.wl.tys.is_fat_slice(val.ty) {
        let dst = ctx.alloc_ty_val(mod_st, prog, val.ty);
        ctx.emit_copy_val_to_dst(mod_st, prog, val, dst);
        ctx.bind_local(name, val.ty, dst.rep, dst.var_id);
    } else {
        let ref_ty = if bind_mode == 2u8 {
            mod_st.wl.tys.intern(MonoTy::MutRef(val.ty))
        } else {
            mod_st.wl.tys.intern(MonoTy::Ref(val.ty))
        };
        let vid = ctx.alloc_scalar_var(ref_ty);
        let addr = ctx.addr_of_val(val);
        ctx.body.push_str("    ");
        c_push_var(&mut ctx.body, vid);
        ctx.body.push_str(" = ");
        ctx.body.push_str(addr.as_str());
        ctx.body.push_str(";\n");
        ctx.bind_local(name, ref_ty, VAL_SCALAR, vid);
    }
}

fn emit_tag_check_fail(
    ctx: &mut CFnCtx,
    peeled: CVal,
    cached_tag: Option<u32>,
    discr: u64,
    fail_lbl: Option<u32>,
) with Alloc {
    let Option::Some(fl) = fail_lbl else {
        return;
    };
    ctx.body.push_str("    if (");
    match cached_tag {
        Option::Some(tv) => c_push_var(&mut ctx.body, tv),
        Option::None => {
            let addr = ctx.addr_of_val(peeled);
            ctx.body.push_str("tl_ld_u32(");
            ctx.body.push_str(addr.as_str());
            ctx.body.push(')');
        }
    }
    ctx.body.push_str(" != ");
    mono_push_u64_dec(&mut ctx.body, discr);
    ctx.body.push_str("u) goto ");
    c_push_lbl(&mut ctx.body, fl);
    ctx.body.push_str(";\n");
}

/// Jumps to `fl` unless the `&str` or `&[u8]` at `peeled` holds exactly `bs`.
fn c_emit_bytes_pat(ctx: &mut CFnCtx, mod_st: &mut CModule, peeled: CVal, bs: Vec<u8>, fl: u32) with Alloc + div {
    let is_bytes = peeled.ty == TY_STR
        || match mod_st.wl.tys.get(peeled.ty) {
            MonoTy::Slice(e) | MonoTy::MutSlice(e) => *e == TY_U8,
            _ => false,
        };
    if !is_bytes {
        ctx.set_err("C back end: a string pattern on a value that is not `&str` or `&[u8]`");
        return;
    }
    let blen = bs.len() as u64;
    let addr = ctx.addr_of_val(peeled);
    ctx.body.push_str("    if (tl_ld_u64(");
    ctx.body.push_str(addr.as_str());
    ctx.body.push_str(" + 8) != ");
    mono_push_u64_dec(&mut ctx.body, blen);
    ctx.body.push_str("UL) goto ");
    c_push_lbl(&mut ctx.body, fl);
    ctx.body.push_str(";\n");
    if blen > 0u64 {
        let ro_sym = mod_st.intern_rodata(bs);
        ctx.body.push_str("    if (tl_memcmp(tl_ld_ptr(");
        ctx.body.push_str(addr.as_str());
        ctx.body.push_str("), ");
        ctx.body.push_str(ro_sym.as_str());
        ctx.body.push_str(", ");
        mono_push_u64_dec(&mut ctx.body, blen);
        ctx.body.push_str("u) != 0) goto ");
        c_push_lbl(&mut ctx.body, fl);
        ctx.body.push_str(";\n");
    }
}

/// Lowers a pattern naming a constant, which matches exactly that value. False when `segs` names
/// no constant.
fn c_emit_const_pat(
    ctx: &mut CFnCtx,
    mod_st: &mut CModule,
    prog: &MonoProgram,
    peeled: CVal,
    segs: &Vec<String>,
    fail_lbl: Option<u32>,
) -> bool with Alloc + div {
    let found = match prog.resolve_path_item(ctx.file_idx, segs) {
        Option::Some((cm, cn)) => {
            let fk = join_two(cm.as_str(), cn.as_str());
            if prog.structs.contains_key(&fk) { return false; }
            prog.consts.get(&fk)
        }
        Option::None => Option::None,
    };
    // An import the back end's own `use` walk cannot follow stays refused as a pattern.
    let found = if segs.len() == 1usize && prog.may_import_const(ctx.file_idx, segs[0usize].as_str()) { Option::None } else { found };
    let Option::Some(loc) = found else {
        // A constant not resolved here (imported, local) must not become a catch-all binding.
        let b = segs[0usize].as_bytes();
        let upper = segs.len() == 1usize && b.len() > 0usize && b[0usize] >= b'A' && b[0usize] <= b'Z';
        if upper {
            ctx.set_err("C back end: cannot resolve a pattern name written like a constant");
            return true;
        }
        let imported = segs.len() == 1usize && prog.may_import_const(ctx.file_idx, segs[0usize].as_str());
        if imported { ctx.set_err("C back end: cannot resolve an imported constant used as a pattern"); }
        return imported;
    };
    let (cf, ci) = *loc;
    let Option::Some(it) = prog.file_arena(cf).items.get(ci) else {
        return false;
    };
    let ItemKind::Const(c) = &it.kind else {
        return false;
    };
    let Option::Some(fl) = fail_lbl else {
        ctx.set_err("C back end: a constant pattern where the match cannot fail");
        return true;
    };
    if let Option::Some(cex) = prog.file_arena(cf).exprs.get(c.value) {
        if let ExprKind::Lit(lit) = &cex.kind {
            let csrc = prog.file_src(cf);
            let text = match lit {
                LitAst::Str(sp) | LitAst::RawStr { span: sp, .. } => Option::Some(decode_str_lit_bytes(csrc, *sp)),
                LitAst::ByteStr(sp) => Option::Some(decode_byte_str_lit_bytes(csrc, *sp)),
                _ => Option::None,
            };
            if let Option::Some(bs) = text {
                c_emit_bytes_pat(ctx, mod_st, peeled, bs, fl);
                return true;
            }
        }
    }
    let is_word = match c_cmp_class(mod_st, prog, peeled.ty) { CCmpClass::Word => true, _ => false };
    let empty_t: Vec<(String, u32)> = Vec::new();
    let empty_c: Vec<(String, u64)> = Vec::new();
    // The value is compared at the scrutinee's width, so a constant of another type would wrap.
    if resolve_type_ast(prog, &mut mod_st.wl.tys, cf, c.ty, Option::None, &empty_t, &empty_c) != peeled.ty {
        ctx.set_err("C back end: a constant pattern of another type than the value it matches");
        return true;
    }
    let value = eval_const_item_value(prog, cf, c);
    let Option::Some(cv) = value else {
        ctx.set_err("C back end: cannot evaluate a constant used as a pattern");
        return true;
    };
    if !is_word {
        ctx.set_err("C back end: a constant pattern of this type is not supported");
        return true;
    }
    let se = ctx.load_scalar_expr(mod_st, prog, peeled);
    let ce = c_scalar_const_expr(&mod_st.wl.tys, peeled.ty, cv);
    ctx.body.push_str("    if ((");
    ctx.body.push_str(se.as_str());
    ctx.body.push_str(") != (");
    ctx.body.push_str(ce.as_str());
    ctx.body.push_str(")) goto ");
    c_push_lbl(&mut ctx.body, fl);
    ctx.body.push_str(";\n");
    true
}

/// True when `..` in `elems` cannot be lowered by position: it is bound to a name, or run-time
/// elements follow it.
fn c_rest_shifts(elems: &Vec<PatElem>) -> bool {
    let mut seen_rest = false;
    for i in 0usize..elems.len() {
        match &elems[i] {
            PatElem::Rest { binding, .. } => {
                if binding.is_some() {
                    return true;
                }
                seen_rest = true;
            }
            PatElem::Pat { is_ghost, .. } => {
                if seen_rest && !*is_ghost {
                    return true;
                }
            }
        }
    }
    false
}

fn emit_pat_match(
    ctx: &mut CFnCtx,
    mod_st: &mut CModule,
    prog: &MonoProgram,
    pat_id: PatId,
    val: CVal,
    bind_mode: u8,
    fail_lbl: Option<u32>,
) with Alloc + div {
    let fidx = ctx.file_idx;
    let src = prog.file_src(fidx);
    let arena = prog.file_arena(fidx);
    let cached_top_tag = ctx.match_cached_tag_var;
    ctx.match_cached_tag_var = Option::None;
    let Option::Some(pat) = arena.pats.get(pat_id) else {
        return;
    };
    match &pat.kind {
        PatKind::Wild | PatKind::Error | PatKind::Splice(_) => {}
        PatKind::Ident { is_mut, name, subpat } => {
            let nm = mono_span_ident(src, *name);
            let (peeled, _) = peel_ref_for_pat(ctx, mod_st, prog, val, bind_mode);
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
                emit_tag_check_fail(ctx, peeled, cached_top_tag, discr, fail_lbl);
                return;
            }
            // As name resolution reads it: a plain name that is a constant tests its value.
            if !*is_mut && subpat.is_none() {
                let mut segs: Vec<String> = Vec::with_capacity(1usize);
                segs.push(nm.clone());
                if c_emit_const_pat(ctx, mod_st, prog, peeled, &segs, fail_lbl) {
                    return;
                }
            }
            if let Option::Some(sp) = *subpat {
                emit_pat_match(ctx, mod_st, prog, sp, val, bind_mode, fail_lbl);
            }
            bind_pat_ident(ctx, mod_st, prog, nm, val, bind_mode);
        }
        PatKind::Ref { inner, .. } => {
            let derefed = match mod_st.wl.tys.deref_inner(val.ty) {
                Option::Some(it) => deref_val_once(ctx, mod_st, prog, val, it),
                Option::None => val,
            };
            emit_pat_match(ctx, mod_st, prog, *inner, derefed, 0u8, fail_lbl);
        }
        PatKind::Lit(lit) => {
            let (peeled, _) = peel_ref_for_pat(ctx, mod_st, prog, val, bind_mode);
            let Option::Some(fl) = fail_lbl else {
                return;
            };
            match lit {
                LitAst::Bool(b) => {
                    let se = ctx.load_scalar_expr(mod_st, prog, peeled);
                    ctx.body.push_str("    if ((");
                    ctx.body.push_str(se.as_str());
                    ctx.body.push_str(if *b { ") == 0u) goto " } else { ") != 0u) goto " });
                    c_push_lbl(&mut ctx.body, fl);
                    ctx.body.push_str(";\n");
                }
                LitAst::Char(_) | LitAst::Byte(_) => {
                    let n = match lit { LitAst::Char(c) => *c as u32 as u64, LitAst::Byte(b) => *b as u64, _ => 0u64 };
                    let se = ctx.load_scalar_expr(mod_st, prog, peeled);
                    ctx.body.push_str("    if ((");
                    ctx.body.push_str(se.as_str());
                    ctx.body.push_str(") != ");
                    mono_push_u64_dec(&mut ctx.body, n);
                    ctx.body.push_str("u) goto ");
                    c_push_lbl(&mut ctx.body, fl);
                    ctx.body.push_str(";\n");
                }
                LitAst::Int { neg, data } => {
                    let Option::Some(raw) = data.value_u64 else {
                        ctx.set_err("C back end: an integer pattern out of range");
                        return;
                    };
                    let v = if *neg { 0u64.wrapping_sub(raw) } else { raw };
                    let se = ctx.load_scalar_expr(mod_st, prog, peeled);
                    if c_int_clash(&mod_st.wl.tys, int_suffix_to_ty(data.suffix, Option::Some(peeled.ty)), peeled.ty)
                        || !c_int_fits(peeled.ty, v)
                    {
                        ctx.set_err("C back end: a literal pattern does not fit the value's inferred type; suffix the value");
                    }
                    let ce = c_scalar_const_expr(&mod_st.wl.tys, peeled.ty, v);
                    ctx.body.push_str("    if ((");
                    ctx.body.push_str(se.as_str());
                    ctx.body.push_str(") != (");
                    ctx.body.push_str(ce.as_str());
                    ctx.body.push_str(")) goto ");
                    c_push_lbl(&mut ctx.body, fl);
                    ctx.body.push_str(";\n");
                }
                LitAst::Str(sp) | LitAst::RawStr { span: sp, .. } | LitAst::ByteStr(sp) => {
                    let bs = match lit {
                        LitAst::ByteStr(_) => decode_byte_str_lit_bytes(src, *sp),
                        _ => decode_str_lit_bytes(src, *sp),
                    };
                    c_emit_bytes_pat(ctx, mod_st, peeled, bs, fl);
                }
                LitAst::FStr(_) => ctx.set_err("C back end: an f-string is not a pattern"),
            }
        }
        PatKind::Range { lo, hi, inclusive } => {
            let (peeled, _) = peel_ref_for_pat(ctx, mod_st, prog, val, bind_mode);
            let Option::Some(fl) = fail_lbl else {
                return;
            };
            for end in 0u32..2u32 {
                let Option::Some(re) = (if end == 0u32 { lo } else { hi }) else { continue };
                let Option::Some(bound) = eval_range_end_val(prog, fidx, re, ctx.self_ty, &ctx.const_subst) else {
                    ctx.set_err("C back end: cannot evaluate an end of a range pattern");
                    continue;
                };
                if mod_st.wl.tys.is_int(peeled.ty) && !c_int_fits(peeled.ty, bound) {
                    ctx.set_err("C back end: a range pattern does not fit the value's inferred type; suffix the value");
                }
                let se = ctx.load_scalar_expr(mod_st, prog, peeled);
                let ce = c_scalar_const_expr(&mod_st.wl.tys, peeled.ty, bound);
                ctx.body.push_str("    if ((");
                ctx.body.push_str(se.as_str());
                ctx.body.push_str(if end == 0u32 { ") < (" } else if *inclusive { ") > (" } else { ") >= (" });
                ctx.body.push_str(ce.as_str());
                ctx.body.push_str(")) goto ");
                c_push_lbl(&mut ctx.body, fl);
                ctx.body.push_str(";\n");
            }
        }
        PatKind::Tuple(elems) => {
            if c_rest_shifts(elems) {
                ctx.set_err("C back end: `..` followed by elements, or bound to a name, is not supported");
                return;
            }
            let (peeled, bm) = peel_ref_for_pat(ctx, mod_st, prog, val, bind_mode);
            mod_st.wl.tys.ensure_layout(prog, peeled.ty);
            let mut non_g_pats: Vec<PatId> = Vec::with_capacity(elems.len());
            for ei in 0usize..elems.len() {
                if let PatElem::Pat { is_ghost, pat: sub } = &elems[ei] {
                    if !*is_ghost {
                        non_g_pats.push(*sub);
                    }
                }
            }
            let is_tuple_ty = match mod_st.wl.tys.get(peeled.ty) {
                MonoTy::Tuple(_) => true,
                _ => false,
            };
            if non_g_pats.len() == 1usize && !is_tuple_ty {
                emit_pat_match(ctx, mod_st, prog, non_g_pats[0usize], peeled, bm, fail_lbl);
                return;
            }
            for fi in 0usize..non_g_pats.len() {
                if fi < mod_st.wl.tys.layouts[peeled.ty as usize].fields.len() {
                    let foff = mod_st.wl.tys.layouts[peeled.ty as usize].fields[fi].offset;
                    let fty = mod_st.wl.tys.layouts[peeled.ty as usize].fields[fi].ty;
                    let fv = project_val_field(ctx, mod_st, prog, peeled, foff, fty);
                    emit_pat_match(ctx, mod_st, prog, non_g_pats[fi], fv, bm, fail_lbl);
                } else {
                    ctx.set_err("C back end: a tuple pattern has more elements than the value");
                }
            }
        }
        PatKind::Path(epq) => {
            let (peeled, _) = peel_ref_for_pat(ctx, mod_st, prog, val, bind_mode);
            if let ExprPathOrQual::Path(tp) = epq {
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
                        emit_tag_check_fail(ctx, peeled, cached_top_tag, discr, fail_lbl);
                        return;
                    }
                }
                let mut segs: Vec<String> = Vec::with_capacity(tp.segs.len());
                for i in 0usize..tp.segs.len() {
                    segs.push(mono_path_seg_str(src, tp.segs[i].kind));
                }
                if c_emit_const_pat(ctx, mod_st, prog, peeled, &segs, fail_lbl) {
                    return;
                }
            }
            // A type with no run-time bytes has one value, so naming it tests nothing.
            if mod_st.wl.tys.size_of(prog, peeled.ty) != 0u32 {
                ctx.set_err("C back end: cannot test this path pattern");
            }
        }
        PatKind::TupleStruct { path, elems } => {
            if c_rest_shifts(elems) {
                ctx.set_err("C back end: `..` followed by elements, or bound to a name, is not supported");
                return;
            }
            let (peeled, bm) = peel_ref_for_pat(ctx, mod_st, prog, val, bind_mode);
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
                let mut vidx_opt: Option<usize> = Option::None;
                for vi in 0usize..mod_st.wl.tys.layouts[peeled.ty as usize].variants.len() {
                    if mod_st.wl.tys.layouts[peeled.ty as usize].variants[vi].name.as_str() == last_name.as_str() {
                        vidx_opt = Option::Some(vi);
                        break;
                    }
                }
                if let Option::Some(vi) = vidx_opt {
                    let discr = mod_st.wl.tys.layouts[peeled.ty as usize].variants[vi].discr;
                    emit_tag_check_fail(ctx, peeled, cached_top_tag, discr, fail_lbl);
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
                                    let fv = project_val_field(ctx, mod_st, prog, peeled, foff, fty);
                                    emit_pat_match(ctx, mod_st, prog, *sub, fv, bm, fail_lbl);
                                }
                                fi += 1usize;
                            }
                            PatElem::Rest { .. } => break,
                        }
                    }
                } else {
                    let mut msg = String::from_str("C back end: a tuple-struct pattern names no variant of the scrutinee: `");
                    msg.push_str(last_name.as_str());
                    msg.push_str("` against ");
                    canonical_mono_ty_desc(&mod_st.wl.tys, peeled.ty, &mut msg, 0u32);
                    ctx.set_err(msg.as_str());
                }
            } else {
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
                                let fv = project_val_field(ctx, mod_st, prog, peeled, foff, fty);
                                emit_pat_match(ctx, mod_st, prog, *sub, fv, bm, fail_lbl);
                            }
                            fi += 1usize;
                        }
                        PatElem::Rest { .. } => break,
                    }
                }
            }
        }
        PatKind::Struct { path, fields, .. } => {
            let (peeled, bm) = peel_ref_for_pat(ctx, mod_st, prog, val, bind_mode);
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
                let mut vidx_opt: Option<usize> = Option::None;
                for vi in 0usize..mod_st.wl.tys.layouts[peeled.ty as usize].variants.len() {
                    if mod_st.wl.tys.layouts[peeled.ty as usize].variants[vi].name.as_str() == last_name.as_str() {
                        vidx_opt = Option::Some(vi);
                        break;
                    }
                }
                if let Option::Some(vi) = vidx_opt {
                    let discr = mod_st.wl.tys.layouts[peeled.ty as usize].variants[vi].discr;
                    emit_tag_check_fail(ctx, peeled, cached_top_tag, discr, fail_lbl);
                    for pfi in 0usize..fields.len() {
                        if let FieldPatAst::Field { is_ghost, field_name, pat: sub_opt, .. } = &fields[pfi] {
                            if *is_ghost {
                                continue;
                            }
                            let fnm = mono_span_ident(src, *field_name);
                            let n_vf = mod_st.wl.tys.layouts[peeled.ty as usize].variants[vi].fields.len();
                            let mut found = false;
                            for fi in 0usize..n_vf {
                                if mod_st.wl.tys.layouts[peeled.ty as usize].variants[vi].fields[fi].name.as_str()
                                    == fnm.as_str()
                                {
                                    found = true;
                                    let foff = mod_st.wl.tys.layouts[peeled.ty as usize].variants[vi].fields[fi].offset;
                                    let fty = mod_st.wl.tys.layouts[peeled.ty as usize].variants[vi].fields[fi].ty;
                                    let fv = project_val_field(ctx, mod_st, prog, peeled, foff, fty);
                                    match *sub_opt {
                                        Option::Some(sub) => emit_pat_match(ctx, mod_st, prog, sub, fv, bm, fail_lbl),
                                        Option::None => bind_pat_ident(ctx, mod_st, prog, fnm, fv, bm),
                                    }
                                    break;
                                }
                            }
                            if !found {
                                ctx.set_err("C back end: a struct pattern names a field the variant does not have");
                            }
                        }
                    }
                } else {
                    let mut msg = String::from_str("C back end: a struct pattern names no variant of the scrutinee: `");
                    msg.push_str(last_name.as_str());
                    msg.push_str("` against ");
                    canonical_mono_ty_desc(&mod_st.wl.tys, peeled.ty, &mut msg, 0u32);
                    ctx.set_err(msg.as_str());
                }
            } else {
                for pfi in 0usize..fields.len() {
                    if let FieldPatAst::Field { is_ghost, field_name, pat: sub_opt, .. } = &fields[pfi] {
                        if *is_ghost {
                            continue;
                        }
                        let fnm = mono_span_ident(src, *field_name);
                        let n_f = mod_st.wl.tys.layouts[peeled.ty as usize].fields.len();
                        let mut found = false;
                        for fi in 0usize..n_f {
                            if mod_st.wl.tys.layouts[peeled.ty as usize].fields[fi].name.as_str() == fnm.as_str() {
                                found = true;
                                let foff = mod_st.wl.tys.layouts[peeled.ty as usize].fields[fi].offset;
                                let fty = mod_st.wl.tys.layouts[peeled.ty as usize].fields[fi].ty;
                                let fv = project_val_field(ctx, mod_st, prog, peeled, foff, fty);
                                match *sub_opt {
                                    Option::Some(sub) => emit_pat_match(ctx, mod_st, prog, sub, fv, bm, fail_lbl),
                                    Option::None => bind_pat_ident(ctx, mod_st, prog, fnm, fv, bm),
                                }
                                break;
                            }
                        }
                        if !found {
                            ctx.set_err("C back end: a struct pattern names a field the struct does not have");
                        }
                    }
                }
            }
        }
        PatKind::Slice(elems) => {
            if c_rest_shifts(elems) {
                ctx.set_err("C back end: `..` followed by elements, or bound to a name, is not supported");
                return;
            }
            let (peeled, bm) = peel_ref_for_pat(ctx, mod_st, prog, val, bind_mode);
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
                _ => {
                    ctx.set_err("C back end: a slice pattern on a value that is not a slice or array");
                    return;
                }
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
            if let Option::Some(fl) = fail_lbl {
                if !is_arr {
                    let addr = ctx.addr_of_val(peeled);
                    ctx.body.push_str("    if (tl_ld_u64(");
                    ctx.body.push_str(addr.as_str());
                    ctx.body.push_str(if has_rest { " + 8) < " } else { " + 8) != " });
                    mono_push_u64_dec(&mut ctx.body, prefix_n as u64);
                    ctx.body.push_str("UL) goto ");
                    c_push_lbl(&mut ctx.body, fl);
                    ctx.body.push_str(";\n");
                } else {
                    let len_ok = if has_rest { arr_n >= (prefix_n as u64) } else { arr_n == (prefix_n as u64) };
                    if !len_ok {
                        ctx.emit_goto(fl);
                        return;
                    }
                }
            }
            for ei in 0usize..prefix_n {
                if let PatElem::Pat { is_ghost, pat: sub } = &elems[ei] {
                    if *is_ghost {
                        continue;
                    }
                    let addr = ctx.addr_of_val(peeled);
                    let pid = ctx.alloc_ptr_var();
                    ctx.body.push_str("    ");
                    c_push_var(&mut ctx.body, pid);
                    ctx.body.push_str(" = tl_ptr_add(");
                    if is_arr {
                        ctx.body.push_str(addr.as_str());
                    } else {
                        ctx.body.push_str("tl_ld_ptr(");
                        ctx.body.push_str(addr.as_str());
                        ctx.body.push(')');
                    }
                    ctx.body.push_str(", ");
                    mono_push_u64_dec(&mut ctx.body, (ei as u64).wrapping_mul(esz as u64));
                    ctx.body.push_str("UL);\n");
                    let ev = CVal { ty: elem_ty, rep: VAL_PTR, var_id: pid, is_lval: true, is_never: false };
                    emit_pat_match(ctx, mod_st, prog, *sub, ev, bm, fail_lbl);
                }
            }
        }
        PatKind::Or(alts) => {
            if alts.len() == 0usize {
                return;
            }
            let ok_lbl = ctx.alloc_lbl();
            let base_locals_len = ctx.locals.len();
            let mut first_alt_bindings: Vec<(String, u32, u8, u32)> = Vec::new();
            for ai in 0usize..alts.len() {
                let next_alt_lbl = ctx.alloc_lbl();
                while ctx.locals.len() > base_locals_len
                    decreases ctx.locals.len() - base_locals_len
                {
                    let _ = ctx.locals.pop();
                }
                emit_pat_match(ctx, mod_st, prog, alts[ai], val, bind_mode, Option::Some(next_alt_lbl));
                if ai == 0usize {
                    for li in base_locals_len..ctx.locals.len() {
                        first_alt_bindings.push((
                            ctx.locals[li].name.clone(),
                            ctx.locals[li].ty,
                            ctx.locals[li].rep,
                            ctx.locals[li].var_id,
                        ));
                    }
                } else {
                    for bi in 0usize..first_alt_bindings.len() {
                        let bname = first_alt_bindings[bi].0.as_str();
                        let dst_v = CVal {
                            ty: first_alt_bindings[bi].1,
                            rep: first_alt_bindings[bi].2,
                            var_id: first_alt_bindings[bi].3,
                            is_lval: true,
                            is_never: false,
                        };
                        let mut li = ctx.locals.len();
                        while li > base_locals_len
                            decreases li - base_locals_len
                        {
                            li -= 1usize;
                            if ctx.locals[li].name.as_str() == bname {
                                let av = CVal {
                                    ty: ctx.locals[li].ty,
                                    rep: ctx.locals[li].rep,
                                    var_id: ctx.locals[li].var_id,
                                    is_lval: false,
                                    is_never: false,
                                };
                                ctx.emit_copy_val_to_dst(mod_st, prog, av, dst_v);
                                break;
                            }
                        }
                    }
                }
                ctx.emit_goto(ok_lbl);
                ctx.emit_lbl(next_alt_lbl);
            }
            if let Option::Some(fl) = fail_lbl {
                ctx.emit_goto(fl);
            }
            ctx.emit_lbl(ok_lbl);
            while ctx.locals.len() > base_locals_len
                decreases ctx.locals.len() - base_locals_len
            {
                let _ = ctx.locals.pop();
            }
            for bi in 0usize..first_alt_bindings.len() {
                ctx.bind_local(
                    first_alt_bindings[bi].0.clone(),
                    first_alt_bindings[bi].1,
                    first_alt_bindings[bi].2,
                    first_alt_bindings[bi].3,
                );
            }
        }
    }
}

// ---- Capture Scanner, Closures & Effect Handlers (`Fail<E>` + Tail-Resumptive) ----------------------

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

/// Emits a fat closure `(fn_ptr, env_ptr)` for `closure_expr_id`, returning `(CVal, cl_ret_ty, user_param_tys)`.
fn lower_closure_to_fat(
    ctx: &mut CFnCtx,
    mod_st: &mut CModule,
    prog: &MonoProgram,
    closure_expr_id: ExprId,
    param_hints: &Vec<u32>,
    ret_hint: Option<u32>,
) -> (CVal, u32, Vec<u32>) with Alloc + div {
    let fidx = ctx.file_idx;
    let src = prog.file_src(fidx);
    let arena = prog.file_arena(fidx);
    let Option::Some(ex) = arena.exprs.get(closure_expr_id) else {
        return (CVal::unit(), TY_UNIT, Vec::new());
    };
    let ExprKind::Closure { params, body, .. } = &ex.kind else {
        return (CVal::unit(), TY_UNIT, Vec::new());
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

    let mut cap_names: Vec<String> = Vec::new();
    let mut cap_vals: Vec<CVal> = Vec::new();
    for ri in 0usize..refs.len() {
        if let Option::Some(lv) = ctx.lookup_local(refs[ri].as_str()) {
            cap_names.push(refs[ri].clone());
            cap_vals.push(lv);
        }
    }

    let env_bytes = if cap_names.len() == 0usize { 8u32 } else { u32::truncate(cap_names.len()) * 8u32 };
    let env_vid = ctx.alloc_agg_var(env_bytes);
    for ci in 0usize..cap_names.len() {
        let ca = ctx.addr_of_val(cap_vals[ci]);
        ctx.body.push_str("    tl_st_ptr(tl_ptr_add((u8 *)");
        c_push_var(&mut ctx.body, env_vid);
        ctx.body.push_str(", ");
        mono_push_u64_dec(&mut ctx.body, (ci as u64) * 8u64);
        ctx.body.push_str("UL), ");
        ctx.body.push_str(ca.as_str());
        ctx.body.push_str(");\n");
    }

    // 2. Resolve closure parameter types (`env_ptr: *mut u8` is param 0)
    let mut cl_param_tys: Vec<u32> = Vec::with_capacity(params.len() + 1usize);
    let mut user_param_tys: Vec<u32> = Vec::with_capacity(params.len());
    let mut cl_param_pats: Vec<PatId> = Vec::with_capacity(params.len());
    cl_param_tys.push(mod_st.env_ptr_ty);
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
                if hi < param_hints.len() { param_hints[hi] } else { TY_UNIT }
            }
        };
        cl_param_tys.push(pt);
        user_param_tys.push(pt);
        cl_param_pats.push(params[pi].pat);
        hi += 1usize;
    }

    let mut cl_ret_ty: u32 = match ret_hint { Option::Some(rt) => rt, Option::None => TY_UNIT };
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

    // 3. Emit closure C function
    let cl_sym = ctx.alloc_cl_sym();
    let cl_mod_path = ctx.mod_path.clone();
    let mut cl_ctx = CFnCtx::new(
        fidx,
        ctx.item_id,
        ctx.impl_member_idx,
        ctx.self_ty,
        clone_ty_sub(&ctx.ty_subst),
        clone_const_sub(&ctx.const_subst),
        cl_ret_ty,
        cl_mod_path.clone(),
        cl_sym.clone(),
        true,
    );
    cl_ctx.allow_infer_ret = !has_explicit_ret;

    // Bind captured outer locals from `p0` (env_ptr)
    if cap_names.len() == 0usize {
        cl_ctx.body.push_str("    (void)p0;\n");
    } else {
        for ci in 0usize..cap_names.len() {
            let cap_ty = cap_vals[ci].ty;
            if c_ty_kind(prog, &mut mod_st.wl.tys, cap_ty) == CK_ZST {
                cl_ctx.bind_local(cap_names[ci].clone(), cap_ty, VAL_ZST, 0u32);
            } else {
                let pid = cl_ctx.alloc_ptr_var();
                cl_ctx.body.push_str("    ");
                c_push_var(&mut cl_ctx.body, pid);
                cl_ctx.body.push_str(" = tl_ld_ptr(tl_ptr_add(p0, ");
                mono_push_u64_dec(&mut cl_ctx.body, (ci as u64) * 8u64);
                cl_ctx.body.push_str("UL));\n");
                cl_ctx.bind_local(cap_names[ci].clone(), cap_ty, VAL_PTR, pid);
            }
        }
    }

    // Receive and bind closure params (`p1`, `p2`, ...)
    for pi in 0usize..cl_param_pats.len() {
        let pty = cl_param_tys[pi + 1usize];
        let pk = c_ty_kind(prog, &mut mod_st.wl.tys, pty);
        let pv = if pk == CK_ZST {
            CVal::zst(pty)
        } else if pk == CK_SCALAR {
            let vid = cl_ctx.alloc_scalar_var(pty);
            cl_ctx.body.push_str("    ");
            c_push_var(&mut cl_ctx.body, vid);
            cl_ctx.body.push_str(" = p");
            mono_push_u64_dec(&mut cl_ctx.body, (pi + 1usize) as u64);
            cl_ctx.body.push_str(";\n");
            CVal { ty: pty, rep: VAL_SCALAR, var_id: vid, is_lval: true, is_never: false }
        } else {
            let sz = mod_st.wl.tys.size_of(prog, pty);
            let vid = cl_ctx.alloc_agg_var(sz);
            cl_ctx.body.push_str("    tl_memcpy(");
            c_push_var(&mut cl_ctx.body, vid);
            cl_ctx.body.push_str(", p");
            mono_push_u64_dec(&mut cl_ctx.body, (pi + 1usize) as u64);
            cl_ctx.body.push_str(", ");
            mono_push_u32_dec(&mut cl_ctx.body, sz);
            cl_ctx.body.push_str("u);\n");
            CVal { ty: pty, rep: VAL_AGG, var_id: vid, is_lval: true, is_never: false }
        };
        emit_pat_match(&mut cl_ctx, mod_st, prog, cl_param_pats[pi], pv, 0u8, Option::None);
    }

    let exp_opt = if has_explicit_ret { Option::Some(cl_ret_ty) } else { Option::None };
    let res_val = match body {
        ClosureBody::Expr(e) => lower_expr(&mut cl_ctx, mod_st, prog, *e, exp_opt, Option::None),
        ClosureBody::TypedBlock { body: bid, .. } => {
            cl_ctx.lower_block(mod_st, prog, *bid, exp_opt, Option::None)
        }
        ClosureBody::Assign { lhs, op, rhs } => {
            lower_assign_stmt(&mut cl_ctx, mod_st, prog, *lhs, *op, *rhs);
            CVal::unit()
        }
    };
    if cl_ctx.allow_infer_ret && !res_val.is_never {
        cl_ctx.ret_ty = res_val.ty;
        cl_ctx.allow_infer_ret = false;
    }
    cl_ret_ty = cl_ctx.ret_ty;
    cl_ctx.emit_defers_down_to(mod_st, prog, 0usize);
    if !res_val.is_never {
        cl_ctx.emit_return_val(mod_st, prog, res_val);
    } else if c_ty_kind(prog, &mut mod_st.wl.tys, cl_ret_ty) == CK_SCALAR {
        cl_ctx.body.push_str("    return ");
        cl_ctx.body.push_str(c_scalar_zero_lit(&mod_st.wl.tys, cl_ret_ty));
        cl_ctx.body.push_str(";\n");
    }
    cl_ctx.emit_fn_unwind_epilogue(prog, &mut mod_st.wl.tys);
    if !cl_ctx.err.is_empty() {
        mod_st.record_err(cl_ctx.err.as_str());
    }
    let rendered = cl_ctx.render_decls_and_body(&mod_st.wl.tys);
    let (ret_is_scalar, param_names, sig_no_name, proto_no_static) =
        build_c_fn_meta(prog, &mut mod_st.wl.tys, cl_sym.as_str(), cl_param_tys.as_slice(), cl_ret_ty);
    let final_body = compact_indent_and_unused_params(rendered.as_str(), &param_names);
    mod_st.push_emit_fn(CEmitFn {
        mod_path: cl_mod_path,
        sym: cl_sym.clone(),
        desc: cl_sym.clone(),
        is_static: true,
        is_entry: false,
        ret_is_scalar,
        param_names,
        sig_no_name,
        proto_no_static,
        body: final_body,
        icf_target: String::new(),
    });

    // 4. Construct 16-byte fat closure `{ fn_ptr, env_ptr }`
    let fat_vid = ctx.alloc_agg_var(16u32);
    ctx.body.push_str("    tl_st_fn((u8 *)");
    c_push_var(&mut ctx.body, fat_vid);
    ctx.body.push_str(", (tl_fn_ptr)");
    ctx.body.push_str(cl_sym.as_str());
    ctx.body.push_str(");\n    tl_st_ptr((u8 *)");
    c_push_var(&mut ctx.body, fat_vid);
    ctx.body.push_str(" + 8, (u8 *)");
    c_push_var(&mut ctx.body, env_vid);
    ctx.body.push_str(");\n");
    (
        CVal { ty: mod_st.closure_ty, rep: VAL_AGG, var_id: fat_vid, is_lval: false, is_never: false },
        cl_ret_ty,
        user_param_tys,
    )
}

fn infer_fail_err_ty(tys: &MonoTyArena, expected_ty: Option<u32>) -> Option<u32> {
    if let Option::Some(et) = expected_ty {
        if let MonoTy::Enum { name, targs, .. } = tys.get(et) {
            if name.as_str() == "Result" && targs.len() >= 2usize {
                return Option::Some(targs[1usize]);
            }
        }
    }
    Option::None
}

fn resolve_effect_op_info(
    mod_st: &mut CModule,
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

fn lower_handle_expr(
    ctx: &mut CFnCtx,
    mod_st: &mut CModule,
    prog: &MonoProgram,
    scrutinee: ExprId,
    arms: IdRange<HandlerArm>,
    expected_ty: Option<u32>,
    dst_opt: Option<CVal>,
) -> CVal with Alloc + div {
    let fidx = ctx.file_idx;
    let src = prog.file_src(fidx);
    let arena = prog.file_arena(fidx);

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
    let mut eff_frame_vars: Vec<u32> = Vec::with_capacity(tr_arms.len());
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
        let mut cap_vals: Vec<CVal> = Vec::new();
        for ri in 0usize..refs.len() {
            if let Option::Some(lv) = ctx.lookup_local(refs[ri].as_str()) {
                cap_names.push(refs[ri].clone());
                cap_vals.push(lv);
            }
        }
        let env_bytes = if cap_names.len() == 0usize { 8u32 } else { u32::truncate(cap_names.len()) * 8u32 };
        let env_vid = ctx.alloc_agg_var(env_bytes);
        for ci in 0usize..cap_names.len() {
            let ca = ctx.addr_of_val(cap_vals[ci]);
            ctx.body.push_str("    tl_st_ptr(tl_ptr_add((u8 *)");
            c_push_var(&mut ctx.body, env_vid);
            ctx.body.push_str(", ");
            mono_push_u64_dec(&mut ctx.body, (ci as u64) * 8u64);
            ctx.body.push_str("UL), ");
            ctx.body.push_str(ca.as_str());
            ctx.body.push_str(");\n");
        }

        // Emit handler thunk `static void <parent>__ehK(void *_ctx, const void *_arg, void *_ret)`
        let hsym = ctx.alloc_eh_sym();
        let hmod_path = ctx.mod_path.clone();
        let mut hctx = CFnCtx::new(
            fidx,
            ctx.item_id,
            ctx.impl_member_idx,
            ctx.self_ty,
            clone_ty_sub(&ctx.ty_subst),
            clone_const_sub(&ctx.const_subst),
            op_rty,
            hmod_path.clone(),
            hsym.clone(),
            false,
        );
        hctx.is_eff_handler = true;
        hctx.body.push_str("    (void)_ctx; (void)_arg; (void)_ret;\n");
        for ci in 0usize..cap_names.len() {
            let cap_ty = cap_vals[ci].ty;
            if c_ty_kind(prog, &mut mod_st.wl.tys, cap_ty) == CK_ZST {
                hctx.bind_local(cap_names[ci].clone(), cap_ty, VAL_ZST, 0u32);
            } else {
                let pid = hctx.alloc_ptr_var();
                hctx.body.push_str("    ");
                c_push_var(&mut hctx.body, pid);
                hctx.body.push_str(" = tl_ld_ptr(tl_ptr_add((u8 *)_ctx, ");
                mono_push_u64_dec(&mut hctx.body, (ci as u64) * 8u64);
                hctx.body.push_str("UL));\n");
                hctx.bind_local(cap_names[ci].clone(), cap_ty, VAL_PTR, pid);
            }
        }
        if op_ptys.len() > 0usize {
            let mut arg_tup_elems: Vec<u32> = Vec::with_capacity(op_ptys.len());
            for pi in 0usize..op_ptys.len() {
                arg_tup_elems.push(op_ptys[pi]);
            }
            let arg_tup_ty = mod_st.wl.tys.intern(MonoTy::Tuple(arg_tup_elems));
            mod_st.wl.tys.ensure_layout(prog, arg_tup_ty);
            let apid = hctx.alloc_ptr_var();
            hctx.body.push_str("    ");
            c_push_var(&mut hctx.body, apid);
            hctx.body.push_str(" = (u8 *)(tl_usize)_arg;\n");
            let arg_tup_val = CVal { ty: arg_tup_ty, rep: VAL_PTR, var_id: apid, is_lval: false, is_never: false };
            for pi in 0usize..ha.params.len() {
                if pi < mod_st.wl.tys.layouts[arg_tup_ty as usize].fields.len() {
                    let foff = mod_st.wl.tys.layouts[arg_tup_ty as usize].fields[pi].offset;
                    let fty = mod_st.wl.tys.layouts[arg_tup_ty as usize].fields[pi].ty;
                    let fv = project_val_field(&mut hctx, mod_st, prog, arg_tup_val, foff, fty);
                    emit_pat_match(&mut hctx, mod_st, prog, ha.params[pi], fv, 0u8, Option::None);
                }
            }
        }
        // The thunk's caller goes on as if resumed, so an arm that can end without `resume`
        // (exiting the `handle`) cannot be compiled.
        let arm_returns = match &ha.body {
            ArmBody::Expr(e) => {
                let v = lower_expr(&mut hctx, mod_st, prog, *e, Option::Some(op_rty), Option::None);
                !v.is_never
            }
            ArmBody::Assign { lhs, op, rhs } => {
                lower_assign_stmt(&mut hctx, mod_st, prog, *lhs, *op, *rhs);
                true
            }
        };
        if arm_returns {
            mod_st.record_err("C back end: a handler arm that does not `resume` (it would exit the `handle`) is not supported");
        }
        if !hctx.err.is_empty() {
            mod_st.record_err(hctx.err.as_str());
        }
        let hbody = hctx.render_decls_and_body(&mod_st.wl.tys);
        let mut hproto = String::from_str("void ");
        hproto.push_str(hsym.as_str());
        hproto.push_str("(void *_ctx, const void *_arg, void *_ret)");
        let mut hpnames: Vec<String> = Vec::with_capacity(3usize);
        hpnames.push(String::from_str("_ctx"));
        hpnames.push(String::from_str("_arg"));
        hpnames.push(String::from_str("_ret"));
        mod_st.push_emit_fn(CEmitFn {
            mod_path: hmod_path,
            sym: hsym.clone(),
            desc: hsym.clone(),
            is_static: true,
            is_entry: false,
            ret_is_scalar: false,
            param_names: hpnames,
            sig_no_name: String::from_str("void(void *_ctx,const void *_arg,void *_ret)"),
            proto_no_static: hproto,
            body: hbody,
            icf_target: String::new(),
        });

        let fvid = ctx.alloc_eff_frame_var();
        eff_frame_vars.push(fvid);
        ctx.body.push_str("    tl_a64_eff_push(&");
        c_push_var(&mut ctx.body, fvid);
        ctx.body.push_str(", ");
        mono_push_u64_dec(&mut ctx.body, op_tag);
        ctx.body.push_str("UL, ");
        ctx.body.push_str(hsym.as_str());
        ctx.body.push_str(", (void *)");
        c_push_var(&mut ctx.body, env_vid);
        ctx.body.push_str(");\n");
    }

    // 2. If there is a `Fail::fail` arm, push `tl_fail_frame` using shared failure-flag ABI (ZERO setjmp!)
    let result: CVal = match fail_arm_idx {
        Option::None => lower_expr(ctx, mod_st, prog, scrutinee, expected_ty, dst_opt),
        Option::Some(fai) => {
            let err_ty_opt = infer_fail_err_ty(&mod_st.wl.tys, expected_ty);
            let err_ty = match err_ty_opt { Option::Some(t) => t, Option::None => TY_U64 };
            let err_sz = mod_st.wl.tys.size_of(prog, err_ty);
            let binds_err = match arena.handler_arms.get(arms.at(fai)) {
                Option::Some(ha) => ha.params.len() > 0usize && match arena.pats.get(ha.params[0usize]) {
                    Option::Some(p) => match &p.kind { PatKind::Wild => false, _ => true },
                    Option::None => true,
                },
                Option::None => false,
            };
            // With an unknown error type, `u64::MAX` catches any error, and the runtime traps
            // instead of binding one of another size (see `tl_a64_fail_throw`).
            let type_tag: u64 = match err_ty_opt {
                Option::Some(t) => canonical_fail_type_tag(&mod_st.wl.tys, t),
                Option::None => if binds_err { 0xffff_ffff_ffff_ffffu64 } else { 0u64 },
            };

            let ff_vid = ctx.alloc_fail_frame_var();
            let pay_vid = ctx.alloc_agg_var(if err_sz < 8u32 { 8u32 } else { err_sz });
            let res_ty_guess = match expected_ty { Option::Some(et) => et, Option::None => TY_UNIT };
            // As in `match`: with no complete type yet, both values type the slot.
            let join = dst_opt.is_none() && c_slot_ty_pending(prog, mod_st, expected_ty);
            let pre_res: Option<CVal> = match dst_opt {
                Option::Some(d) => Option::Some(d),
                Option::None => {
                    if !join && c_ty_kind(prog, &mut mod_st.wl.tys, res_ty_guess) != CK_ZST {
                        Option::Some(ctx.alloc_ty_val(mod_st, prog, res_ty_guess))
                    } else {
                        Option::None
                    }
                }
            };

            let check_lbl = ctx.alloc_lbl();
            let caught_lbl = ctx.alloc_lbl();
            let done_lbl = ctx.alloc_lbl();
            ctx.body.push_str("    tl_a64_fail_push(&");
            c_push_var(&mut ctx.body, ff_vid);
            ctx.body.push_str(", ");
            mono_push_u64_dec(&mut ctx.body, type_tag);
            ctx.body.push_str("UL, (void *)");
            c_push_var(&mut ctx.body, pay_vid);
            ctx.body.push_str(", ");
            mono_push_u32_dec(&mut ctx.body, err_sz);
            ctx.body.push_str("u);\n");

            // Normal path inside fail_frame_stack
            let sd_before = ctx.defers.len();
            ctx.fail_frame_stack.push((ff_vid, check_lbl, sd_before));
            let norm_val = lower_expr(ctx, mod_st, prog, scrutinee, expected_ty, pre_res);
            let _ = ctx.fail_frame_stack.pop();

            ctx.body.push_str("    if (tl_a64_fail_is_active()) goto ");
            c_push_lbl(&mut ctx.body, check_lbl);
            ctx.body.push_str(";\n");

            let mut final_ty = if !norm_val.is_never { norm_val.ty } else { res_ty_guess };
            if join && !norm_val.is_never {
                if let Option::Some(t) = merge_inferred_tys(mod_st, prog, expected_ty, Option::Some(norm_val.ty)) {
                    final_ty = t;
                }
            }
            let waits = join && (norm_val.is_never || c_slot_ty_pending(prog, mod_st, Option::Some(final_ty)));
            let mut pending: Vec<(usize, CVal)> = Vec::new();
            let mut final_res = match pre_res {
                Option::Some(d) => d,
                Option::None => if waits { CVal::zst(final_ty) } else { ctx.alloc_ty_val(mod_st, prog, final_ty) },
            };
            if waits {
                if !norm_val.is_never {
                    pending.push((ctx.body.len(), norm_val));
                }
            } else if !norm_val.is_never && final_res.rep != VAL_ZST {
                let cv = ctx.coerce_val(mod_st, prog, norm_val, final_ty, Option::Some(final_res));
                ctx.emit_copy_val_to_dst(mod_st, prog, cv, final_res);
            }
            ctx.body.push_str("    tl_a64_fail_pop(&");
            c_push_var(&mut ctx.body, ff_vid);
            ctx.body.push_str(");\n");
            ctx.emit_goto(done_lbl);

            // Check & propagate path
            ctx.emit_lbl(check_lbl);
            ctx.body.push_str("    if (tl_a64_fail_take_caught(&");
            c_push_var(&mut ctx.body, ff_vid);
            ctx.body.push_str(")) goto ");
            c_push_lbl(&mut ctx.body, caught_lbl);
            ctx.body.push_str(";\n");
            let outer_ulbl = ctx.cur_unwind_lbl();
            ctx.emit_goto(outer_ulbl);

            // Caught path
            ctx.emit_lbl(caught_lbl);
            ctx.push_scope();
            if let Option::Some(ha) = arena.handler_arms.get(arms.at(fai)) {
                if ha.params.len() > 0usize {
                    let pv = CVal { ty: err_ty, rep: VAL_AGG, var_id: pay_vid, is_lval: true, is_never: false };
                    emit_pat_match(ctx, mod_st, prog, ha.params[0usize], pv, 0u8, Option::None);
                }
                let arm_dst: Option<CVal> = if waits { Option::None } else { Option::Some(final_res) };
                let arm_hint: Option<u32> = if waits && final_ty == TY_UNIT { Option::None } else { Option::Some(final_ty) };
                let arm_val = match &ha.body {
                    ArmBody::Expr(e) => {
                        lower_expr(ctx, mod_st, prog, *e, arm_hint, arm_dst)
                    }
                    ArmBody::Assign { lhs, op, rhs } => {
                        lower_assign_stmt(ctx, mod_st, prog, *lhs, *op, *rhs);
                        CVal::unit()
                    }
                };
                if waits {
                    if !arm_val.is_never {
                        let prior: Option<u32> = if norm_val.is_never { expected_ty } else { Option::Some(final_ty) };
                        if let Option::Some(t) = merge_inferred_tys(mod_st, prog, prior, Option::Some(arm_val.ty)) {
                            final_ty = t;
                        }
                        pending.push((ctx.body.len(), arm_val));
                    }
                    if c_ty_kind(prog, &mut mod_st.wl.tys, final_ty) != CK_ZST {
                        final_res = ctx.alloc_ty_val(mod_st, prog, final_ty);
                        c_join_into_slot(ctx, mod_st, prog, &pending, final_ty, final_res);
                    } else {
                        c_check_dropped(ctx, mod_st, prog, &pending);
                        final_res = CVal::zst(final_ty);
                    }
                } else if !arm_val.is_never && final_res.rep != VAL_ZST {
                    let cv = ctx.coerce_val(mod_st, prog, arm_val, final_ty, Option::Some(final_res));
                    ctx.emit_copy_val_to_dst(mod_st, prog, cv, final_res);
                }
            }
            ctx.emit_defers_for_top(mod_st, prog);
            ctx.pop_scope();
            ctx.emit_lbl(done_lbl);
            final_res
        }
    };

    // 3. Pop tail-resumptive effect frames in reverse order
    let mut ti = eff_frame_vars.len();
    while ti > 0usize
        decreases ti
    {
        ti -= 1usize;
        ctx.body.push_str("    tl_a64_eff_pop(&");
        c_push_var(&mut ctx.body, eff_frame_vars[ti]);
        ctx.body.push_str(");\n");
    }

    result
}

fn try_lower_effect_op_call(
    ctx: &mut CFnCtx,
    mod_st: &mut CModule,
    prog: &MonoProgram,
    segs: &Vec<String>,
    args: &Vec<ExprId>,
    expected_ty: Option<u32>,
    dst_opt: Option<CVal>,
) -> Option<CVal> with Alloc + div {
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
            let rty = mod_st.wl.tys.intern(MonoTy::MutPtr(TY_U8));
            let dst = ctx.dst_or_alloc(mod_st, prog, dst_opt, rty);
            let s0 = ctx.load_scalar_expr(mod_st, prog, sz_v);
            let s1 = ctx.load_scalar_expr(mod_st, prog, al_v);
            let mut ce = String::from_str("tl_a64_alloc_bytes((tl_usize)(");
            ce.push_str(s0.as_str());
            ce.push_str("), (tl_usize)(");
            ce.push_str(s1.as_str());
            ce.push_str("))");
            ctx.emit_store_scalar(mod_st, dst, ce.as_str());
            return Option::Some(dst);
        }
        if op_nm == "try_alloc_bytes" && args.len() >= 2usize {
            let sz_v = lower_expr(ctx, mod_st, prog, args[0usize], Option::Some(TY_USIZE), Option::None);
            let al_v = lower_expr(ctx, mod_st, prog, args[1usize], Option::Some(TY_USIZE), Option::None);
            let ptr_ty = mod_st.wl.tys.intern(MonoTy::MutPtr(TY_U8));
            let ptr_v = ctx.alloc_ty_val(mod_st, prog, ptr_ty);
            let s0 = ctx.load_scalar_expr(mod_st, prog, sz_v);
            let s1 = ctx.load_scalar_expr(mod_st, prog, al_v);
            let mut ce = String::from_str("tl_a64_try_alloc_bytes((tl_usize)(");
            ce.push_str(s0.as_str());
            ce.push_str("), (tl_usize)(");
            ce.push_str(s1.as_str());
            ce.push_str("))");
            ctx.emit_store_scalar(mod_st, ptr_v, ce.as_str());
            let rty = match expected_ty {
                Option::Some(et) => et,
                Option::None => match mod_st.wl.resolve_named_type(prog, "std::alloc::alloc::TryAllocBytes", Vec::new()) {
                    Option::Some(t) => t,
                    Option::None => TY_UNIT,
                },
            };
            mod_st.wl.tys.ensure_layout(prog, rty);
            let rsz = mod_st.wl.tys.layouts[rty as usize].size;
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
            let dst = ctx.dst_or_alloc(mod_st, prog, dst_opt, rty);
            let da = ctx.addr_of_val(dst);
            let pe = ctx.load_scalar_expr(mod_st, prog, ptr_v);
            ctx.body.push_str("    memset(");
            ctx.body.push_str(da.as_str());
            ctx.body.push_str(", 0, ");
            mono_push_u32_dec(&mut ctx.body, rsz);
            ctx.body.push_str("u);\n    if (");
            ctx.body.push_str(pe.as_str());
            ctx.body.push_str(" != (u8 *)0) { tl_st_u32(");
            ctx.body.push_str(da.as_str());
            ctx.body.push_str(", ");
            mono_push_u64_dec(&mut ctx.body, ok_discr);
            ctx.body.push_str("u); tl_st_ptr(tl_ptr_add(");
            ctx.body.push_str(da.as_str());
            ctx.body.push_str(", ");
            mono_push_u32_dec(&mut ctx.body, ok_off);
            ctx.body.push_str("UL), ");
            ctx.body.push_str(pe.as_str());
            ctx.body.push_str("); } else { tl_st_u32(");
            ctx.body.push_str(da.as_str());
            ctx.body.push_str(", ");
            mono_push_u64_dec(&mut ctx.body, oom_discr);
            ctx.body.push_str("u); }\n");
            return Option::Some(dst);
        }
        if op_nm == "dealloc_bytes" && args.len() >= 3usize {
            let ptr_ty = mod_st.wl.tys.intern(MonoTy::MutPtr(TY_U8));
            let p_v = lower_expr(ctx, mod_st, prog, args[0usize], Option::Some(ptr_ty), Option::None);
            let sz_v = lower_expr(ctx, mod_st, prog, args[1usize], Option::Some(TY_USIZE), Option::None);
            let al_v = lower_expr(ctx, mod_st, prog, args[2usize], Option::Some(TY_USIZE), Option::None);
            let s0 = ctx.load_scalar_expr(mod_st, prog, p_v);
            let s1 = ctx.load_scalar_expr(mod_st, prog, sz_v);
            let s2 = ctx.load_scalar_expr(mod_st, prog, al_v);
            ctx.body.push_str("    tl_a64_dealloc_bytes(");
            ctx.body.push_str(s0.as_str());
            ctx.body.push_str(", (tl_usize)(");
            ctx.body.push_str(s1.as_str());
            ctx.body.push_str("), (tl_usize)(");
            ctx.body.push_str(s2.as_str());
            ctx.body.push_str("));\n");
            return Option::Some(CVal::unit());
        }
        if op_nm == "realloc_bytes" && args.len() >= 4usize {
            let ptr_ty = mod_st.wl.tys.intern(MonoTy::MutPtr(TY_U8));
            let p_v = lower_expr(ctx, mod_st, prog, args[0usize], Option::Some(ptr_ty), Option::None);
            let osz_v = lower_expr(ctx, mod_st, prog, args[1usize], Option::Some(TY_USIZE), Option::None);
            let nsz_v = lower_expr(ctx, mod_st, prog, args[2usize], Option::Some(TY_USIZE), Option::None);
            let al_v = lower_expr(ctx, mod_st, prog, args[3usize], Option::Some(TY_USIZE), Option::None);
            let dst = ctx.dst_or_alloc(mod_st, prog, dst_opt, ptr_ty);
            let s0 = ctx.load_scalar_expr(mod_st, prog, p_v);
            let s1 = ctx.load_scalar_expr(mod_st, prog, osz_v);
            let s2 = ctx.load_scalar_expr(mod_st, prog, nsz_v);
            let s3 = ctx.load_scalar_expr(mod_st, prog, al_v);
            let mut ce = String::from_str("tl_a64_realloc_bytes(");
            ce.push_str(s0.as_str());
            ce.push_str(", (tl_usize)(");
            ce.push_str(s1.as_str());
            ce.push_str("), (tl_usize)(");
            ce.push_str(s2.as_str());
            ce.push_str("), (tl_usize)(");
            ce.push_str(s3.as_str());
            ce.push_str("))");
            ctx.emit_store_scalar(mod_st, dst, ce.as_str());
            return Option::Some(dst);
        }
    }

    // 2. Fail::fail(e)
    if eff_nm == "Fail" && op_nm == "fail" && args.len() >= 1usize {
        let ev = lower_expr(ctx, mod_st, prog, args[0usize], Option::None, Option::None);
        let pv = ctx.materialize_val(mod_st, prog, ev, Option::None);
        let mv = ctx.detach_from_defers(mod_st, prog, pv, 0usize);
        let esz = mod_st.wl.tys.size_of(prog, mv.ty);
        let type_tag = canonical_fail_type_tag(&mod_st.wl.tys, mv.ty);
        let ea = ctx.addr_of_val(mv);
        if ctx.fail_frame_stack.len() > 0usize {
            let top_lbl = ctx.fail_frame_stack[ctx.fail_frame_stack.len() - 1usize].1;
            let top_sd = ctx.fail_frame_stack[ctx.fail_frame_stack.len() - 1usize].2;
            ctx.emit_defers_down_to(mod_st, prog, top_sd);
            ctx.body.push_str("    tl_a64_fail_throw(");
            mono_push_u64_dec(&mut ctx.body, type_tag);
            ctx.body.push_str("UL, (const void *)");
            ctx.body.push_str(ea.as_str());
            ctx.body.push_str(", ");
            mono_push_u32_dec(&mut ctx.body, esz);
            ctx.body.push_str("u);\n");
            ctx.emit_goto(top_lbl);
        } else {
            ctx.emit_defers_down_to(mod_st, prog, 0usize);
            ctx.body.push_str("    tl_a64_fail_throw(");
            mono_push_u64_dec(&mut ctx.body, type_tag);
            ctx.body.push_str("UL, (const void *)");
            ctx.body.push_str(ea.as_str());
            ctx.body.push_str(", ");
            mono_push_u32_dec(&mut ctx.body, esz);
            ctx.body.push_str("u);\n");
            ctx.emit_return_zero(prog, &mut mod_st.wl.tys);
        }
        return Option::Some(CVal::never());
    }

    // 3. General tail-resumptive effect operation
    let mut eff_segs: Vec<String> = Vec::with_capacity(segs.len() - 1usize);
    for si in 0usize..(segs.len() - 1usize) {
        eff_segs.push(segs[si].clone());
    }
    if let Option::Some((tag_key, ptys, rty)) =
        resolve_effect_op_info(mod_st, prog, ctx.file_idx, &eff_segs, op_nm)
    {
        let op_tag = mod_st.eff_op_tag(tag_key.as_str());
        let arg_expr: String = if ptys.len() > 0usize {
            let mut tup_elems: Vec<u32> = Vec::with_capacity(ptys.len());
            for pi in 0usize..ptys.len() {
                tup_elems.push(ptys[pi]);
            }
            let tup_ty = mod_st.wl.tys.intern(MonoTy::Tuple(tup_elems));
            mod_st.wl.tys.ensure_layout(prog, tup_ty);
            let tval = ctx.alloc_ty_val(mod_st, prog, tup_ty);
            for pi in 0usize..ptys.len() {
                if pi < args.len() {
                    let foff = mod_st.wl.tys.layouts[tup_ty as usize].fields[pi].offset;
                    let fv_dst = project_val_field(ctx, mod_st, prog, tval, foff, ptys[pi]);
                    let av = lower_expr(ctx, mod_st, prog, args[pi], Option::Some(ptys[pi]), Option::None);
                    let cv = ctx.coerce_val(mod_st, prog, av, ptys[pi], Option::None);
                    ctx.emit_copy_val_to_dst(mod_st, prog, cv, fv_dst);
                }
            }
            ctx.addr_of_val(tval)
        } else {
            String::from_str("(const void *)0")
        };

        let rsz = mod_st.wl.tys.size_of(prog, rty);
        let ret_val_opt: Option<CVal> = if rsz > 0u32 {
            Option::Some(ctx.dst_or_alloc(mod_st, prog, dst_opt, rty))
        } else {
            Option::None
        };
        let ret_expr: String = match ret_val_opt {
            Option::Some(rv) => ctx.addr_of_val(rv),
            Option::None => String::from_str("(void *)0"),
        };

        if rsz > 0u32 {
            ctx.body.push_str("    if (tl_a64_eff_dispatch(");
            mono_push_u64_dec(&mut ctx.body, op_tag);
            ctx.body.push_str("UL, (const void *)");
            ctx.body.push_str(arg_expr.as_str());
            ctx.body.push_str(", (void *)");
            ctx.body.push_str(ret_expr.as_str());
            ctx.body.push_str(") == 0UL) tl_a64_trap(9UL);\n");
            let rv = match ret_val_opt { Option::Some(v) => v, Option::None => CVal::unit() };
            return Option::Some(rv);
        }
        ctx.body.push_str("    (void)tl_a64_eff_dispatch(");
        mono_push_u64_dec(&mut ctx.body, op_tag);
        ctx.body.push_str("UL, (const void *)");
        ctx.body.push_str(arg_expr.as_str());
        ctx.body.push_str(", (void *)0);\n");
        if rty == TY_NEVER {
            // `-> !`: nothing comes back from the operation.
            ctx.body.push_str("    tl_a64_trap(9UL);\n");
            return Option::Some(CVal::never());
        }
        return Option::Some(CVal::unit());
    }

    if eff_nm == "Steps" || eff_nm == "Trace" {
        return Option::Some(CVal::unit());
    }
    Option::None
}

// ---- Type Peeking, Blocks, Statements, Assignments & Conditions -------------------------------------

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

fn ty_has_direct_targs_ready(prog: &MonoProgram, mod_st: &CModule, ty: u32) -> bool with Alloc {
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

fn ty_is_incomplete(prog: &MonoProgram, mod_st: &CModule, ty: u32) -> bool with Alloc + div {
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

/// True when `if`/`match` values may have to share a slot typed by all of them, not by the first.
fn c_slot_ty_pending(prog: &MonoProgram, mod_st: &CModule, ty: Option<u32>) -> bool with Alloc + div {
    match ty {
        Option::Some(t) => ty_is_incomplete(prog, mod_st, t),
        Option::None => true,
    }
}

/// The values' slot holds nothing, so each value must hold nothing too.
fn c_check_dropped(ctx: &mut CFnCtx, mod_st: &mut CModule, prog: &MonoProgram, pending: &Vec<(usize, CVal)>) with Alloc + div {
    for i in 0usize..pending.len() {
        let (_, val) = pending[i];
        if mod_st.wl.tys.size_of(prog, val.ty) > 0u32 {
            ctx.set_err("C back end: a value would be dropped into a `()` slot; annotate the type");
        }
    }
}

/// Copy each value in `pending` into `slot`, at the body offset where the value was computed.
fn c_join_into_slot(
    ctx: &mut CFnCtx,
    mod_st: &mut CModule,
    prog: &MonoProgram,
    pending: &Vec<(usize, CVal)>,
    slot_ty: u32,
    slot: CVal,
) with Alloc + div {
    if pending.len() == 0usize {
        return;
    }
    let whole = std::mem::replace(&mut ctx.body, String::new());
    let bs = whole.as_str().as_bytes();
    let mut out: Vec<u8> = Vec::with_capacity(bs.len() + 128usize * pending.len());
    let mut done: usize = 0usize;
    for i in 0usize..pending.len() {
        let (at, val) = pending[i];
        out.extend_from_slice(&bs[done..at]);
        done = at;
        ctx.body = String::new();
        let cv = ctx.coerce_val(mod_st, prog, val, slot_ty, Option::Some(slot));
        ctx.emit_copy_val_to_dst(mod_st, prog, cv, slot);
        out.extend_from_slice(ctx.body.as_str().as_bytes());
    }
    out.extend_from_slice(&bs[done..bs.len()]);
    match String::from_utf8(out) {
        Result::Ok(s) => { ctx.body = s; }
        Result::Err(_) => { ctx.set_err("c_lower: function body is not UTF-8"); }
    }
}

fn merge_inferred_tys(
    mod_st: &mut CModule,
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
                for i in 0usize..args_a.len() { ca.push(args_a[i]); }
                for i in 0usize..args_b.len() { cb.push(args_b[i]); }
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
                for i in 0usize..args_a.len() { ca.push(args_a[i]); }
                for i in 0usize..args_b.len() { cb.push(args_b[i]); }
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
        return Option::Some(mod_st.wl.tys.intern(MonoTy::Enum { mod_path: ma, name: na, targs: merged }));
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
        return Option::Some(mod_st.wl.tys.intern(MonoTy::Struct { mod_path: ma, name: na, targs: merged }));
    }
    if let Option::Some((ea, eb)) = tuple_merge {
        let mut merged: Vec<u32> = Vec::with_capacity(ea.len());
        for i in 0usize..ea.len() {
            let m = merge_inferred_tys(mod_st, prog, Option::Some(ea[i]), Option::Some(eb[i]));
            merged.push(match m { Option::Some(t) => t, Option::None => ea[i] });
        }
        return Option::Some(mod_st.wl.tys.intern(MonoTy::Tuple(merged)));
    }
    if ty_is_incomplete(prog, mod_st, a) && !ty_is_incomplete(prog, mod_st, b) {
        return Option::Some(b);
    }
    Option::Some(a)
}

fn peel_ref_ty_for_hint(mod_st: &CModule, ty: u32, bm: u8) -> (u32, u8) with div {
    match mod_st.wl.tys.get(ty) {
        MonoTy::Ref(inner) => peel_ref_ty_for_hint(mod_st, *inner, 1u8),
        MonoTy::MutRef(inner) => {
            let next_bm = if bm == 1u8 { 1u8 } else { 2u8 };
            peel_ref_ty_for_hint(mod_st, *inner, next_bm)
        }
        _ => (ty, bm),
    }
}

fn collect_pat_ty_hints(
    ctx: &CFnCtx,
    mod_st: &mut CModule,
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
                    if tp.segs.len() > 0usize { mono_path_seg_str(src, tp.segs[tp.segs.len() - 1usize].kind) } else { String::new() }
                }
                ExprPathOrQual::Qual(qp) => {
                    if qp.segs.len() > 0usize { mono_path_seg_str(src, qp.segs[qp.segs.len() - 1usize].kind) } else { String::new() }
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
                                if *is_ghost { continue; }
                                while fi < n_vf && mod_st.wl.tys.layouts[inner_ty as usize].variants[vi].fields[fi].is_ghost
                                    decreases n_vf - fi
                                {
                                    fi += 1usize;
                                }
                                if fi >= n_vf { break; }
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
                                if *is_ghost { continue; }
                                while fi < n_f && mod_st.wl.tys.layouts[inner_ty as usize].fields[fi].is_ghost
                                    decreases n_f - fi
                                {
                                    fi += 1usize;
                                }
                                if fi >= n_f { break; }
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
                    if tp.segs.len() > 0usize { mono_path_seg_str(src, tp.segs[tp.segs.len() - 1usize].kind) } else { String::new() }
                }
                ExprPathOrQual::Qual(qp) => {
                    if qp.segs.len() > 0usize { mono_path_seg_str(src, qp.segs[qp.segs.len() - 1usize].kind) } else { String::new() }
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
                    if *is_ghost { continue; }
                    let fnm = mono_span_ident(src, *field_name);
                    let mut fty_opt: Option<u32> = Option::None;
                    match vidx_opt {
                        Option::Some(vi) => {
                            for lfi in 0usize..mod_st.wl.tys.layouts[inner_ty as usize].variants[vi].fields.len() {
                                if mod_st.wl.tys.layouts[inner_ty as usize].variants[vi].fields[lfi].name.as_str() == fnm.as_str() {
                                    fty_opt = Option::Some(mod_st.wl.tys.layouts[inner_ty as usize].variants[vi].fields[lfi].ty);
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
                            Option::Some(subp) => collect_pat_ty_hints(ctx, mod_st, prog, subp, fty, eff_bm, out),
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

/// The language converts no integer implicitly, so two integer types meeting, also behind
/// references, mean this back end inferred one of them wrongly.
fn c_int_clash(tys: &MonoTyArena, a: u32, b: u32) -> bool with div {
    if let (Option::Some(x), Option::Some(y)) = (tys.deref_inner(a), tys.deref_inner(b)) {
        return c_int_clash(tys, x, y);
    }
    let ra = if a == TY_USIZE { TY_U64 } else if a == TY_ISIZE { TY_I64 } else { a };
    let rb = if b == TY_USIZE { TY_U64 } else if b == TY_ISIZE { TY_I64 } else { b };
    tys.is_int(a) && tys.is_int(b) && ra != rb
}

/// Whether the two's complement value `v` is one of integer type `ty`.
fn c_int_fits(ty: u32, v: u64) -> bool {
    let bits: u32 = if ty == TY_U8 || ty == TY_I8 { 8u32 } else if ty == TY_U16 || ty == TY_I16 { 16u32 }
        else if ty == TY_U32 || ty == TY_I32 { 32u32 } else { 64u32 };
    let max = 0xffff_ffff_ffff_ffffu64 >> (64u32 - bits);
    if ty >= TY_I8 { v.wrapping_add((max >> 1u32) + 1u64) <= max } else { v <= max }
}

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
                if et >= TY_U8 && et <= TY_ISIZE { et } else { TY_I32 }
            }
            Option::None => TY_I32,
        },
    }
}

fn peek_block_ty(
    ctx: &CFnCtx,
    mod_st: &mut CModule,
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

fn peek_expr_ty(
    ctx: &CFnCtx,
    mod_st: &mut CModule,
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
        ExprKind::Cast { target, .. } => c_cast_target(prog, fidx, &target.segs),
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
                if let Option::Some(lv) = ctx.lookup_local(nm.as_str()) {
                    return Option::Some(lv.ty);
                }
            }
            if let Option::Some((ety, _)) = mod_st.wl.resolve_enum_variant(
                prog, fidx, tp, ctx.self_ty, &ctx.ty_subst, &ctx.const_subst,
            ) {
                return Option::Some(ety);
            }
            Option::None
        }
        ExprKind::Call { callee, args } => {
            if let Option::Some(cex) = arena.exprs.get(*callee) {
                if let ExprKind::Path(tp) = &cex.kind {
                    let mut arg_tys: Vec<u32> = Vec::new();
                    for i in 0usize..args.len() {
                        if args[i].is_ghost { continue; }
                        match peek_expr_ty(ctx, mod_st, prog, args[i].expr, extra, depth + 1u32) {
                            Option::Some(t) => arg_tys.push(t),
                            Option::None => arg_tys.push(TY_UNIT),
                        }
                    }
                    match mod_st.wl.resolve_path_call(
                        prog, fidx, tp, ctx.self_ty, &ctx.ty_subst, &ctx.const_subst, &arg_tys,
                    ) {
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
                    prog, fidx, path, ctx.self_ty, &ctx.ty_subst, &ctx.const_subst,
                ) {
                    return Option::Some(ety);
                }
            }
            if path.segs.len() == 1usize {
                if mono_path_seg_str(src, path.segs[0usize].kind).as_str() == "Self" {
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
                                        prog, &mut mod_st.wl.tys, fidx, tids[0usize],
                                        ctx.self_ty, &ctx.ty_subst, &ctx.const_subst,
                                    ));
                                }
                            }
                        }
                    }
                    let need = adt_ty_param_count(prog, false, dm.as_str(), dn.as_str());
                    if targs.len() >= need {
                        return Option::Some(mod_st.wl.tys.intern(MonoTy::Struct { mod_path: dm, name: dn, targs }));
                    }
                }
            }
            Option::None
        }
        ExprKind::Tuple(elems) => {
            let mut ts: Vec<u32> = Vec::new();
            for i in 0usize..elems.len() {
                if elems[i].is_ghost { continue; }
                match peek_expr_ty(ctx, mod_st, prog, elems[i].expr, extra, depth + 1u32) {
                    Option::Some(t) => ts.push(t),
                    Option::None => return Option::None,
                }
            }
            if ts.len() == 0usize { Option::Some(TY_UNIT) }
            else if ts.len() == 1usize { Option::Some(ts[0usize]) }
            else { Option::Some(mod_st.wl.tys.intern(MonoTy::Tuple(ts))) }
        }
        ExprKind::Unary { op, operand } => match op {
            UnOp::Ref => match peek_expr_ty(ctx, mod_st, prog, *operand, extra, depth + 1u32) {
                Option::Some(inner) => Option::Some(mod_st.wl.tys.intern(MonoTy::Ref(inner))),
                Option::None => Option::None,
            },
            UnOp::RefMut => match peek_expr_ty(ctx, mod_st, prog, *operand, extra, depth + 1u32) {
                Option::Some(inner) => Option::Some(mod_st.wl.tys.intern(MonoTy::MutRef(inner))),
                Option::None => Option::None,
            },
            UnOp::Deref => match peek_expr_ty(ctx, mod_st, prog, *operand, extra, depth + 1u32) {
                Option::Some(inner) => match mod_st.wl.tys.get(inner) {
                    MonoTy::Ref(t) | MonoTy::MutRef(t) | MonoTy::Ptr(t) | MonoTy::MutPtr(t) => Option::Some(*t),
                    _ => Option::None,
                },
                Option::None => Option::None,
            },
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
                if let Option::Some((_, fty, _)) = mod_st.wl.resolve_field_access(prog, bty, fnm.as_str()) {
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

fn block_tail_is_bare_nullary(arena: &AstArena, blk_id: BlockId) -> bool {
    let Option::Some(blk) = arena.blocks.get(blk_id) else { return false; };
    if blk.stmts.len() > 0u32 { return false; }
    let Option::Some(teid) = blk.tail else { return false; };
    let Option::Some(ex) = arena.exprs.get(teid) else { return false; };
    match &ex.kind {
        ExprKind::Path(_) => true,
        ExprKind::Call { args, .. } => args.len() == 0usize,
        _ => false,
    }
}

fn expr_has_cond_let(arena: &AstArena, eid: ExprId) -> bool with div {
    let Option::Some(ex) = arena.exprs.get(eid) else { return false; };
    match &ex.kind {
        ExprKind::CondLet { .. } => true,
        ExprKind::Binary { op: BinOp::And, lhs, rhs } => {
            expr_has_cond_let(arena, *lhs) || expr_has_cond_let(arena, *rhs)
        }
        _ => false,
    }
}

fn peek_let_hint(
    ctx: &CFnCtx,
    mod_st: &mut CModule,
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
                    ExprKind::Tuple(elems) => {
                        let mut elem_tys: Vec<u32> = Vec::new();
                        if let MonoTy::Tuple(es) = mod_st.wl.tys.get(bexp) {
                            for k in 0usize..es.len() { elem_tys.push(es[k]); }
                        }
                        let mut k: usize = 0usize;
                        for i in 0usize..elems.len() {
                            if elems[i].is_ghost { continue; }
                            if let Option::Some(vex) = arena.exprs.get(elems[i].expr) {
                                if let ExprKind::Path(tp) = &vex.kind {
                                    if tp.segs.len() == 1usize && k < elem_tys.len()
                                        && mono_path_seg_str(src, tp.segs[0usize].kind).as_str() == var_name
                                    {
                                        return Option::Some(elem_tys[k]);
                                    }
                                }
                            }
                            k += 1usize;
                        }
                    }
                    ExprKind::StructLit { fields, .. } => {
                        for fi in 0usize..fields.len() {
                            if let FieldInitAst::Field { is_ghost, name, value, .. } = &fields[fi] {
                                if *is_ghost { continue; }
                                let fnm = mono_span_ident(src, *name);
                                let mut matches_var = false;
                                match *value {
                                    Option::None => {
                                        if fnm.as_str() == var_name { matches_var = true; }
                                    }
                                    Option::Some(veid) => {
                                        if let Option::Some(vex) = arena.exprs.get(veid) {
                                            if let ExprKind::Path(tp) = &vex.kind {
                                                if tp.segs.len() == 1usize
                                                    && mono_path_seg_str(src, tp.segs[0usize].kind).as_str() == var_name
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
                                        if mod_st.wl.tys.layouts[bexp as usize].fields[lfi].name.as_str() == fnm.as_str() {
                                            return Option::Some(mod_st.wl.tys.layouts[bexp as usize].fields[lfi].ty);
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

impl CFnCtx {
    fn lower_block(
        &mut self,
        mod_st: &mut CModule,
        prog: &MonoProgram,
        blk_id: BlockId,
        expected_ty: Option<u32>,
        dst_opt: Option<CVal>,
    ) -> CVal with Alloc + div {
        let fidx = self.file_idx;
        let Option::Some(blk) = prog.file_arena(fidx).blocks.get(blk_id) else {
            return CVal::unit();
        };
        let stmts = blk.stmts;
        let tail = blk.tail;

        self.push_scope();
        let mut diverged = false;
        for si in 0u32..stmts.len() {
            let sid = stmts.at(si);
            let Option::Some(st) = prog.file_arena(fidx).stmts.get(sid) else {
                continue;
            };
            match &st.kind {
                StmtKind::Empty
                | StmtKind::GhostBlock(_)
                | StmtKind::GhostAssign { .. }
                | StmtKind::GhostExpr { .. }
                | StmtKind::Assert { .. } => {}
                // Its name would be looked up among the file's items, and find another of that name.
                StmtKind::LocalItem(_) => mod_st.record_err("C back end: an item declared inside a function is not supported"),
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
                                            self, mod_st, prog, nm.as_str(), stmts, si, tail, expected_ty,
                                        );
                                    }
                                }
                                hint
                            }
                        };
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
                                        let (fv, cl_ret_ty, cl_params) =
                                            lower_closure_to_fat(self, mod_st, prog, *init, &empty_h, Option::None);
                                        self.bind_local_closure(nm, fv.ty, fv.rep, fv.var_id, cl_ret_ty, cl_params);
                                        fast_done = true;
                                    }
                                }
                            }
                        }
                        // A guessed type that is not complete only guides `init`; its value types itself.
                        let guess_only = (*ty).is_none() && match exp_ty {
                            Option::Some(et) => ty_is_incomplete(prog, mod_st, et),
                            Option::None => false,
                        };
                        if !fast_done && else_block.is_none() && !guess_only {
                            if let Option::Some(et) = exp_ty {
                                if let Option::Some(p) = prog.file_arena(fidx).pats.get(*pat) {
                                    if let PatKind::Ident { name, subpat: Option::None, .. } = &p.kind {
                                        let nm = mono_span_ident(prog.file_src(fidx), *name);
                                        let home = self.alloc_ty_val(mod_st, prog, et);
                                        let iv = lower_expr(self, mod_st, prog, *init, Option::Some(et), Option::Some(home));
                                        if iv.is_never {
                                            diverged = true;
                                        } else {
                                            let cv = self.coerce_val(mod_st, prog, iv, et, Option::Some(home));
                                            self.emit_copy_val_to_dst(mod_st, prog, cv, home);
                                        }
                                        self.bind_local(nm, et, home.rep, home.var_id);
                                        fast_done = true;
                                    }
                                }
                            }
                        }
                        if !fast_done {
                            let iv = lower_expr(self, mod_st, prog, *init, exp_ty, Option::None);
                            if iv.is_never {
                                diverged = true;
                            } else {
                                let cv = match exp_ty {
                                    Option::Some(et) => if guess_only { iv } else { self.coerce_val(mod_st, prog, iv, et, Option::None) },
                                    Option::None => iv,
                                };
                                match *else_block {
                                    Option::None => {
                                        emit_pat_match(self, mod_st, prog, *pat, cv, 0u8, Option::None);
                                    }
                                    Option::Some(eb) => {
                                        let fail_lbl = self.alloc_lbl();
                                        let ok_lbl = self.alloc_lbl();
                                        emit_pat_match(self, mod_st, prog, *pat, cv, 0u8, Option::Some(fail_lbl));
                                        self.emit_goto(ok_lbl);
                                        self.emit_lbl(fail_lbl);
                                        let _ = self.lower_block(mod_st, prog, eb, Option::None, Option::None);
                                        self.emit_lbl(ok_lbl);
                                    }
                                }
                            }
                        }
                    }
                }
                StmtKind::Assign { lhs, op, rhs } => {
                    lower_assign_stmt(self, mod_st, prog, *lhs, *op, *rhs);
                }
                StmtKind::Expr { expr, .. } => {
                    let ev = lower_expr(self, mod_st, prog, *expr, Option::None, Option::None);
                    if ev.is_never {
                        diverged = true;
                    }
                }
            }
            if diverged {
                break;
            }
        }

        let mut res: CVal = if diverged {
            CVal::never()
        } else {
            match tail {
                Option::Some(tid) => lower_expr(self, mod_st, prog, tid, expected_ty, dst_opt),
                Option::None => CVal::unit(),
            }
        };

        if !res.is_never {
            // A value the tail only named (not built in the caller's slot) is read after this.
            let in_dst = match dst_opt {
                Option::Some(d) => d.rep == res.rep && d.var_id == res.var_id,
                Option::None => false,
            };
            if !in_dst {
                let top = self.defers.len() - 1usize;
                res = self.detach_from_defers(mod_st, prog, res, top);
            }
            self.emit_defers_for_top(mod_st, prog);
        }
        self.pop_scope();
        res
    }
}

/// The C expression for the element count of an indexed `cur`: a slice or `str` (`base_kind` 0),
/// an array (1) or a `Vec` (2).
fn c_len_expr(
    ctx: &mut CFnCtx,
    mod_st: &mut CModule,
    prog: &MonoProgram,
    cur: CVal,
    base_kind: u8,
    arr_len: u64,
) -> String with Alloc + div {
    let mut s = String::new();
    if base_kind == 1u8 {
        mono_push_u64_dec(&mut s, arr_len);
        s.push_str("UL");
        return s;
    }
    let ca = ctx.addr_of_val(cur);
    if base_kind == 0u8 {
        s.push_str("tl_ld_u64(");
        s.push_str(ca.as_str());
        s.push_str(" + 8)");
        return s;
    }
    mod_st.wl.tys.ensure_layout(prog, cur.ty);
    let mut len_off: u32 = 16u32;
    for fi in 0usize..mod_st.wl.tys.layouts[cur.ty as usize].fields.len() {
        if mod_st.wl.tys.layouts[cur.ty as usize].fields[fi].name.as_str() == "len" {
            len_off = mod_st.wl.tys.layouts[cur.ty as usize].fields[fi].offset;
        }
    }
    s.push_str("tl_ld_u64(tl_ptr_add(");
    s.push_str(ca.as_str());
    s.push_str(", ");
    mono_push_u32_dec(&mut s, len_off);
    s.push_str("UL))");
    s
}

/// `eval_const_expr` for a fast path that skips emitting the expression: literals, constants' names
/// and their negation or `as` cast are folded; an operator is lowered and stops at run time where it
/// must.
fn c_eval_exact(
    prog: &MonoProgram,
    file_idx: usize,
    eid: ExprId,
    self_ty_opt: Option<u32>,
    const_subst: &Vec<(String, u64)>,
) -> Option<u64> with Alloc + div {
    let arena = prog.file_arena(file_idx);
    let mut cur = eid;
    let mut fuel: u32 = 8u32;
    while fuel > 0u32
        decreases fuel
    {
        fuel -= 1u32;
        let Option::Some(ex) = arena.exprs.get(cur) else { return Option::None; };
        match &ex.kind {
            ExprKind::Lit(_) | ExprKind::Path(_) => {
                return eval_const_expr(prog, file_idx, eid, self_ty_opt, const_subst);
            }
            ExprKind::Cast { expr, .. } => { cur = *expr; }
            ExprKind::Unary { op: UnOp::Neg, operand } => {
                let Option::Some(x) = arena.exprs.get(*operand) else { return Option::None; };
                if let ExprKind::Lit(_) = &x.kind {
                    cur = *operand;
                } else {
                    return Option::None;
                }
            }
            _ => { return Option::None; }
        }
    }
    Option::None
}

/// Whether evaluating `e` may write memory, so that whatever was read before it has to be copied
/// first: x86_64 reads each operand where it stands, left to right. Anything that can hold a call
/// or an assignment counts.
fn c_may_write(arena: &AstArena, e: ExprId) -> bool with div {
    let Option::Some(ex) = arena.exprs.get(e) else { return true; };
    match &ex.kind {
        ExprKind::Lit(_) | ExprKind::Path(_) | ExprKind::QualPath(_) => false,
        ExprKind::Field { base, .. } | ExprKind::TupleIndex { base, .. } => c_may_write(arena, *base),
        ExprKind::Unary { operand, .. } => c_may_write(arena, *operand),
        ExprKind::Cast { expr, .. } => c_may_write(arena, *expr),
        ExprKind::Binary { lhs, rhs, .. } => c_may_write(arena, *lhs) || c_may_write(arena, *rhs),
        ExprKind::Index { base, index } => c_may_write(arena, *base) || c_may_write(arena, *index),
        _ => true,
    }
}

/// Whether any of `ids[from..]` may write memory.
fn c_any_may_write(arena: &AstArena, ids: &Vec<ExprId>, from: usize) -> bool with div {
    for i in from..ids.len() {
        if c_may_write(arena, ids[i]) { return true; }
    }
    false
}

fn lower_assign_stmt(
    ctx: &mut CFnCtx,
    mod_st: &mut CModule,
    prog: &MonoProgram,
    lhs_id: ExprId,
    op: AssignOp,
    rhs_id: ExprId,
) with Alloc + div {
    // x86_64 evaluates the value first and the place second: the place's indices and bounds
    // checks run after `rhs`, and not at all if `rhs` diverges. The place is still lowered first,
    // for its type, but its code is held back until the value is computed.
    let before = std::mem::replace(&mut ctx.body, String::new());
    let lhs_v = lower_expr(ctx, mod_st, prog, lhs_id, Option::None, Option::None);
    let place_code = std::mem::replace(&mut ctx.body, before);
    // A value still held where it came from is copied before the place can write there.
    let place_writes = c_may_write(prog.file_arena(ctx.file_idx), lhs_id);
    let lhs_ty = if lhs_v.is_never { Option::None } else { Option::Some(lhs_v.ty) };
    match op {
        AssignOp::Assign => {
            // `rhs` is never lowered straight into `lhs`, so it (or a borrow of `lhs`, as in
            // `cur = Option::Some((kname.clone(), ...))`) cannot observe a partially written one.
            let rhs_v = lower_expr(ctx, mod_st, prog, rhs_id, lhs_ty, Option::None);
            if rhs_v.is_never {
                return;
            }
            if lhs_v.is_never {
                ctx.body.push_str(place_code.as_str());
                return;
            }
            let mut cv = ctx.coerce_val(mod_st, prog, rhs_v, lhs_v.ty, Option::None);
            if place_writes {
                cv = ctx.snapshot_val(mod_st, prog, cv);
            }
            ctx.body.push_str(place_code.as_str());
            ctx.emit_copy_val_to_dst(mod_st, prog, cv, lhs_v);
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
                _ => lhs_ty,
            };
            let mut rhs_v = lower_expr(ctx, mod_st, prog, rhs_id, rhs_exp, Option::None);
            if rhs_v.is_never {
                return;
            }
            if place_writes {
                rhs_v = ctx.snapshot_val(mod_st, prog, rhs_v);
            }
            ctx.body.push_str(place_code.as_str());
            if lhs_v.is_never {
                return;
            }
            let le = ctx.load_scalar_expr(mod_st, prog, lhs_v);
            let re = ctx.load_scalar_expr(mod_st, prog, rhs_v);
            if lhs_v.ty != TY_BOOL && !mod_st.wl.tys.is_int(lhs_v.ty) {
                ctx.set_err("C back end: operators on user types are not supported; call the method");
            }
            if bop != BinOp::Shl && bop != BinOp::Shr && c_int_clash(&mod_st.wl.tys, lhs_v.ty, rhs_v.ty) {
                ctx.set_slot_err(mod_st, "C back end: operands of different integer types; suffix the literal", rhs_v.ty, lhs_v.ty);
            }
            let res_e = c_scalar_binop_expr(&mod_st.wl.tys, lhs_v.ty, bop, false, le.as_str(), re.as_str());
            ctx.emit_store_scalar(mod_st, lhs_v, res_e.as_str());
        }
    }
}

fn emit_cond_false_jump(
    ctx: &mut CFnCtx,
    mod_st: &mut CModule,
    prog: &MonoProgram,
    cond_id: ExprId,
    fail_lbl: u32,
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
            emit_pat_match(ctx, mod_st, prog, *pat, sv, 0u8, Option::Some(fail_lbl));
        }
        ExprKind::Binary { op: BinOp::And, lhs, rhs } => {
            emit_cond_false_jump(ctx, mod_st, prog, *lhs, fail_lbl);
            emit_cond_false_jump(ctx, mod_st, prog, *rhs, fail_lbl);
        }
        _ => {
            let cv = lower_expr(ctx, mod_st, prog, cond_id, Option::Some(TY_BOOL), Option::None);
            if cv.is_never {
                return;
            }
            let ce = ctx.load_scalar_expr(mod_st, prog, cv);
            ctx.body.push_str("    if ((");
            ctx.body.push_str(ce.as_str());
            ctx.body.push_str(") == 0u) goto ");
            c_push_lbl(&mut ctx.body, fail_lbl);
            ctx.body.push_str(";\n");
        }
    }
}

// ---- Call, MethodCall, Closure Hint & Field Helpers -------------------------------------------------

/// The call's expected type hints a closure's result only when the callee returns that result
/// itself (`-> R`); with `-> Option<T>` or `-> u64` the two differ.
fn c_closure_ret_hint(
    prog: &MonoProgram,
    callee_fidx: usize,
    f: &FnItem,
    r_param: &str,
    expected_ty: Option<u32>,
) -> Option<u32> with Alloc {
    if r_param.len() == 0usize {
        return Option::None;
    }
    let tid: TypeId = match &f.tail.ret {
        Option::Some(compiler::front::parse::RetTypeAst::Unnamed(t)) => *t,
        Option::Some(compiler::front::parse::RetTypeAst::Named(parts, _)) => {
            if parts.len() != 1usize {
                return Option::None;
            }
            parts[0usize].ty
        }
        Option::None => return Option::None,
    };
    let Option::Some(t) = prog.file_arena(callee_fidx).types.get(tid) else {
        return Option::None;
    };
    if let compiler::front::parse::TypeKind::Path { path, .. } = &t.kind {
        if path.segs.len() == 1usize && mono_path_seg_str(prog.file_src(callee_fidx), path.segs[0usize].kind).as_str() == r_param {
            return expected_ty;
        }
    }
    Option::None
}

fn extract_closure_hints_from_fn(
    mod_st: &mut CModule,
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

    let mut cur: usize = 0usize;
    let mut p_ty_id_opt: Option<TypeId> = Option::None;
    for pi in 0usize..f.params.params.len() {
        if f.params.params[pi].is_ghost { continue; }
        if cur == param_pos {
            p_ty_id_opt = Option::Some(f.params.params[pi].ty);
            break;
        }
        cur += 1usize;
    }
    let Option::Some(p_tid) = p_ty_id_opt else {
        return (param_hints, f_param_name, r_param_name, ret_hint, fs_ret_tid);
    };
    let Option::Some(found_ty) = carena.types.get(p_tid) else {
        return (param_hints, f_param_name, r_param_name, ret_hint, fs_ret_tid);
    };
    // `&F` is bounded as `F` is.
    let mut p_ty = found_ty;
    for _ in 0u32..8u32 {
        let compiler::front::parse::TypeKind::Ref { inner, .. } = &p_ty.kind else { break; };
        let Option::Some(next) = carena.types.get(*inner) else { break; };
        p_ty = next;
    }
    if let compiler::front::parse::TypeKind::Path { path, .. } = &p_ty.kind {
        if path.segs.len() == 1usize {
            f_param_name = mono_path_seg_str(csrc, path.segs[0usize].kind);
        }
    }
    if f_param_name.is_empty() {
        return (param_hints, f_param_name, r_param_name, ret_hint, fs_ret_tid);
    }

    for gi in 0usize..f.generics.len() {
        if let GenericParamAst::Type { name, bounds, .. } = &f.generics[gi] {
            if mono_span_ident(csrc, *name).as_str() == f_param_name.as_str() {
                for bi in 0usize..bounds.len() {
                    if let compiler::front::parse::BoundAst::Trait { fn_sugar: Option::Some(fs), .. } = &bounds[bi] {
                        for si in 0usize..fs.params.len() {
                            let pt = resolve_type_ast(
                                prog, &mut mod_st.wl.tys, callee_fidx, fs.params[si],
                                callee_self_ty, callee_ty_subst, callee_const_subst,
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
                                        prog, &mut mod_st.wl.tys, callee_fidx, rtid,
                                        callee_self_ty, callee_ty_subst, callee_const_subst,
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

fn lookup_local_closure_sig(
    ctx: &CFnCtx,
    mod_st: &mut CModule,
    prog: &MonoProgram,
    var_name: &str,
    expected_ty: Option<u32>,
) -> (u32, Vec<u32>) with Alloc + div {
    if let Option::Some((rt, ps)) = ctx.lookup_local_closure_info(var_name) {
        return (rt, ps);
    }
    let fidx = ctx.file_idx;
    let src = prog.file_src(fidx);
    let arena = prog.file_arena(fidx);
    if let Option::Some(it) = arena.items.get(ctx.item_id) {
        let mut f_opt: Option<&FnItem> = Option::None;
        match ctx.impl_member_idx {
            Option::None => {
                if let ItemKind::Fn(f) = &it.kind { f_opt = Option::Some(f); }
            }
            Option::Some(mi) => {
                if let ItemKind::Impl(imp) = &it.kind {
                    if mi < imp.members.len() {
                        if let ImplMemberKind::Fn(f) = &imp.members[mi].kind { f_opt = Option::Some(f); }
                    }
                }
            }
        }
        if let Option::Some(f) = f_opt {
            let mut non_g: usize = 0usize;
            for pi in 0usize..f.params.params.len() {
                if f.params.params[pi].is_ghost { continue; }
                if let Option::Some(p) = arena.pats.get(f.params.params[pi].pat) {
                    if let PatKind::Ident { name, .. } = &p.kind {
                        if mono_span_ident(src, *name).as_str() == var_name {
                            let (phints, _, r_nm, r_hint, _) = extract_closure_hints_from_fn(
                                mod_st, prog, fidx, f, non_g, ctx.self_ty, &ctx.ty_subst, &ctx.const_subst,
                            );
                            if let Option::Some(rh) = r_hint {
                                return (rh, phints);
                            }
                            if !r_nm.is_empty() {
                                if let Option::Some(rt) = lookup_ty_subst(&ctx.ty_subst, r_nm.as_str()) {
                                    return (rt, phints);
                                }
                            }
                            let fallback_rt = match expected_ty { Option::Some(et) => et, Option::None => TY_UNIT };
                            return (fallback_rt, phints);
                        }
                    }
                }
                non_g += 1usize;
            }
        }
    }
    let fallback_rt = match expected_ty { Option::Some(et) => et, Option::None => TY_UNIT };
    (fallback_rt, Vec::new())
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

fn adapt_method_receiver(
    ctx: &mut CFnCtx,
    mod_st: &mut CModule,
    prog: &MonoProgram,
    mut val: CVal,
    deref_steps: u32,
    auto_ref: u8,
) -> CVal with Alloc + div {
    let mut step: u32 = 0u32;
    while step < deref_steps
        decreases deref_steps - step
    {
        let mut next_val_opt: Option<CVal> = Option::None;
        let cur_ty = val.ty;
        let mut ref_inner_opt: Option<u32> = Option::None;
        let mut arr_info_opt: Option<(u32, u64)> = Option::None;
        let mut struct_kind: u8 = 0u8; // 1 = Vec, 2 = String, 3 = Box
        let mut first_targ: u32 = TY_U8;
        match mod_st.wl.tys.get(cur_ty) {
            MonoTy::Ref(inner) | MonoTy::MutRef(inner) => {
                ref_inner_opt = Option::Some(*inner);
            }
            MonoTy::Array(elem, n) => {
                arr_info_opt = Option::Some((*elem, *n));
            }
            MonoTy::Struct { mod_path, name, targs } => {
                if targs.len() > 0usize {
                    first_targ = targs[0usize];
                }
                if !mod_path.as_str().starts_with("std::") {
                } else if name.as_str() == "Vec" {
                    struct_kind = 1u8;
                } else if name.as_str() == "String" {
                    struct_kind = 2u8;
                } else if name.as_str() == "Box" {
                    struct_kind = 3u8;
                }
            }
            _ => {}
        }
        if let Option::Some(inner) = ref_inner_opt {
            next_val_opt = Option::Some(deref_val_once(ctx, mod_st, prog, val, inner));
        } else if let Option::Some((e, cnt)) = arr_info_opt {
            let sl_ty = mod_st.wl.tys.intern(MonoTy::Slice(e));
            let sl_v = ctx.alloc_ty_val(mod_st, prog, sl_ty);
            let va = ctx.addr_of_val(val);
            let da = ctx.addr_of_val(sl_v);
            ctx.body.push_str("    tl_st_ptr(");
            ctx.body.push_str(da.as_str());
            ctx.body.push_str(", ");
            ctx.body.push_str(va.as_str());
            ctx.body.push_str(");\n    tl_st_u64(");
            ctx.body.push_str(da.as_str());
            ctx.body.push_str(" + 8, ");
            mono_push_u64_dec(&mut ctx.body, cnt);
            ctx.body.push_str("UL);\n");
            next_val_opt = Option::Some(sl_v);
        } else if struct_kind == 1u8 {
            let sl_ty = mod_st.wl.tys.intern(MonoTy::Slice(first_targ));
            let ref_v_ty = mod_st.wl.tys.intern(MonoTy::Ref(cur_ty));
            let rv = ctx.alloc_ty_val(mod_st, prog, ref_v_ty);
            let va = ctx.addr_of_val(val);
            ctx.emit_store_scalar(mod_st, rv, va.as_str());
            next_val_opt = Option::Some(ctx.coerce_val(mod_st, prog, rv, sl_ty, Option::None));
        } else if struct_kind == 2u8 {
            let ref_s_ty = mod_st.wl.tys.intern(MonoTy::Ref(cur_ty));
            let rv = ctx.alloc_ty_val(mod_st, prog, ref_s_ty);
            let va = ctx.addr_of_val(val);
            ctx.emit_store_scalar(mod_st, rv, va.as_str());
            next_val_opt = Option::Some(ctx.coerce_val(mod_st, prog, rv, TY_STR, Option::None));
        } else if struct_kind == 3u8 {
            mod_st.wl.tys.ensure_layout(prog, cur_ty);
            let mut ptr_off: u32 = 0u32;
            for fi in 0usize..mod_st.wl.tys.layouts[cur_ty as usize].fields.len() {
                if mod_st.wl.tys.layouts[cur_ty as usize].fields[fi].name.as_str() == "ptr" {
                    ptr_off = mod_st.wl.tys.layouts[cur_ty as usize].fields[fi].offset;
                }
            }
            let va = ctx.addr_of_val(val);
            let pid = ctx.alloc_ptr_var();
            ctx.body.push_str("    ");
            c_push_var(&mut ctx.body, pid);
            ctx.body.push_str(" = tl_ld_ptr(tl_ptr_add(");
            ctx.body.push_str(va.as_str());
            ctx.body.push_str(", ");
            mono_push_u32_dec(&mut ctx.body, ptr_off);
            ctx.body.push_str("UL));\n");
            next_val_opt = Option::Some(CVal {
                ty: first_targ,
                rep: VAL_PTR,
                var_id: pid,
                is_lval: true,
                is_never: false,
            });
        }
        match next_val_opt {
            Option::Some(nv) => val = nv,
            Option::None => {
                // Reading on at the same address would read the wrong bytes.
                ctx.set_err("C back end: auto-deref through a user `Deref` impl is not supported");
                break;
            }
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
    let rv = ctx.alloc_ty_val(mod_st, prog, ref_ty);
    let va = ctx.addr_of_val(val);
    ctx.emit_store_scalar(mod_st, rv, va.as_str());
    rv
}

fn emit_inst_call(
    ctx: &mut CFnCtx,
    mod_st: &mut CModule,
    prog: &MonoProgram,
    inst_idx: usize,
    args: &[CVal],
    dst_opt: Option<CVal>,
) -> CVal with Alloc + div {
    let csym = mod_st.c_sym_for_inst(prog, inst_idx);
    let rty = mod_st.wl.insts[inst_idx].ret_ty;
    let mut ptys: Vec<u32> = Vec::with_capacity(mod_st.wl.insts[inst_idx].param_tys.len());
    for pi in 0usize..mod_st.wl.insts[inst_idx].param_tys.len() {
        ptys.push(mod_st.wl.insts[inst_idx].param_tys[pi]);
    }
    ctx.emit_direct_call(mod_st, prog, csym.as_str(), ptys.as_slice(), args, rty, dst_opt)
}

fn c_peel_refs(mod_st: &CModule, ty: u32) -> u32 {
    let mut t = ty;
    for _hop in 0usize..8usize {
        match mod_st.wl.tys.get(t) {
            MonoTy::Ref(e) | MonoTy::MutRef(e) => { t = *e; }
            _ => break,
        }
    }
    t
}

/// Operators, loops, derives and `T::m` mean the trait's method, but this back end looks it up as
/// method syntax does, which takes an inherent one of the same name first.
fn c_refuse_shadowed(mod_st: &mut CModule, prog: &MonoProgram, recv_ty: u32, method: &str) with Alloc {
    let t = c_peel_refs(mod_st, recv_ty);
    if prog.method_is_shadowed(mod_st.wl.tys.type_key(t).as_str(), method) {
        mod_st.record_err("C back end: an inherent method would be called in place of the trait's; rename it");
    }
}

/// True when this function is a generic instance, `recv_ty` (behind any `&`) is a type it was made
/// with, and `method` there names both an inherent and a trait function: the source means the
/// trait's when the receiver is the type parameter, and method resolution takes the inherent one.
fn c_is_shadowed_on_type_param(
    ctx: &CFnCtx,
    mod_st: &CModule,
    prog: &MonoProgram,
    recv_ty: u32,
    method: &str,
) -> bool with Alloc {
    let t = c_peel_refs(mod_st, recv_ty);
    for i in 0usize..ctx.ty_subst.len() {
        if ctx.ty_subst[i].1 == t && ctx.ty_subst[i].0.as_str() != "Self" {
            return prog.method_is_shadowed(mod_st.wl.tys.type_key(t).as_str(), method);
        }
    }
    false
}

fn lower_method_call_expr(
    ctx: &mut CFnCtx,
    mod_st: &mut CModule,
    prog: &MonoProgram,
    receiver: ExprId,
    method_sp: Span,
    turbofish: &Option<Vec<GenericArgAst>>,
    raw_args: &Vec<ArgAst>,
    expected_ty: Option<u32>,
    dst_opt: Option<CVal>,
) -> CVal with Alloc + div {
    let fidx = ctx.file_idx;
    let src = prog.file_src(fidx);
    let arena = prog.file_arena(fidx);
    let method_name = mono_span_ident(src, method_sp);

    let recv_val = lower_expr(ctx, mod_st, prog, receiver, Option::None, Option::None);
    if recv_val.is_never {
        return CVal::never();
    }

    let mut non_g_args: Vec<ExprId> = Vec::with_capacity(raw_args.len());
    for i in 0usize..raw_args.len() {
        if !raw_args[i].is_ghost {
            non_g_args.push(raw_args[i].expr);
        }
    }

    if method_name.as_str() == "as_slice"
        && non_g_args.len() == 0usize
        && mod_st.wl.tys.is_fat_slice(recv_val.ty)
    {
        return recv_val;
    }

    let has_cl = has_any_closure_arg(arena, &non_g_args);
    let mut arg_vals: Vec<CVal> = Vec::with_capacity(non_g_args.len());
    let mut arg_tys: Vec<u32> = Vec::with_capacity(non_g_args.len());
    // A receiver passed by value is read before the arguments run. Whether it is passed by value
    // is known only after they are lowered, so its code is then moved back to here.
    let recv_at = ctx.body.len();
    let args_write = c_any_may_write(arena, &non_g_args, 0usize);

    if !has_cl {
        let arg_hints = if non_g_args.len() > 0usize {
            mod_st.wl.peek_method_arg_hints(prog, recv_val.ty, method_name.as_str(), non_g_args.len())
        } else {
            Vec::new()
        };
        for i in 0usize..non_g_args.len() {
            let ah = if i < arg_hints.len() { arg_hints[i] } else { Option::None };
            let mut av = lower_expr(ctx, mod_st, prog, non_g_args[i], ah, Option::None);
            if av.is_never {
                return CVal::never();
            }
            if c_any_may_write(arena, &non_g_args, i + 1usize) { av = ctx.snapshot_val(mod_st, prog, av); }
            arg_tys.push(av.ty);
            arg_vals.push(av);
        }
        let args_end = ctx.body.len();
        let mut eff_recv = recv_val;
        let mut rm_opt: Option<ResolvedMethod> = Option::None;
        if let Option::Some(inner_t) = mod_st.wl.tys.deref_inner(recv_val.ty) {
            let is_thin_ref = match mod_st.wl.tys.get(recv_val.ty) {
                MonoTy::Ref(_) | MonoTy::MutRef(_) => true,
                _ => false,
            };
            if is_thin_ref {
                let try_inner = mod_st.wl.resolve_method_call(
                    prog, fidx, inner_t, method_name.as_str(), turbofish,
                    ctx.self_ty, &ctx.ty_subst, &ctx.const_subst, &arg_tys,
                );
                if try_inner.is_some() {
                    eff_recv = deref_val_once(ctx, mod_st, prog, recv_val, inner_t);
                    rm_opt = try_inner;
                }
            }
        }
        if rm_opt.is_none() {
            rm_opt = mod_st.wl.resolve_method_call(
                prog, fidx, recv_val.ty, method_name.as_str(), turbofish,
                ctx.self_ty, &ctx.ty_subst, &ctx.const_subst, &arg_tys,
            );
        }
        let Option::Some(rm) = rm_opt else {
            let mut msg = String::from_str("c_lower: unresolved method .");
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
            ctx.set_err(msg.as_str());
            return CVal::unit();
        };
        let mut adapted_recv = adapt_method_receiver(ctx, mod_st, prog, eff_recv, rm.deref_steps, rm.auto_ref);
        if args_write {
            if rm.auto_ref == 0u8 || mod_st.wl.tys.is_fat_slice(adapted_recv.ty) {
                adapted_recv = ctx.snapshot_val(mod_st, prog, adapted_recv);
            }
            ctx.hoist_code(recv_at, args_end);
        }
        if c_is_shadowed_on_type_param(ctx, mod_st, prog, eff_recv.ty, method_name.as_str()) {
            let mut msg = String::from_str("C back end: a type this generic instance was made with has both an inherent and a trait method `");
            msg.push_str(method_name.as_str());
            msg.push_str("`, so the call is ambiguous here; rename the inherent one");
            ctx.set_err(msg.as_str());
            return CVal::unit();
        }
        let inst_idx = mod_st.wl.refine_inst_with_expected_ret(prog, rm.inst_idx, expected_ty);
        let mut all_args: Vec<CVal> = Vec::with_capacity(arg_vals.len() + 1usize);
        all_args.push(adapted_recv);
        for ai in 0usize..arg_vals.len() {
            all_args.push(arg_vals[ai]);
        }
        return emit_inst_call(ctx, mod_st, prog, inst_idx, all_args.as_slice(), dst_opt);
    }

    // Closure-carrying method call
    let mut is_cl_arg: Vec<bool> = Vec::with_capacity(non_g_args.len());
    for i in 0usize..non_g_args.len() {
        let is_c = match arena.exprs.get(non_g_args[i]) {
            Option::Some(ex) => match &ex.kind { ExprKind::Closure { .. } => true, _ => false },
            Option::None => false,
        };
        is_cl_arg.push(is_c);
        if is_c {
            arg_tys.push(mod_st.closure_ty);
            arg_vals.push(CVal::unit());
        } else {
            let mut av = lower_expr(ctx, mod_st, prog, non_g_args[i], Option::None, Option::None);
            if av.is_never {
                return CVal::never();
            }
            if c_any_may_write(arena, &non_g_args, i + 1usize) { av = ctx.snapshot_val(mod_st, prog, av); }
            arg_tys.push(av.ty);
            arg_vals.push(av);
        }
    }

    let Option::Some(probe_rm) = mod_st.wl.resolve_method_call(
        prog, fidx, recv_val.ty, method_name.as_str(), turbofish,
        ctx.self_ty, &ctx.ty_subst, &ctx.const_subst, &arg_tys,
    ) else {
        ctx.set_err("c_lower: unresolved closure-taking method");
        return CVal::unit();
    };
    if c_is_shadowed_on_type_param(ctx, mod_st, prog, recv_val.ty, method_name.as_str()) {
        ctx.set_err("C back end: an inherent method would be called in place of the trait's; rename it");
        return CVal::unit();
    }
    let p_idx = probe_rm.inst_idx;
    let cfidx = mod_st.wl.insts[p_idx].file_idx;
    let ciid = mod_st.wl.insts[p_idx].item_id;
    let cmember = mod_st.wl.insts[p_idx].impl_member_idx;
    let cself = mod_st.wl.insts[p_idx].self_ty;
    let mut csub = clone_ty_sub(&mod_st.wl.insts[p_idx].ty_subst);
    let mut ccsub = clone_const_sub(&mod_st.wl.insts[p_idx].const_subst);

    for i in 0usize..non_g_args.len() {
        if !is_cl_arg[i] { continue; }
        let mut hints: Vec<u32> = Vec::new();
        let mut f_nm = String::new();
        let mut r_nm = String::new();
        let mut r_hint: Option<u32> = Option::None;
        let mut fs_ret_tid: Option<TypeId> = Option::None;
        if let Option::Some(cit) = prog.file_arena(cfidx).items.get(ciid) {
            if let Option::Some(mi) = cmember {
                if let ItemKind::Impl(imp) = &cit.kind {
                    if mi < imp.members.len() {
                        if let ImplMemberKind::Fn(f) = &imp.members[mi].kind {
                            let (h, fnm, rnm, rh, rtid_opt) = extract_closure_hints_from_fn(
                                mod_st, prog, cfidx, f, i, cself, &csub, &ccsub,
                            );
                            hints = h;
                            f_nm = fnm;
                            r_nm = rnm;
                            fs_ret_tid = rtid_opt;
                            r_hint = if rh.is_some() { rh } else { c_closure_ret_hint(prog, cfidx, f, r_nm.as_str(), expected_ty) };
                        }
                    }
                }
            }
        }
        let (fat_v, cl_ret_ty, _) = lower_closure_to_fat(ctx, mod_st, prog, non_g_args[i], &hints, r_hint);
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

    let final_idx = mod_st.wl.ensure_mono_fn(
        prog, cfidx, ciid, cmember, cself, &csub, &ccsub, Option::None,
    );
    let args_end = ctx.body.len();
    let mut adapted_recv = adapt_method_receiver(ctx, mod_st, prog, recv_val, probe_rm.deref_steps, probe_rm.auto_ref);
    if args_write {
        if probe_rm.auto_ref == 0u8 || mod_st.wl.tys.is_fat_slice(adapted_recv.ty) {
            adapted_recv = ctx.snapshot_val(mod_st, prog, adapted_recv);
        }
        ctx.hoist_code(recv_at, args_end);
    }
    let mut all_args: Vec<CVal> = Vec::with_capacity(arg_vals.len() + 1usize);
    all_args.push(adapted_recv);
    for ai in 0usize..arg_vals.len() {
        all_args.push(arg_vals[ai]);
    }
    emit_inst_call(ctx, mod_st, prog, final_idx, all_args.as_slice(), dst_opt)
}

fn emit_zero_agg(ctx: &mut CFnCtx, mod_st: &mut CModule, prog: &MonoProgram, dst: CVal) with Alloc + div {
    let sz = mod_st.wl.tys.size_of(prog, dst.ty);
    if sz == 0u32 || dst.rep == VAL_ZST {
        return;
    }
    let da = ctx.addr_of_val(dst);
    ctx.body.push_str("    memset(");
    ctx.body.push_str(da.as_str());
    ctx.body.push_str(", 0, ");
    mono_push_u32_dec(&mut ctx.body, sz);
    ctx.body.push_str("u);\n");
}

fn lower_enum_tuple_ctor(
    ctx: &mut CFnCtx,
    mod_st: &mut CModule,
    prog: &MonoProgram,
    enum_ty: u32,
    variant_idx: usize,
    args: &Vec<ExprId>,
    dst_opt: Option<CVal>,
) -> CVal with Alloc + div {
    mod_st.wl.tys.ensure_layout(prog, enum_ty);
    let dst = ctx.dst_or_alloc(mod_st, prog, dst_opt, enum_ty);
    emit_zero_agg(ctx, mod_st, prog, dst);
    let discr = mod_st.wl.tys.layouts[enum_ty as usize].variants[variant_idx].discr;
    let da = ctx.addr_of_val(dst);
    ctx.body.push_str("    tl_st_u32(");
    ctx.body.push_str(da.as_str());
    ctx.body.push_str(", ");
    mono_push_u64_dec(&mut ctx.body, discr);
    ctx.body.push_str("u);\n");

    let mut fi: usize = 0usize;
    let n_vfields = mod_st.wl.tys.layouts[enum_ty as usize].variants[variant_idx].fields.len();
    for ai in 0usize..args.len() {
        while fi < n_vfields && mod_st.wl.tys.layouts[enum_ty as usize].variants[variant_idx].fields[fi].is_ghost
            decreases n_vfields - fi
        {
            fi += 1usize;
        }
        if fi >= n_vfields { break; }
        let foff = mod_st.wl.tys.layouts[enum_ty as usize].variants[variant_idx].fields[fi].offset;
        let fty = mod_st.wl.tys.layouts[enum_ty as usize].variants[variant_idx].fields[fi].ty;
        let fdst = project_val_field(ctx, mod_st, prog, dst, foff, fty);
        let av = lower_expr(ctx, mod_st, prog, args[ai], Option::Some(fty), Option::Some(fdst));
        if av.is_never { return CVal::never(); }
        let cv = ctx.coerce_val(mod_st, prog, av, fty, Option::Some(fdst));
        ctx.emit_copy_val_to_dst(mod_st, prog, cv, fdst);
        fi += 1usize;
    }
    dst
}

fn try_match_expected_enum_ctor(
    mod_st: &mut CModule,
    prog: &MonoProgram,
    fidx: usize,
    tp: &TypePathAst,
    expected_ty: Option<u32>,
) -> Option<(u32, usize)> with Alloc + div {
    let Option::Some(exp) = expected_ty else { return Option::None; };
    let mut exp_name = String::new();
    if let MonoTy::Enum { name, .. } = mod_st.wl.tys.get(exp) {
        exp_name = name.clone();
    } else {
        return Option::None;
    }
    let src = prog.file_src(fidx);
    let nsegs = tp.segs.len();
    if nsegs == 0usize { return Option::None; }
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
    if !matches_enum { return Option::None; }
    mod_st.wl.tys.ensure_layout(prog, exp);
    for vi in 0usize..mod_st.wl.tys.layouts[exp as usize].variants.len() {
        if mod_st.wl.tys.layouts[exp as usize].variants[vi].name.as_str() == var_name.as_str() {
            return Option::Some((exp, vi));
        }
    }
    Option::None
}

fn try_match_expected_assoc_self(
    mod_st: &CModule,
    prog: &MonoProgram,
    fidx: usize,
    tp: &TypePathAst,
    expected_ty: Option<u32>,
) -> Option<(u32, String)> with Alloc {
    if tp.segs.len() < 2usize { return Option::None; }
    let Option::Some(exp) = expected_ty else { return Option::None; };
    let src = prog.file_src(fidx);
    let prev = mono_path_seg_str(src, tp.segs[tp.segs.len() - 2usize].kind);
    let fn_nm = mono_path_seg_str(src, tp.segs[tp.segs.len() - 1usize].kind);
    if tp.segs[tp.segs.len() - 2usize].args.is_some() { return Option::None; }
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

fn lower_call_expr(
    ctx: &mut CFnCtx,
    mod_st: &mut CModule,
    prog: &MonoProgram,
    callee_id: ExprId,
    raw_args: &Vec<ArgAst>,
    expected_ty: Option<u32>,
    dst_opt: Option<CVal>,
) -> CVal with Alloc + div {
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
        return CVal::unit();
    };
    let ExprKind::Path(tp) = &cex.kind else {
        ctx.set_err("c_lower: non-path callee unsupported");
        return CVal::unit();
    };
    if tp.segs.len() == 0usize {
        return CVal::unit();
    }

    // 1. Local closure variable call `f(args...)`
    if tp.segs.len() == 1usize {
        let nm = mono_path_seg_str(src, tp.segs[0usize].kind);
        if let Option::Some(found) = ctx.lookup_local(nm.as_str()) {
            // A reference to a closure is called through it.
            let mut fn_val = found;
            let mut through_ref = false;
            for _ in 0u32..8u32 {
                let Option::Some(inner) = mod_st.wl.tys.deref_inner(fn_val.ty) else { break; };
                fn_val = deref_val_once(ctx, mod_st, prog, fn_val, inner);
                through_ref = true;
            }
            let (cl_ret_ty, phints) = lookup_local_closure_sig(ctx, mod_st, prog, nm.as_str(), expected_ty);
            if through_ref && phints.len() != non_g_args.len() {
                ctx.set_err("C back end: calling a closure through this reference is not supported");
                return CVal::unit();
            }
            let mut p_tys: Vec<u32> = Vec::with_capacity(non_g_args.len() + 1usize);
            let mut a_vals: Vec<CVal> = Vec::with_capacity(non_g_args.len());
            p_tys.push(mod_st.env_ptr_ty);
            for i in 0usize..non_g_args.len() {
                let ah = if i < phints.len() { Option::Some(phints[i]) } else { Option::None };
                let av = lower_expr(ctx, mod_st, prog, non_g_args[i], ah, Option::None);
                if av.is_never { return CVal::never(); }
                let pty = match ah { Option::Some(t) => t, Option::None => av.ty };
                p_tys.push(pty);
                let later_writes = c_any_may_write(arena, &non_g_args, i + 1usize);
                a_vals.push(if later_writes { ctx.snapshot_val(mod_st, prog, av) } else { av });
            }
            return ctx.emit_closure_call(
                mod_st, prog, fn_val, p_tys.as_slice(), a_vals.as_slice(), cl_ret_ty, dst_opt,
            );
        }
    }

    // 2. Effect operations
    let mut segs: Vec<String> = Vec::with_capacity(tp.segs.len());
    for si in 0usize..tp.segs.len() {
        segs.push(mono_path_seg_str(src, tp.segs[si].kind));
    }
    if let Option::Some(eff_v) = try_lower_effect_op_call(ctx, mod_st, prog, &segs, &non_g_args, expected_ty, dst_opt) {
        return eff_v;
    }

    // 3. Expected-type-guided Enum variant constructor
    if let Option::Some((ety, vidx)) = try_match_expected_enum_ctor(mod_st, prog, fidx, tp, expected_ty) {
        if !ty_is_incomplete(prog, mod_st, ety) || non_g_args.len() == 0usize {
            return lower_enum_tuple_ctor(ctx, mod_st, prog, ety, vidx, &non_g_args, dst_opt);
        }
    }

    // `T::m` is the method of `T`'s bound, whatever `T` stands for.
    if tp.segs.len() == 2usize {
        let head = mono_path_seg_str(prog.file_src(fidx), tp.segs[0usize].kind);
        let m = mono_path_seg_str(prog.file_src(fidx), tp.segs[1usize].kind);
        for i in 0usize..ctx.ty_subst.len() {
            if ctx.ty_subst[i].0.as_str() == head.as_str() && head.as_str() != "Self" {
                c_refuse_shadowed(mod_st, prog, ctx.ty_subst[i].1, m.as_str());
            }
        }
    }
    // 4 & 5. Evaluate arguments once, try expected-type assoc fn, then general `resolve_path_call`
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

    let mut arg_vals: Vec<CVal> = Vec::with_capacity(non_g_args.len());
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
            arg_vals.push(CVal::unit());
        } else {
            let ah = if i < call_arg_hints.len() { call_arg_hints[i] } else { Option::None };
            let mut av = lower_expr(ctx, mod_st, prog, non_g_args[i], ah, Option::None);
            if av.is_never { return CVal::never(); }
            if c_any_may_write(arena, &non_g_args, i + 1usize) { av = ctx.snapshot_val(mod_st, prog, av); }
            arg_tys.push(av.ty);
            arg_vals.push(av);
        }
    }

    if !has_cl {
        if let Option::Some((exp_self, assoc_nm)) = exp_assoc_opt {
            if ty_has_direct_targs_ready(prog, mod_st, exp_self) {
                if let Option::Some(raw_inst_idx) = mod_st.wl.resolve_assoc_fn(
                    prog, fidx, exp_self, assoc_nm.as_str(),
                    &tp.segs[tp.segs.len() - 1usize].args,
                    ctx.self_ty, &ctx.ty_subst, &ctx.const_subst, &arg_tys,
                ) {
                    let inst_idx = mod_st.wl.refine_inst_with_expected_ret(prog, raw_inst_idx, expected_ty);
                    return emit_inst_call(ctx, mod_st, prog, inst_idx, arg_vals.as_slice(), dst_opt);
                }
            }
        }
    }

    match mod_st.wl.resolve_path_call(
        prog, fidx, tp, ctx.self_ty, &ctx.ty_subst, &ctx.const_subst, &arg_tys,
    ) {
        ResolvedCall::Fn(mut inst_idx) => {
            if has_cl {
                let cfidx = mod_st.wl.insts[inst_idx].file_idx;
                let ciid = mod_st.wl.insts[inst_idx].item_id;
                let cmember = mod_st.wl.insts[inst_idx].impl_member_idx;
                let cself = mod_st.wl.insts[inst_idx].self_ty;
                let mut csub = clone_ty_sub(&mod_st.wl.insts[inst_idx].ty_subst);
                let ccsub = clone_const_sub(&mod_st.wl.insts[inst_idx].const_subst);
                for i in 0usize..non_g_args.len() {
                    if !is_cl_arg[i] { continue; }
                    let mut hints: Vec<u32> = Vec::new();
                    let mut f_nm = String::new();
                    let mut r_nm = String::new();
                    let mut r_hint: Option<u32> = Option::None;
                    if let Option::Some(cit) = prog.file_arena(cfidx).items.get(ciid) {
                        let f_opt: Option<&FnItem> = match cmember {
                            Option::None => match &cit.kind { ItemKind::Fn(f) => Option::Some(f), _ => Option::None },
                            Option::Some(mi) => match &cit.kind {
                                ItemKind::Impl(imp) => {
                                    if mi < imp.members.len() {
                                        match &imp.members[mi].kind { ImplMemberKind::Fn(f) => Option::Some(f), _ => Option::None }
                                    } else { Option::None }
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
                            r_hint = if rh.is_some() { rh } else { c_closure_ret_hint(prog, cfidx, f, r_nm.as_str(), expected_ty) };
                        }
                    }
                    let (fat_v, cl_ret_ty, _) = lower_closure_to_fat(ctx, mod_st, prog, non_g_args[i], &hints, r_hint);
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
            emit_inst_call(ctx, mod_st, prog, inst_idx, arg_vals.as_slice(), dst_opt)
        }
        ResolvedCall::EnumVariant { enum_ty, variant_idx } => {
            mod_st.wl.tys.ensure_layout(prog, enum_ty);
            let dst = ctx.dst_or_alloc(mod_st, prog, dst_opt, enum_ty);
            emit_zero_agg(ctx, mod_st, prog, dst);
            let discr = mod_st.wl.tys.layouts[enum_ty as usize].variants[variant_idx].discr;
            let da = ctx.addr_of_val(dst);
            ctx.body.push_str("    tl_st_u32(");
            ctx.body.push_str(da.as_str());
            ctx.body.push_str(", ");
            mono_push_u64_dec(&mut ctx.body, discr);
            ctx.body.push_str("u);\n");
            let mut fi: usize = 0usize;
            let n_vf = mod_st.wl.tys.layouts[enum_ty as usize].variants[variant_idx].fields.len();
            for ai in 0usize..arg_vals.len() {
                while fi < n_vf && mod_st.wl.tys.layouts[enum_ty as usize].variants[variant_idx].fields[fi].is_ghost
                    decreases n_vf - fi
                {
                    fi += 1usize;
                }
                if fi >= n_vf { break; }
                let foff = mod_st.wl.tys.layouts[enum_ty as usize].variants[variant_idx].fields[fi].offset;
                let fty = mod_st.wl.tys.layouts[enum_ty as usize].variants[variant_idx].fields[fi].ty;
                let fdst = project_val_field(ctx, mod_st, prog, dst, foff, fty);
                let cv = ctx.coerce_val(mod_st, prog, arg_vals[ai], fty, Option::Some(fdst));
                ctx.emit_copy_val_to_dst(mod_st, prog, cv, fdst);
                fi += 1usize;
            }
            dst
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
            let dst = ctx.dst_or_alloc(mod_st, prog, dst_opt, final_sty);
            emit_zero_agg(ctx, mod_st, prog, dst);
            let mut fi: usize = 0usize;
            let n_f = mod_st.wl.tys.layouts[final_sty as usize].fields.len();
            for ai in 0usize..arg_vals.len() {
                while fi < n_f && mod_st.wl.tys.layouts[final_sty as usize].fields[fi].is_ghost
                    decreases n_f - fi
                {
                    fi += 1usize;
                }
                if fi >= n_f { break; }
                let foff = mod_st.wl.tys.layouts[final_sty as usize].fields[fi].offset;
                let fty = mod_st.wl.tys.layouts[final_sty as usize].fields[fi].ty;
                let fdst = project_val_field(ctx, mod_st, prog, dst, foff, fty);
                let cv = ctx.coerce_val(mod_st, prog, arg_vals[ai], fty, Option::Some(fdst));
                ctx.emit_copy_val_to_dst(mod_st, prog, cv, fdst);
                fi += 1usize;
            }
            dst
        }
        ResolvedCall::Unresolved => {
            let mut msg = String::from_str("c_lower: unresolved call ");
            for si in 0usize..segs.len() {
                if si > 0usize { msg.push_str("::"); }
                msg.push_str(segs[si].as_str());
            }
            msg.push_str(" in ");
            msg.push_str(prog.file_mod_path(fidx));
            ctx.set_err(msg.as_str());
            CVal::unit()
        }
    }
}

fn lower_const_value_in_ctx(
    ctx: &mut CFnCtx,
    mod_st: &mut CModule,
    prog: &MonoProgram,
    c_fidx: usize,
    c_expr: ExprId,
    c_self_ty: Option<u32>,
    c_generic: bool,
    c_ty_id: u32,
    dst_opt: Option<CVal>,
) -> CVal with Alloc + div {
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
                        if let Option::Some(v) = c_eval_exact(prog, c_fidx, elems[ei], c_self_ty, &empty_c) {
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
                        let ro_sym = mod_st.intern_rodata(bytes);
                        if let Option::Some(dst) = dst_opt {
                            let da = ctx.addr_of_val(dst);
                            ctx.body.push_str("    tl_memcpy(");
                            ctx.body.push_str(da.as_str());
                            ctx.body.push_str(", ");
                            ctx.body.push_str(ro_sym.as_str());
                            ctx.body.push_str(", ");
                            mono_push_u32_dec(&mut ctx.body, total_sz);
                            ctx.body.push_str("u);\n");
                            return dst;
                        }
                        let pid = ctx.alloc_ptr_var();
                        ctx.body.push_str("    ");
                        c_push_var(&mut ctx.body, pid);
                        ctx.body.push_str(" = (u8 *)(tl_usize)");
                        ctx.body.push_str(ro_sym.as_str());
                        ctx.body.push_str(";\n");
                        return CVal { ty: c_ty_id, rep: VAL_PTR, var_id: pid, is_lval: false, is_never: false };
                    }
                }
            }
        }
    }
    // An integer constant is the value the shared folder computes; lowered as code, it would need
    // every method its initializer calls to exist at run time.
    // A generic `impl` is left to the code: the folder does not bind its parameters.
    if !c_generic && c_ty_id >= TY_U8 && c_ty_id <= TY_ISIZE {
        let empty_c: Vec<(String, u64)> = Vec::new();
        if let Option::Some(v) = eval_const_expr_at(prog, c_fidx, c_expr, c_ty_id, c_self_ty, &empty_c) {
            let dst = ctx.dst_or_alloc(mod_st, prog, dst_opt, c_ty_id);
            let ce = c_scalar_const_expr(&mod_st.wl.tys, c_ty_id, v);
            ctx.emit_store_scalar(mod_st, dst, ce.as_str());
            return dst;
        }
    }
    let saved_fidx = ctx.file_idx;
    let saved_self = ctx.self_ty;
    ctx.file_idx = c_fidx;
    ctx.self_ty = c_self_ty;
    let v = lower_expr(ctx, mod_st, prog, c_expr, Option::Some(c_ty_id), dst_opt);
    ctx.file_idx = saved_fidx;
    ctx.self_ty = saved_self;
    v
}

// ---- Comparison Operators in Function Bodies --------------------------------------------------------

/// The variant constructor `eid` calls, when it builds the enum `ty`.
fn c_ctor_of(
    mod_st: &mut CModule,
    prog: &MonoProgram,
    fidx: usize,
    eid: ExprId,
    ty: Option<u32>,
) -> Option<(u32, usize, Vec<ExprId>)> with Alloc + div {
    let arena = prog.file_arena(fidx);
    let Option::Some(ex) = arena.exprs.get(eid) else {
        return Option::None;
    };
    let ExprKind::Call { callee, args } = &ex.kind else {
        return Option::None;
    };
    let Option::Some(cex) = arena.exprs.get(*callee) else {
        return Option::None;
    };
    let ExprKind::Path(tp) = &cex.kind else {
        return Option::None;
    };
    let Option::Some((ety, vidx)) = try_match_expected_enum_ctor(mod_st, prog, fidx, tp, ty) else {
        return Option::None;
    };
    let mut vals: Vec<ExprId> = Vec::with_capacity(args.len());
    for i in 0usize..args.len() {
        if !args[i].is_ghost {
            vals.push(args[i].expr);
        }
    }
    Option::Some((ety, vidx, vals))
}

/// Lowers the two operands of a comparison, left first. A variant constructor is built at the
/// other operand's type: its own arguments need not fix every type argument (`Result::Ok(())`).
fn c_lower_cmp_operands(
    ctx: &mut CFnCtx,
    mod_st: &mut CModule,
    prog: &MonoProgram,
    lhs: ExprId,
    rhs: ExprId,
) -> (CVal, CVal) with Alloc + div {
    let fidx = ctx.file_idx;
    let no_extra: Vec<(String, u32)> = Vec::new();
    let rhs_ty = peek_expr_ty(ctx, mod_st, prog, rhs, &no_extra, 0u32);
    let lv = match c_ctor_of(mod_st, prog, fidx, lhs, rhs_ty) {
        Option::Some((ety, vidx, vals)) if c_ctor_of(mod_st, prog, fidx, rhs, rhs_ty).is_none() => {
            lower_enum_tuple_ctor(ctx, mod_st, prog, ety, vidx, &vals, Option::None)
        }
        _ => lower_expr(ctx, mod_st, prog, lhs, Option::None, Option::None),
    };
    if lv.is_never {
        return (CVal::never(), CVal::never());
    }
    let lv = if c_may_write(prog.file_arena(fidx), rhs) { ctx.snapshot_val(mod_st, prog, lv) } else { lv };
    let rv = match c_ctor_of(mod_st, prog, fidx, rhs, Option::Some(lv.ty)) {
        Option::Some((ety, vidx, vals)) => lower_enum_tuple_ctor(ctx, mod_st, prog, ety, vidx, &vals, Option::None),
        Option::None => lower_expr(ctx, mod_st, prog, rhs, Option::Some(lv.ty), Option::None),
    };
    (lv, rv)
}

/// Derefs both comparison operands while both are references: `&&a == &&b` compares `a` and `b`.
fn c_strip_ref_pair(
    ctx: &mut CFnCtx,
    mod_st: &mut CModule,
    prog: &MonoProgram,
    lv: CVal,
    rv: CVal,
) -> (CVal, CVal) with Alloc + div {
    let mut a = lv;
    let mut b = rv;
    for _hop in 0usize..16usize {
        let ia: Option<u32> = match mod_st.wl.tys.get(a.ty) {
            MonoTy::Ref(t) | MonoTy::MutRef(t) => Option::Some(*t),
            _ => Option::None,
        };
        let ib: Option<u32> = match mod_st.wl.tys.get(b.ty) {
            MonoTy::Ref(t) | MonoTy::MutRef(t) => Option::Some(*t),
            _ => Option::None,
        };
        let Option::Some(x) = ia else { break; };
        let Option::Some(y) = ib else { break; };
        a = deref_val_once(ctx, mod_st, prog, a, x);
        b = deref_val_once(ctx, mod_st, prog, b, y);
    }
    (a, b)
}

/// The discriminant when `id`, behind any `&`, is written `E::V` for a payload-free variant `V`
/// of the enum `ty`, as in `ty != &HirType::Error`. Comparing with it compares tags.
fn c_unit_variant_discr(
    mod_st: &mut CModule,
    prog: &MonoProgram,
    fidx: usize,
    id: ExprId,
    ty: u32,
) -> Option<u64> with Alloc + div {
    let src = prog.file_src(fidx);
    let arena = prog.file_arena(fidx);
    let mut cur = id;
    let mut segs: Vec<String> = Vec::new();
    for _hop in 0usize..16usize {
        let Option::Some(ex) = arena.exprs.get(cur) else { return Option::None; };
        match &ex.kind {
            ExprKind::Unary { op, operand } => match op {
                UnOp::Ref => { cur = *operand; }
                _ => return Option::None,
            },
            ExprKind::Path(p) => {
                for i in 0usize..p.segs.len() {
                    segs.push(mono_path_seg_str(src, p.segs[i].kind));
                }
                break;
            }
            _ => return Option::None,
        }
    }
    if segs.len() < 2usize {
        return Option::None;
    }
    let is_named = match mod_st.wl.tys.get(ty) {
        MonoTy::Enum { name, .. } => name.as_str() == segs[segs.len() - 2usize].as_str(),
        _ => false,
    };
    if !is_named {
        return Option::None;
    }
    mod_st.wl.tys.ensure_layout(prog, ty);
    if mod_st.wl.tys.layouts[ty as usize].tag_size != 4u32 {
        return Option::None;
    }
    for vi in 0usize..mod_st.wl.tys.layouts[ty as usize].variants.len() {
        let v = &mod_st.wl.tys.layouts[ty as usize].variants[vi];
        if v.payload_size == 0u32 && v.name.as_str() == segs[segs.len() - 1usize].as_str() {
            return Option::Some(v.discr);
        }
    }
    Option::None
}

/// False when a `src` value cannot be put in a `dst` slot without losing data. The two types then
/// differ only because the back end inferred one of them badly (`Option::None` alone does not say
/// what `Some` holds).
fn c_copy_keeps_value(mod_st: &mut CModule, prog: &MonoProgram, src: u32, dst: u32, depth: u32) -> bool with Alloc + div {
    if src == dst {
        return true;
    }
    if depth >= 8u32 {
        return false;
    }
    let ssz = mod_st.wl.tys.size_of(prog, src);
    let dsz = mod_st.wl.tys.size_of(prog, dst);
    if ssz == 0u32 {
        return dsz == 0u32 || src == TY_NEVER;
    }
    if ssz > dsz {
        return false;
    }
    if (mod_st.wl.tys.is_ref_or_ptr(src) && mod_st.wl.tys.is_ref_or_ptr(dst))
        || (mod_st.wl.tys.is_fat_slice(src) && mod_st.wl.tys.is_fat_slice(dst))
        || (ssz == dsz && is_c_scalar_ty(&mod_st.wl.tys, src) && is_c_scalar_ty(&mod_st.wl.tys, dst))
    {
        return true;
    }
    let src_arr: Option<(u32, u64)> = match mod_st.wl.tys.get(src) {
        MonoTy::Array(e, n) => Option::Some((*e, *n)),
        _ => Option::None,
    };
    if let Option::Some((ea, len)) = src_arr {
        let dst_arr: Option<(u32, u64)> = match mod_st.wl.tys.get(dst) {
            MonoTy::Array(e, n) => Option::Some((*e, *n)),
            _ => Option::None,
        };
        let Option::Some((eb, dlen)) = dst_arr else { return false; };
        return len == dlen && c_copy_keeps_value(mod_st, prog, ea, eb, depth + 1u32);
    }
    let same_head = match mod_st.wl.tys.get(src) {
        MonoTy::Enum { mod_path: ma, name: na, .. } => match mod_st.wl.tys.get(dst) {
            MonoTy::Enum { mod_path: mb, name: nb, .. } => ma.as_str() == mb.as_str() && na.as_str() == nb.as_str(),
            _ => false,
        },
        MonoTy::Struct { mod_path: ma, name: na, .. } => match mod_st.wl.tys.get(dst) {
            MonoTy::Struct { mod_path: mb, name: nb, .. } => ma.as_str() == mb.as_str() && na.as_str() == nb.as_str(),
            _ => false,
        },
        MonoTy::Tuple(a) => match mod_st.wl.tys.get(dst) {
            MonoTy::Tuple(b) => a.len() == b.len(),
            _ => false,
        },
        _ => false,
    };
    if !same_head {
        return false;
    }
    mod_st.wl.tys.ensure_layout(prog, src);
    mod_st.wl.tys.ensure_layout(prog, dst);
    let nv = mod_st.wl.tys.layouts[src as usize].variants.len();
    if nv != mod_st.wl.tys.layouts[dst as usize].variants.len() {
        return false;
    }
    // Placement of every run-time field of `src` must be the same in `dst`.
    let mut pairs: Vec<(u32, u32)> = Vec::new();
    let n_outer = if nv == 0usize { 1usize } else { nv };
    for v in 0usize..n_outer {
        let n = if nv == 0usize {
            mod_st.wl.tys.layouts[src as usize].fields.len()
        } else {
            mod_st.wl.tys.layouts[src as usize].variants[v].fields.len()
        };
        let m = if nv == 0usize {
            mod_st.wl.tys.layouts[dst as usize].fields.len()
        } else {
            mod_st.wl.tys.layouts[dst as usize].variants[v].fields.len()
        };
        for i in 0usize..n {
            let a = if nv == 0usize {
                &mod_st.wl.tys.layouts[src as usize].fields[i]
            } else {
                &mod_st.wl.tys.layouts[src as usize].variants[v].fields[i]
            };
            if a.is_ghost || a.size == 0u32 {
                continue;
            }
            if i >= m {
                return false;
            }
            let b = if nv == 0usize {
                &mod_st.wl.tys.layouts[dst as usize].fields[i]
            } else {
                &mod_st.wl.tys.layouts[dst as usize].variants[v].fields[i]
            };
            if a.offset != b.offset || a.size != b.size {
                return false;
            }
            pairs.push((a.ty, b.ty));
        }
    }
    for i in 0usize..pairs.len() {
        if !c_copy_keeps_value(mod_st, prog, pairs[i].0, pairs[i].1, depth + 1u32) {
            return false;
        }
    }
    true
}

/// Both operands of a comparison must be lowered at one type, up to slice mutability.
fn c_same_cmp_ty(tys: &MonoTyArena, a: u32, b: u32) -> bool {
    if a == b {
        return true;
    }
    let ea: Option<u32> = match tys.get(a) {
        MonoTy::Slice(e) | MonoTy::MutSlice(e) => Option::Some(*e),
        _ => Option::None,
    };
    let eb: Option<u32> = match tys.get(b) {
        MonoTy::Slice(e) | MonoTy::MutSlice(e) => Option::Some(*e),
        _ => Option::None,
    };
    let Option::Some(x) = ea else { return false; };
    let Option::Some(y) = eb else { return false; };
    x == y
}

/// True iff `inst_idx` is the function being lowered. `*self == *other` inside `impl Eq` means the
/// structural `==`, not a call to itself.
fn c_is_current_inst(ctx: &CFnCtx, mod_st: &CModule, inst_idx: usize) -> bool {
    mod_st.wl.insts[inst_idx].file_idx == ctx.file_idx
        && mod_st.wl.insts[inst_idx].item_id == ctx.item_id
        && mod_st.wl.insts[inst_idx].impl_member_idx == ctx.impl_member_idx
        && mod_st.wl.insts[inst_idx].self_ty == ctx.self_ty
}

fn c_emit_bool(
    ctx: &mut CFnCtx,
    mod_st: &mut CModule,
    prog: &MonoProgram,
    dst_opt: Option<CVal>,
    expr: &str,
) -> CVal with Alloc + div {
    let dst = ctx.dst_or_alloc(mod_st, prog, dst_opt, TY_BOOL);
    ctx.emit_store_scalar(mod_st, dst, expr);
    dst
}

/// Lowers `a == b` or `a != b`, both operands already deref'd. `None` means the operands are
/// scalars (words, raw pointers, fieldless enum tags) that the caller compares inline.
fn c_lower_eq(
    ctx: &mut CFnCtx,
    mod_st: &mut CModule,
    prog: &MonoProgram,
    op: BinOp,
    a: CVal,
    b: CVal,
    lhs: ExprId,
    rhs: ExprId,
    dst_opt: Option<CVal>,
) -> Option<CVal> with Alloc + div {
    let ne = op == BinOp::Ne;
    let cls = c_cmp_class(mod_st, prog, a.ty);
    // The `impl Eq` this comparison calls, unless this is that very method.
    let mut explicit: Option<usize> = Option::None;
    if let CCmpClass::Sum | CCmpClass::Product = cls {
        if let CCmpImpl::Explicit(inst) = c_cmp_impl(mod_st, prog, a.ty, "eq", "Eq") {
            if !c_is_current_inst(ctx, mod_st, inst) {
                explicit = Option::Some(inst);
            }
        }
    }
    let is_sum = match cls { CCmpClass::Sum => explicit.is_none() && !c_is_tag_only(mod_st, prog, a.ty), _ => false };
    if is_sum {
        // `x == E::V` compares the tag alone, whatever type arguments `E::V` was lowered at.
        let fidx = ctx.file_idx;
        let tagged: Option<(CVal, u64)> = match c_unit_variant_discr(mod_st, prog, fidx, rhs, a.ty) {
            Option::Some(d) => Option::Some((a, d)),
            Option::None => match c_unit_variant_discr(mod_st, prog, fidx, lhs, a.ty) {
                Option::Some(d) => Option::Some((b, d)),
                Option::None => Option::None,
            },
        };
        if let Option::Some((other, discr)) = tagged {
            let oa = ctx.addr_of_val(other);
            let mut ce = String::from_str("(u8)((tl_ld_u32(");
            ce.push_str(oa.as_str());
            ce.push_str(if ne { ") != " } else { ") == " });
            mono_push_u64_dec(&mut ce, discr);
            ce.push_str("u) ? 1u : 0u)");
            return Option::Some(c_emit_bool(ctx, mod_st, prog, dst_opt, ce.as_str()));
        }
    }
    if !c_same_cmp_ty(&mod_st.wl.tys, a.ty, b.ty) {
        let mut msg = String::from_str("C back end: the operands of `==`/`!=` were lowered at different types: ");
        canonical_mono_ty_desc(&mod_st.wl.tys, a.ty, &mut msg, 0u32);
        msg.push_str(" and ");
        canonical_mono_ty_desc(&mod_st.wl.tys, b.ty, &mut msg, 0u32);
        ctx.set_err(msg.as_str());
        return Option::Some(CVal::never());
    }
    let mut is_str = false;
    match cls {
        CCmpClass::Word | CCmpClass::Addr => return Option::None,
        CCmpClass::Zst => {
            let e = if ne { "(u8)0u" } else { "(u8)1u" };
            return Option::Some(c_emit_bool(ctx, mod_st, prog, dst_opt, e));
        }
        CCmpClass::Str => {
            is_str = true;
        }
        CCmpClass::Sum | CCmpClass::Product => {
            if explicit.is_none() && c_is_tag_only(mod_st, prog, a.ty) {
                return Option::None;
            }
        }
        _ => {}
    }
    if let Option::Some(inst) = explicit {
        // `eq(&self, &Self)`: both operands go by reference.
        let pa = adapt_method_receiver(ctx, mod_st, prog, a, 0u32, 1u8);
        let pb = adapt_method_receiver(ctx, mod_st, prog, b, 0u32, 1u8);
        let call_args: [CVal; 2] = [pa, pb];
        let eq_res = emit_inst_call(ctx, mod_st, prog, inst, call_args.as_slice(), dst_opt);
        if ne {
            let se = ctx.load_scalar_expr(mod_st, prog, eq_res);
            let mut neg = String::from_str("(u8)((");
            neg.push_str(se.as_str());
            neg.push_str(") == 0u ? 1u : 0u)");
            ctx.emit_store_scalar(mod_st, eq_res, neg.as_str());
        }
        return Option::Some(eq_res);
    }
    let sym = if is_str { String::from_str("tl_str_eq") } else { c_cmp_helper(mod_st, prog, a.ty, false) };
    let aa = ctx.addr_of_val(a);
    let ba = ctx.addr_of_val(b);
    let call = c_cmp_call(sym.as_str(), aa.as_str(), ba.as_str());
    if !ne {
        return Option::Some(c_emit_bool(ctx, mod_st, prog, dst_opt, call.as_str()));
    }
    let mut neg = String::from_str("(u8)(");
    neg.push_str(call.as_str());
    neg.push_str(" == 0u ? 1u : 0u)");
    Option::Some(c_emit_bool(ctx, mod_st, prog, dst_opt, neg.as_str()))
}

/// Lowers `a < b`, `<=`, `>` or `>=`, both operands already deref'd. `None` means the operands are
/// scalars that the caller compares inline.
fn c_lower_ord(
    ctx: &mut CFnCtx,
    mod_st: &mut CModule,
    prog: &MonoProgram,
    op: BinOp,
    a: CVal,
    b: CVal,
    dst_opt: Option<CVal>,
) -> Option<CVal> with Alloc + div {
    if !c_same_cmp_ty(&mod_st.wl.tys, a.ty, b.ty) {
        ctx.set_err("C back end: the operands of an ordering were lowered at different types");
        return Option::Some(CVal::never());
    }
    match c_cmp_class(mod_st, prog, a.ty) {
        CCmpClass::Word | CCmpClass::Addr => return Option::None,
        CCmpClass::Zst => {
            let e = if op == BinOp::Le || op == BinOp::Ge { "(u8)1u" } else { "(u8)0u" };
            return Option::Some(c_emit_bool(ctx, mod_st, prog, dst_opt, e));
        }
        _ => {}
    }
    if is_fieldless_enum(mod_st, prog, a.ty) {
        // Declaration order, unless a hand-written `impl Ord` says otherwise. Inside that `cmp`,
        // `<` on its own type means declaration order, not a call to itself.
        match c_cmp_impl(mod_st, prog, a.ty, "cmp", "Ord") {
            CCmpImpl::Explicit(inst) if !c_is_current_inst(ctx, mod_st, inst) => {}
            CCmpImpl::Explicit(_) => return Option::None,
            _ => if c_is_tag_only(mod_st, prog, a.ty) { return Option::None; },
        }
    }
    let sym = c_cmp_helper(mod_st, prog, a.ty, true);
    let aa = ctx.addr_of_val(a);
    let ba = ctx.addr_of_val(b);
    let call = c_cmp_call(sym.as_str(), aa.as_str(), ba.as_str());
    let mut be = String::from_str("(u8)(");
    be.push_str(call.as_str());
    if op == BinOp::Lt { be.push_str(" == 0u ? 1u : 0u)"); }
    else if op == BinOp::Le { be.push_str(" != 2u ? 1u : 0u)"); }
    else if op == BinOp::Gt { be.push_str(" == 2u ? 1u : 0u)"); }
    else { be.push_str(" != 0u ? 1u : 0u)"); }
    Option::Some(c_emit_bool(ctx, mod_st, prog, dst_opt, be.as_str()))
}

// ---- Complete Expression Lowering (`lower_expr`) ----------------------------------------------------

fn lower_expr(
    ctx: &mut CFnCtx,
    mod_st: &mut CModule,
    prog: &MonoProgram,
    expr_id: ExprId,
    expected_ty: Option<u32>,
    dst_opt: Option<CVal>,
) -> CVal with Alloc + div {
    let fidx = ctx.file_idx;
    let src = prog.file_src(fidx);
    let arena = prog.file_arena(fidx);
    let Option::Some(ex) = arena.exprs.get(expr_id) else {
        return CVal::unit();
    };

    match &ex.kind {
        ExprKind::Error
        | ExprKind::Quant { .. }
        | ExprKind::Calc { .. }
        | ExprKind::Induction { .. }
        | ExprKind::Quote { .. }
        | ExprKind::Splice(_)
        | ExprKind::ByExpr(_) => CVal::unit(),

        ExprKind::Lit(lit) => match lit {
            LitAst::Bool(b) => {
                let dst = ctx.dst_or_alloc(mod_st, prog, dst_opt, TY_BOOL);
                ctx.emit_store_scalar(mod_st, dst, if *b { "(u8)1u" } else { "(u8)0u" });
                dst
            }
            LitAst::Char(c) => {
                let dst = ctx.dst_or_alloc(mod_st, prog, dst_opt, TY_CHAR);
                let ce = c_scalar_const_expr(&mod_st.wl.tys, TY_CHAR, (*c as u32) as u64);
                ctx.emit_store_scalar(mod_st, dst, ce.as_str());
                dst
            }
            LitAst::Byte(b) => {
                let dst = ctx.dst_or_alloc(mod_st, prog, dst_opt, TY_U8);
                let ce = c_scalar_const_expr(&mod_st.wl.tys, TY_U8, *b as u64);
                ctx.emit_store_scalar(mod_st, dst, ce.as_str());
                dst
            }
            LitAst::Int { neg, data } => {
                let ity = int_suffix_to_ty(data.suffix, expected_ty);
                let raw = match data.value_u64 { Option::Some(x) => x, Option::None => 0u64 };
                let v = if *neg { 0u64.wrapping_sub(raw) } else { raw };
                // The front end range-checks literals, so a misfit is a wrong inference here.
                if data.value_u64.is_none() || !(c_int_fits(ity, v) || (ity >= TY_I8 && c_int_fits(ity, 0u64.wrapping_sub(v)))) {
                    ctx.set_err("C back end: an integer literal does not fit its inferred type; suffix it");
                }
                let dst = ctx.dst_or_alloc(mod_st, prog, dst_opt, ity);
                let ce = c_scalar_const_expr(&mod_st.wl.tys, ity, v);
                ctx.emit_store_scalar(mod_st, dst, ce.as_str());
                dst
            }
            LitAst::Str(sp) | LitAst::RawStr { span: sp, .. } | LitAst::ByteStr(sp) => {
                let (bs, ty) = match lit {
                    LitAst::ByteStr(_) => (decode_byte_str_lit_bytes(src, *sp), mod_st.wl.tys.intern(MonoTy::Slice(TY_U8))),
                    _ => (decode_str_lit_bytes(src, *sp), TY_STR),
                };
                let blen = bs.len() as u64;
                let ro_sym = mod_st.intern_rodata(bs);
                let dst = ctx.dst_or_alloc(mod_st, prog, dst_opt, ty);
                let da = ctx.addr_of_val(dst);
                ctx.body.push_str("    tl_st_ptr(");
                ctx.body.push_str(da.as_str());
                ctx.body.push_str(", (u8 *)(tl_usize)");
                ctx.body.push_str(ro_sym.as_str());
                ctx.body.push_str(");\n    tl_st_u64(");
                ctx.body.push_str(da.as_str());
                ctx.body.push_str(" + 8, ");
                mono_push_u64_dec(&mut ctx.body, blen);
                ctx.body.push_str("UL);\n");
                dst
            }
            LitAst::FStr(_) => {
                mod_st.record_err("C back end: format strings (`f\"..\"`) are not compiled");
                CVal::unit()
            }
        },

        ExprKind::Path(tp) => {
            if tp.segs.len() == 0usize {
                return CVal::unit();
            }
            // 1. Local variable or const generic parameter
            if tp.segs.len() == 1usize {
                let nm = mono_path_seg_str(src, tp.segs[0usize].kind);
                if let Option::Some(lv) = ctx.lookup_local(nm.as_str()) {
                    return lv;
                }
                if let Option::Some(cv) = lookup_const_subst(&ctx.const_subst, nm.as_str()) {
                    let ity = match expected_ty {
                        Option::Some(et) => if mod_st.wl.tys.is_int(et) { et } else { TY_USIZE },
                        Option::None => TY_USIZE,
                    };
                    let dst = ctx.dst_or_alloc(mod_st, prog, dst_opt, ity);
                    let ce = c_scalar_const_expr(&mod_st.wl.tys, ity, cv);
                    ctx.emit_store_scalar(mod_st, dst, ce.as_str());
                    return dst;
                }
            }

            // 2. Expected-type unit enum variant
            if let Option::Some((ety, vidx)) = try_match_expected_enum_ctor(mod_st, prog, fidx, tp, expected_ty) {
                let dst = ctx.dst_or_alloc(mod_st, prog, dst_opt, ety);
                emit_zero_agg(ctx, mod_st, prog, dst);
                let discr = mod_st.wl.tys.layouts[ety as usize].variants[vidx].discr;
                let da = ctx.addr_of_val(dst);
                ctx.body.push_str("    tl_st_u32(");
                ctx.body.push_str(da.as_str());
                ctx.body.push_str(", ");
                mono_push_u64_dec(&mut ctx.body, discr);
                ctx.body.push_str("u);\n");
                return dst;
            }

            // 3. Resolved enum unit variant
            if let Option::Some((ety, vidx)) =
                mod_st.wl.resolve_enum_variant(prog, fidx, tp, ctx.self_ty, &ctx.ty_subst, &ctx.const_subst)
            {
                let dst = ctx.dst_or_alloc(mod_st, prog, dst_opt, ety);
                emit_zero_agg(ctx, mod_st, prog, dst);
                let discr = mod_st.wl.tys.layouts[ety as usize].variants[vidx].discr;
                let da = ctx.addr_of_val(dst);
                ctx.body.push_str("    tl_st_u32(");
                ctx.body.push_str(da.as_str());
                ctx.body.push_str(", ");
                mono_push_u64_dec(&mut ctx.body, discr);
                ctx.body.push_str("u);\n");
                return dst;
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
                            return lower_const_value_in_ctx(ctx, mod_st, prog, *cf, c.value, Option::None, false, cty, dst_opt);
                        }
                    }
                }
                if prog.structs.contains_key(&fk) {
                    if let Option::Some(st) = mod_st.wl.resolve_named_type(prog, fk.as_str(), Vec::new()) {
                        return CVal::zst(st);
                    }
                }
            }

            // 5. Associated const `Type::CONST`
            if tp.segs.len() >= 2usize {
                let cname = segs[segs.len() - 1usize].as_str();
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
                        if let Option::Some(ait) = prog.file_arena(*af).items.get(*ai) {
                            if let ItemKind::Impl(imp) = &ait.kind {
                                if *ami < imp.members.len() {
                                    if let ImplMemberKind::AssocConstDef { ty, value, .. } = &imp.members[*ami].kind {
                                        let empty_t: Vec<(String, u32)> = Vec::new();
                                        let empty_c: Vec<(String, u64)> = Vec::new();
                                        let cty = resolve_type_ast(prog, &mut mod_st.wl.tys, *af, *ty, Option::Some(pty), &empty_t, &empty_c);
                                        return lower_const_value_in_ctx(ctx, mod_st, prog, *af, *value, Option::Some(pty), imp.generics.len() > 0usize, cty, dst_opt);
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
                if is_law_ref_struct_c(mod_st, prog, et) {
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
                let dst = ctx.dst_or_alloc(mod_st, prog, dst_opt, lty);
                if c_ty_kind(prog, &mut mod_st.wl.tys, lty) == CK_SCALAR {
                    let ce = c_scalar_const_expr(&mod_st.wl.tys, lty, h);
                    ctx.emit_store_scalar(mod_st, dst, ce.as_str());
                } else {
                    let da = ctx.addr_of_val(dst);
                    ctx.body.push_str("    tl_st_u64(");
                    ctx.body.push_str(da.as_str());
                    ctx.body.push_str(", ");
                    mono_push_u64_dec(&mut ctx.body, h);
                    ctx.body.push_str("UL);\n");
                }
                return dst;
            }
            // Nothing this back end knows: compiling it as `()` would compute another program.
            let mut what = String::from_str("C back end: cannot compile the path `");
            for si in 0usize..segs.len() {
                if si > 0usize { what.push_str("::"); }
                what.push_str(segs[si].as_str());
            }
            what.push_str("`");
            mod_st.record_err(what.as_str());
            CVal::unit()
        }

        ExprKind::QualPath(qp) => {
            let sty = resolve_type_ast(
                prog, &mut mod_st.wl.tys, fidx, qp.self_ty, ctx.self_ty, &ctx.ty_subst, &ctx.const_subst,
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
                    if let Option::Some(ait) = prog.file_arena(*af).items.get(*ai) {
                        if let ItemKind::Impl(imp) = &ait.kind {
                            if *ami < imp.members.len() {
                                if let ImplMemberKind::AssocConstDef { ty, value, .. } = &imp.members[*ami].kind {
                                    let empty_t: Vec<(String, u32)> = Vec::new();
                                    let empty_c: Vec<(String, u64)> = Vec::new();
                                    let cty = resolve_type_ast(prog, &mut mod_st.wl.tys, *af, *ty, Option::Some(sty), &empty_t, &empty_c);
                                    return lower_const_value_in_ctx(ctx, mod_st, prog, *af, *value, Option::Some(sty), imp.generics.len() > 0usize, cty, dst_opt);
                                }
                            }
                        }
                    }
                }
            }
            mod_st.record_err("C back end: cannot compile a `<T as Trait>::..` path that is not an associated const");
            CVal::unit()
        }

        ExprKind::Tuple(args) => {
            let mut non_g: Vec<ExprId> = Vec::with_capacity(args.len());
            for i in 0usize..args.len() {
                if !args[i].is_ghost { non_g.push(args[i].expr); }
            }
            if non_g.len() == 0usize { return CVal::unit(); }
            if non_g.len() == 1usize && args.len() > 1usize {
                return lower_expr(ctx, mod_st, prog, non_g[0usize], expected_ty, dst_opt);
            }
            let mut exp_elems: Vec<Option<u32>> = Vec::with_capacity(non_g.len());
            for i in 0usize..non_g.len() {
                let mut eopt: Option<u32> = Option::None;
                if let Option::Some(et) = expected_ty {
                    if let MonoTy::Tuple(ts) = mod_st.wl.tys.get(et) {
                        if i < ts.len() { eopt = Option::Some(ts[i]); }
                    }
                }
                exp_elems.push(eopt);
            }
            let mut vals: Vec<CVal> = Vec::with_capacity(non_g.len());
            let mut elem_tys: Vec<u32> = Vec::with_capacity(non_g.len());
            for i in 0usize..non_g.len() {
                let v = lower_expr(ctx, mod_st, prog, non_g[i], exp_elems[i], Option::None);
                if v.is_never { return CVal::never(); }
                let mut cv = match exp_elems[i] {
                    Option::Some(et) => ctx.coerce_val(mod_st, prog, v, et, Option::None),
                    Option::None => v,
                };
                if c_any_may_write(arena, &non_g, i + 1usize) { cv = ctx.snapshot_val(mod_st, prog, cv); }
                elem_tys.push(cv.ty);
                vals.push(cv);
            }
            let tup_ty = mod_st.wl.tys.intern(MonoTy::Tuple(elem_tys));
            let dst = ctx.dst_or_alloc(mod_st, prog, dst_opt, tup_ty);
            mod_st.wl.tys.ensure_layout(prog, tup_ty);
            emit_zero_agg(ctx, mod_st, prog, dst);
            for i in 0usize..vals.len() {
                let foff = mod_st.wl.tys.layouts[tup_ty as usize].fields[i].offset;
                let fty = mod_st.wl.tys.layouts[tup_ty as usize].fields[i].ty;
                let fdst = project_val_field(ctx, mod_st, prog, dst, foff, fty);
                ctx.emit_copy_val_to_dst(mod_st, prog, vals[i], fdst);
            }
            dst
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
                return CVal::zst(aty);
            }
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
                            if let Option::Some(v) = c_eval_exact(prog, fidx, es[i], ctx.self_ty, &ctx.const_subst) {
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
                            let ro_sym = mod_st.intern_rodata(bytes);
                            if let Option::Some(dst) = dst_opt {
                                let da = ctx.addr_of_val(dst);
                                ctx.body.push_str("    tl_memcpy(");
                                ctx.body.push_str(da.as_str());
                                ctx.body.push_str(", ");
                                ctx.body.push_str(ro_sym.as_str());
                                ctx.body.push_str(", ");
                                mono_push_u32_dec(&mut ctx.body, total_sz);
                                ctx.body.push_str("u);\n");
                                return dst;
                            }
                            let pid = ctx.alloc_ptr_var();
                            ctx.body.push_str("    ");
                            c_push_var(&mut ctx.body, pid);
                            ctx.body.push_str(" = (u8 *)(tl_usize)");
                            ctx.body.push_str(ro_sym.as_str());
                            ctx.body.push_str(";\n");
                            return CVal { ty: aty, rep: VAL_PTR, var_id: pid, is_lval: false, is_never: false };
                        }
                    }
                }
            }
            let mut vals: Vec<CVal> = Vec::with_capacity(es.len());
            for i in 0usize..es.len() {
                let mut v = lower_expr(ctx, mod_st, prog, es[i], elem_hint, Option::None);
                if v.is_never { return CVal::never(); }
                for j in (i + 1usize)..es.len() {
                    if c_may_write(arena, es[j]) { v = ctx.snapshot_val(mod_st, prog, v); break; }
                }
                if elem_hint.is_none() { elem_hint = Option::Some(v.ty); }
                vals.push(v);
            }
            let ety = match elem_hint { Option::Some(x) => x, Option::None => TY_U8 };
            let aty = mod_st.wl.tys.intern(MonoTy::Array(ety, es.len() as u64));
            let esz = mod_st.wl.tys.size_of(prog, ety);
            let eal = mod_st.wl.tys.align_of(prog, ety);
            let stride = mono_align_up(esz, eal);
            let dst = ctx.dst_or_alloc(mod_st, prog, dst_opt, aty);
            for i in 0usize..vals.len() {
                let edst = project_val_field(ctx, mod_st, prog, dst, u32::truncate(i).wrapping_mul(stride), ety);
                let cv = ctx.coerce_val(mod_st, prog, vals[i], ety, Option::Some(edst));
                ctx.emit_copy_val_to_dst(mod_st, prog, cv, edst);
            }
            dst
        }

        ExprKind::Repeat { elem, count } => {
            let mut elem_hint: Option<u32> = Option::None;
            if let Option::Some(et) = expected_ty {
                match mod_st.wl.tys.get(et) {
                    MonoTy::Array(e, _) | MonoTy::Slice(e) | MonoTy::MutSlice(e) => {
                        elem_hint = Option::Some(*e);
                    }
                    _ => {}
                }
            }
            let n = match eval_const_expr_at(prog, fidx, *count, TY_USIZE, ctx.self_ty, &ctx.const_subst) {
                Option::Some(v) => v,
                Option::None => {
                    mod_st.record_err("C back end: a repeat count that cannot be evaluated is not supported");
                    0u64
                }
            };
            if let Option::Some(0u64) = c_eval_exact(prog, fidx, *elem, ctx.self_ty, &ctx.const_subst) {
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
                    let dst = ctx.dst_or_alloc(mod_st, prog, dst_opt, aty);
                    emit_zero_agg(ctx, mod_st, prog, dst);
                    return dst;
                }
            }
            let ev = lower_expr(ctx, mod_st, prog, *elem, elem_hint, Option::None);
            if ev.is_never { return CVal::never(); }
            let ety = match elem_hint { Option::Some(x) => x, Option::None => ev.ty };
            let cv = ctx.coerce_val(mod_st, prog, ev, ety, Option::None);
            let mv = ctx.materialize_val(mod_st, prog, cv, Option::None);
            let aty = mod_st.wl.tys.intern(MonoTy::Array(ety, n));
            let esz = mod_st.wl.tys.size_of(prog, ety);
            let eal = mod_st.wl.tys.align_of(prog, ety);
            let stride = mono_align_up(esz, eal);
            let dst = ctx.dst_or_alloc(mod_st, prog, dst_opt, aty);
            if n > 0u64 && esz > 0u32 {
                let da = ctx.addr_of_val(dst);
                let sa = ctx.addr_of_val(mv);
                ctx.body.push_str("    for (u64 _ri = 0UL; _ri < ");
                mono_push_u64_dec(&mut ctx.body, n);
                ctx.body.push_str("UL; _ri++) { tl_memcpy(tl_ptr_add(");
                ctx.body.push_str(da.as_str());
                ctx.body.push_str(", _ri * ");
                mono_push_u32_dec(&mut ctx.body, stride);
                ctx.body.push_str("UL), ");
                ctx.body.push_str(sa.as_str());
                ctx.body.push_str(", ");
                mono_push_u32_dec(&mut ctx.body, esz);
                ctx.body.push_str("u); }\n");
            }
            dst
        }

        ExprKind::StructLit { path, fields, base } => {
            let mut enum_var_opt = try_match_expected_enum_ctor(mod_st, prog, fidx, path, expected_ty);
            if enum_var_opt.is_none() && path.segs.len() >= 2usize {
                enum_var_opt = mod_st.wl.resolve_enum_variant(
                    prog, fidx, path, ctx.self_ty, &ctx.ty_subst, &ctx.const_subst,
                );
            }
            if let Option::Some((ety, vidx)) = enum_var_opt {
                mod_st.wl.tys.ensure_layout(prog, ety);
                let dst = ctx.dst_or_alloc(mod_st, prog, dst_opt, ety);
                emit_zero_agg(ctx, mod_st, prog, dst);
                let discr = mod_st.wl.tys.layouts[ety as usize].variants[vidx].discr;
                let da = ctx.addr_of_val(dst);
                ctx.body.push_str("    tl_st_u32(");
                ctx.body.push_str(da.as_str());
                ctx.body.push_str(", ");
                mono_push_u64_dec(&mut ctx.body, discr);
                ctx.body.push_str("u);\n");
                for fi in 0usize..fields.len() {
                    if let FieldInitAst::Field { is_ghost, name, value, .. } = &fields[fi] {
                        if *is_ghost { continue; }
                        let fnm = mono_span_ident(src, *name);
                        let n_vf = mod_st.wl.tys.layouts[ety as usize].variants[vidx].fields.len();
                        for lfi in 0usize..n_vf {
                            if mod_st.wl.tys.layouts[ety as usize].variants[vidx].fields[lfi].name.as_str() == fnm.as_str() {
                                let foff = mod_st.wl.tys.layouts[ety as usize].variants[vidx].fields[lfi].offset;
                                let fty = mod_st.wl.tys.layouts[ety as usize].variants[vidx].fields[lfi].ty;
                                let fdst = project_val_field(ctx, mod_st, prog, dst, foff, fty);
                                let fv = match *value {
                                    Option::Some(veid) => lower_expr(ctx, mod_st, prog, veid, Option::Some(fty), Option::Some(fdst)),
                                    Option::None => match ctx.lookup_local(fnm.as_str()) {
                                        Option::Some(lv) => lv,
                                        Option::None => {
                                            mod_st.record_err("C back end: a field shorthand that does not name a local is not compiled");
                                            CVal::unit()
                                        }
                                    },
                                };
                                if fv.is_never { return CVal::never(); }
                                let cv = ctx.coerce_val(mod_st, prog, fv, fty, Option::Some(fdst));
                                ctx.emit_copy_val_to_dst(mod_st, prog, cv, fdst);
                                break;
                            }
                        }
                    }
                }
                return dst;
            }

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
                if mono_path_seg_str(src, path.segs[0usize].kind).as_str() == "Self" {
                    if let Option::Some(st) = ctx.self_ty {
                        sty = st;
                        resolved = true;
                    }
                }
            }
            if !resolved {
                if let Option::Some(rt) = mod_st.wl.resolve_type_prefix_of_path(
                    prog, fidx, path, path.segs.len(), ctx.self_ty, &ctx.ty_subst, &ctx.const_subst,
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
                                        prog, &mut mod_st.wl.tys, fidx, tids[0usize],
                                        ctx.self_ty, &ctx.ty_subst, &ctx.const_subst,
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
                let mut pre_vals: Vec<(String, CVal)> = Vec::with_capacity(fields.len());
                let mut pre_tys: Vec<(String, u32)> = Vec::with_capacity(fields.len());
                for fi in 0usize..fields.len() {
                    if let FieldInitAst::Field { is_ghost, name, value, .. } = &fields[fi] {
                        if *is_ghost { continue; }
                        let fnm = mono_span_ident(src, *name);
                        let fv = match *value {
                            Option::Some(veid) => lower_expr(ctx, mod_st, prog, veid, Option::None, Option::None),
                            Option::None => match ctx.lookup_local(fnm.as_str()) {
                                Option::Some(lv) => lv,
                                Option::None => {
                                    mod_st.record_err("C back end: a field shorthand that does not name a local is not compiled");
                                    CVal::unit()
                                }
                            },
                        };
                        if fv.is_never { return CVal::never(); }
                        let mut fv = fv;
                        let mut later_writes = false;
                        for fj in (fi + 1usize)..fields.len() {
                            if let FieldInitAst::Field { value: Option::Some(later), .. } = &fields[fj] {
                                if c_may_write(arena, *later) { later_writes = true; }
                            }
                        }
                        if (base.is_some() || later_writes) && c_ty_kind(prog, &mut mod_st.wl.tys, fv.ty) != CK_ZST {
                            let tmp = ctx.alloc_ty_val(mod_st, prog, fv.ty);
                            ctx.emit_copy_val_to_dst(mod_st, prog, fv, tmp);
                            fv = tmp;
                        }
                        pre_tys.push((fnm.clone(), fv.ty));
                        pre_vals.push((fnm, fv));
                    }
                }
                sty = mod_st.wl.infer_struct_lit_ty(prog, sty, &pre_tys);
                mod_st.wl.tys.ensure_layout(prog, sty);
                let dst = ctx.dst_or_alloc(mod_st, prog, dst_opt, sty);
                if let Option::Some(base_eid) = *base {
                    let bv = lower_expr(ctx, mod_st, prog, base_eid, Option::Some(sty), Option::Some(dst));
                    if bv.is_never { return CVal::never(); }
                    ctx.emit_copy_val_to_dst(mod_st, prog, bv, dst);
                } else {
                    emit_zero_agg(ctx, mod_st, prog, dst);
                }
                let n_f = mod_st.wl.tys.layouts[sty as usize].fields.len();
                for pi in 0usize..pre_vals.len() {
                    let fnm = pre_vals[pi].0.as_str();
                    let fv = pre_vals[pi].1;
                    for lfi in 0usize..n_f {
                        if mod_st.wl.tys.layouts[sty as usize].fields[lfi].name.as_str() == fnm {
                            let foff = mod_st.wl.tys.layouts[sty as usize].fields[lfi].offset;
                            let fty = mod_st.wl.tys.layouts[sty as usize].fields[lfi].ty;
                            let fdst = project_val_field(ctx, mod_st, prog, dst, foff, fty);
                            let cv = ctx.coerce_val(mod_st, prog, fv, fty, Option::Some(fdst));
                            ctx.emit_copy_val_to_dst(mod_st, prog, cv, fdst);
                            break;
                        }
                    }
                }
                return dst;
            }
            mod_st.wl.tys.ensure_layout(prog, sty);
            let dst = ctx.dst_or_alloc(mod_st, prog, dst_opt, sty);
            if base.is_none() {
                emit_zero_agg(ctx, mod_st, prog, dst);
            }
            let n_f = mod_st.wl.tys.layouts[sty as usize].fields.len();
            // The explicit fields are evaluated before `..base`, so with a base their values are
            // held aside until it has been copied.
            let mut held: Vec<(usize, CVal)> = Vec::new();
            for fi in 0usize..fields.len() {
                if let FieldInitAst::Field { is_ghost, name, value, .. } = &fields[fi] {
                    if *is_ghost { continue; }
                    let fnm = mono_span_ident(src, *name);
                    for lfi in 0usize..n_f {
                        if mod_st.wl.tys.layouts[sty as usize].fields[lfi].name.as_str() == fnm.as_str() {
                            let foff = mod_st.wl.tys.layouts[sty as usize].fields[lfi].offset;
                            let fty = mod_st.wl.tys.layouts[sty as usize].fields[lfi].ty;
                            let hold = base.is_some() && c_ty_kind(prog, &mut mod_st.wl.tys, fty) != CK_ZST;
                            let fdst = if hold {
                                ctx.alloc_ty_val(mod_st, prog, fty)
                            } else {
                                project_val_field(ctx, mod_st, prog, dst, foff, fty)
                            };
                            let fv = match *value {
                                Option::Some(veid) => lower_expr(ctx, mod_st, prog, veid, Option::Some(fty), Option::Some(fdst)),
                                Option::None => match ctx.lookup_local(fnm.as_str()) {
                                    Option::Some(lv) => lv,
                                    Option::None => {
                                        mod_st.record_err("C back end: a field shorthand that does not name a local is not compiled");
                                        CVal::unit()
                                    }
                                },
                            };
                            if fv.is_never { return CVal::never(); }
                            let cv = ctx.coerce_val(mod_st, prog, fv, fty, Option::Some(fdst));
                            ctx.emit_copy_val_to_dst(mod_st, prog, cv, fdst);
                            if hold { held.push((lfi, fdst)); }
                            break;
                        }
                    }
                }
            }
            if let Option::Some(base_eid) = *base {
                let bv = lower_expr(ctx, mod_st, prog, base_eid, Option::Some(sty), Option::Some(dst));
                if bv.is_never { return CVal::never(); }
                ctx.emit_copy_val_to_dst(mod_st, prog, bv, dst);
                for hi in 0usize..held.len() {
                    let (lfi, v) = held[hi];
                    let foff = mod_st.wl.tys.layouts[sty as usize].fields[lfi].offset;
                    let fty = mod_st.wl.tys.layouts[sty as usize].fields[lfi].ty;
                    let fdst = project_val_field(ctx, mod_st, prog, dst, foff, fty);
                    ctx.emit_copy_val_to_dst(mod_st, prog, v, fdst);
                }
            }
            dst
        }

        ExprKind::Field { base, member, .. } => {
            let bv = lower_expr(ctx, mod_st, prog, *base, Option::None, Option::None);
            if bv.is_never { return CVal::never(); }
            let fnm = mono_span_ident(src, *member);
            let Option::Some((foff, fty, derefs)) = mod_st.wl.resolve_field_access(prog, bv.ty, fnm.as_str()) else {
                let mut msg = String::from_str("c_lower: unknown field .");
                msg.push_str(fnm.as_str());
                msg.push_str(" on ");
                msg.push_str(mod_st.wl.tys.type_key(bv.ty).as_str());
                msg.push_str(" in ");
                msg.push_str(prog.file_mod_path(fidx));
                ctx.set_err(msg.as_str());
                return CVal::unit();
            };
            let derefed = adapt_method_receiver(ctx, mod_st, prog, bv, derefs, 0u8);
            project_val_field(ctx, mod_st, prog, derefed, foff, fty)
        }

        ExprKind::TupleIndex { base, index, .. } => {
            let bv = lower_expr(ctx, mod_st, prog, *base, Option::None, Option::None);
            if bv.is_never { return CVal::never(); }
            let mut idx_s = String::new();
            mono_push_u32_dec(&mut idx_s, *index);
            let Option::Some((foff, fty, derefs)) = mod_st.wl.resolve_field_access(prog, bv.ty, idx_s.as_str()) else {
                ctx.set_err("c_lower: unknown tuple index");
                return CVal::unit();
            };
            let derefed = adapt_method_receiver(ctx, mod_st, prog, bv, derefs, 0u8);
            project_val_field(ctx, mod_st, prog, derefed, foff, fty)
        }

        ExprKind::Call { callee, args } => {
            lower_call_expr(ctx, mod_st, prog, *callee, args, expected_ty, dst_opt)
        }

        ExprKind::MethodCall { receiver, method, turbofish, args, .. } => {
            lower_method_call_expr(ctx, mod_st, prog, *receiver, *method, turbofish, args, expected_ty, dst_opt)
        }

        ExprKind::Index { base, index } => {
            // Fast path: compile-time constant index into a `const` scalar array
            if let Option::Some(c_idx) = c_eval_exact(prog, fidx, *index, ctx.self_ty, &ctx.const_subst) {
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
                                                        if let Option::Some(val) = c_eval_exact(prog, *cf, elems[c_idx as usize], Option::None, &empty_c) {
                                                            let dst = ctx.dst_or_alloc(mod_st, prog, dst_opt, et);
                                                            let ce_s = c_scalar_const_expr(&mod_st.wl.tys, et, val);
                                                            ctx.emit_store_scalar(mod_st, dst, ce_s.as_str());
                                                            return dst;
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
            if bv.is_never { return CVal::never(); }
            let mut cur = bv;
            if let Option::Some(inner) = mod_st.wl.tys.deref_inner(cur.ty) {
                cur = deref_val_once(ctx, mod_st, prog, cur, inner);
            }
            let mut elem_ty: u32 = TY_U8;
            let mut arr_len: u64 = 0u64;
            let mut base_kind: u8 = 255u8; // 0 = slice, 1 = array, 2 = Vec, 255 = Index trait
            match mod_st.wl.tys.get(cur.ty) {
                MonoTy::Slice(e) | MonoTy::MutSlice(e) => { elem_ty = *e; base_kind = 0u8; }
                MonoTy::Str => { elem_ty = TY_U8; base_kind = 0u8; }
                MonoTy::Array(e, n) => { elem_ty = *e; arr_len = *n; base_kind = 1u8; }
                MonoTy::Struct { mod_path, name, targs } => {
                    if name.as_str() == "Vec" && targs.len() > 0usize && mod_path.as_str().starts_with("std::") {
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
                    let start_vid = ctx.alloc_scalar_var(TY_USIZE);
                    if let Option::Some(le) = rlo {
                        let lv = lower_expr(ctx, mod_st, prog, le, Option::Some(TY_USIZE), Option::None);
                        if lv.is_never { return CVal::never(); }
                        let lse = ctx.load_scalar_expr(mod_st, prog, lv);
                        ctx.body.push_str("    ");
                        c_push_var(&mut ctx.body, start_vid);
                        ctx.body.push_str(" = (u64)(");
                        ctx.body.push_str(lse.as_str());
                        ctx.body.push_str(");\n");
                    } else {
                        ctx.body.push_str("    ");
                        c_push_var(&mut ctx.body, start_vid);
                        ctx.body.push_str(" = 0UL;\n");
                    }
                    let end_vid = ctx.alloc_scalar_var(TY_USIZE);
                    let has_hi = rhi.is_some();
                    if let Option::Some(he) = rhi {
                        let hv = lower_expr(ctx, mod_st, prog, he, Option::Some(TY_USIZE), Option::None);
                        if hv.is_never { return CVal::never(); }
                        let hse = ctx.load_scalar_expr(mod_st, prog, hv);
                        if rinc {
                            // `..=usize::MAX` has no end; stop before the `+ 1` wraps.
                            ctx.body.push_str("    tl_bounds((u64)(");
                            ctx.body.push_str(hse.as_str());
                            ctx.body.push_str("), 18446744073709551615UL);\n");
                        }
                        ctx.body.push_str("    ");
                        c_push_var(&mut ctx.body, end_vid);
                        ctx.body.push_str(" = (u64)(");
                        ctx.body.push_str(hse.as_str());
                        ctx.body.push_str(if rinc { ") + 1UL;\n" } else { ");\n" });
                    }
                    let bp_vid = ctx.alloc_ptr_var();
                    let ca = ctx.addr_of_val(cur);
                    if base_kind == 0u8 {
                        ctx.body.push_str("    ");
                        c_push_var(&mut ctx.body, bp_vid);
                        ctx.body.push_str(" = tl_ld_ptr(");
                        ctx.body.push_str(ca.as_str());
                        ctx.body.push_str(");\n");
                        if !has_hi {
                            ctx.body.push_str("    ");
                            c_push_var(&mut ctx.body, end_vid);
                            ctx.body.push_str(" = tl_ld_u64(");
                            ctx.body.push_str(ca.as_str());
                            ctx.body.push_str(" + 8);\n");
                        }
                    } else if base_kind == 1u8 {
                        ctx.body.push_str("    ");
                        c_push_var(&mut ctx.body, bp_vid);
                        ctx.body.push_str(" = ");
                        ctx.body.push_str(ca.as_str());
                        ctx.body.push_str(";\n");
                        if !has_hi {
                            ctx.body.push_str("    ");
                            c_push_var(&mut ctx.body, end_vid);
                            ctx.body.push_str(" = ");
                            mono_push_u64_dec(&mut ctx.body, arr_len);
                            ctx.body.push_str("UL;\n");
                        }
                    } else {
                        mod_st.wl.tys.ensure_layout(prog, cur.ty);
                        let mut ptr_off: u32 = 0u32;
                        let mut len_off: u32 = 16u32;
                        for fi in 0usize..mod_st.wl.tys.layouts[cur.ty as usize].fields.len() {
                            let fnm = mod_st.wl.tys.layouts[cur.ty as usize].fields[fi].name.as_str();
                            if fnm == "ptr" { ptr_off = mod_st.wl.tys.layouts[cur.ty as usize].fields[fi].offset; }
                            else if fnm == "len" { len_off = mod_st.wl.tys.layouts[cur.ty as usize].fields[fi].offset; }
                        }
                        ctx.body.push_str("    ");
                        c_push_var(&mut ctx.body, bp_vid);
                        ctx.body.push_str(" = tl_ld_ptr(tl_ptr_add(");
                        ctx.body.push_str(ca.as_str());
                        ctx.body.push_str(", ");
                        mono_push_u32_dec(&mut ctx.body, ptr_off);
                        ctx.body.push_str("UL));\n");
                        if !has_hi {
                            ctx.body.push_str("    ");
                            c_push_var(&mut ctx.body, end_vid);
                            ctx.body.push_str(" = tl_ld_u64(tl_ptr_add(");
                            ctx.body.push_str(ca.as_str());
                            ctx.body.push_str(", ");
                            mono_push_u32_dec(&mut ctx.body, len_off);
                            ctx.body.push_str("UL));\n");
                        }
                    }
                    let esz = mod_st.wl.tys.size_of(prog, elem_ty);
                    let len_e = c_len_expr(ctx, mod_st, prog, cur, base_kind, arr_len);
                    ctx.body.push_str("    tl_bounds_range(");
                    c_push_var(&mut ctx.body, start_vid);
                    ctx.body.push_str(", ");
                    c_push_var(&mut ctx.body, end_vid);
                    ctx.body.push_str(", ");
                    ctx.body.push_str(len_e.as_str());
                    ctx.body.push_str(");\n");
                    let sl_ty = if cur.ty == TY_STR { TY_STR } else { mod_st.wl.tys.intern(MonoTy::Slice(elem_ty)) };
                    let dst = ctx.dst_or_alloc(mod_st, prog, dst_opt, sl_ty);
                    let da = ctx.addr_of_val(dst);
                    ctx.body.push_str("    tl_st_ptr(");
                    ctx.body.push_str(da.as_str());
                    ctx.body.push_str(", tl_ptr_add(");
                    c_push_var(&mut ctx.body, bp_vid);
                    ctx.body.push_str(", ");
                    c_push_var(&mut ctx.body, start_vid);
                    ctx.body.push_str(" * ");
                    mono_push_u32_dec(&mut ctx.body, esz);
                    ctx.body.push_str("UL));\n    tl_st_u64(");
                    ctx.body.push_str(da.as_str());
                    ctx.body.push_str(" + 8, ");
                    c_push_var(&mut ctx.body, end_vid);
                    ctx.body.push_str(" - ");
                    c_push_var(&mut ctx.body, start_vid);
                    ctx.body.push_str(");\n");
                    return dst;
                }
            }

            let iv = lower_expr(ctx, mod_st, prog, *index, Option::Some(TY_USIZE), Option::None);
            if iv.is_never { return CVal::never(); }
            let mut is_range_idx = false;
            if let MonoTy::Struct { name, .. } = mod_st.wl.tys.get(iv.ty) {
                if name.as_str() == "Range" { is_range_idx = true; }
            }

            if base_kind == 255u8 {
                let mut idx_args: Vec<u32> = Vec::with_capacity(1usize);
                idx_args.push(iv.ty);
                c_refuse_shadowed(mod_st, prog, cur.ty, "index");
                // `[]` writes go through `index` here, which would skip an `IndexMut::update` of the type's own.
                let key = mod_st.wl.tys.type_key(c_peel_refs(mod_st, cur.ty));
                if !key.starts_with("std::") && prog.has_trait_method("IndexMut", key.as_str(), "update") {
                    ctx.set_err("C back end: indexing a type with its own `IndexMut` is not supported");
                }
                if let Option::Some(rm) = mod_st.wl.resolve_method_call(
                    prog, fidx, cur.ty, "index", &Option::None,
                    ctx.self_ty, &ctx.ty_subst, &ctx.const_subst, &idx_args,
                ) {
                    let adapted_recv = adapt_method_receiver(ctx, mod_st, prog, cur, rm.deref_steps, rm.auto_ref);
                    let call_args: [CVal; 2] = [adapted_recv, iv];
                    let ref_res = emit_inst_call(ctx, mod_st, prog, rm.inst_idx, call_args.as_slice(), Option::None);
                    if let Option::Some(out_ty) = mod_st.wl.tys.deref_inner(ref_res.ty) {
                        return deref_val_once(ctx, mod_st, prog, ref_res, out_ty);
                    }
                    return ref_res;
                }
                let mut msg = String::from_str("c_lower: unsupported index on ");
                msg.push_str(mod_st.wl.tys.type_key(cur.ty).as_str());
                ctx.set_err(msg.as_str());
                return CVal::unit();
            }

            let esz = mod_st.wl.tys.size_of(prog, elem_ty);
            let len_e = c_len_expr(ctx, mod_st, prog, cur, base_kind, arr_len);
            let bp_vid = ctx.alloc_ptr_var();
            let ca = ctx.addr_of_val(cur);
            if base_kind == 0u8 {
                ctx.body.push_str("    ");
                c_push_var(&mut ctx.body, bp_vid);
                ctx.body.push_str(" = tl_ld_ptr(");
                ctx.body.push_str(ca.as_str());
                ctx.body.push_str(");\n");
            } else if base_kind == 1u8 {
                ctx.body.push_str("    ");
                c_push_var(&mut ctx.body, bp_vid);
                ctx.body.push_str(" = ");
                ctx.body.push_str(ca.as_str());
                ctx.body.push_str(";\n");
            } else {
                mod_st.wl.tys.ensure_layout(prog, cur.ty);
                let mut ptr_off: u32 = 0u32;
                for fi in 0usize..mod_st.wl.tys.layouts[cur.ty as usize].fields.len() {
                    if mod_st.wl.tys.layouts[cur.ty as usize].fields[fi].name.as_str() == "ptr" {
                        ptr_off = mod_st.wl.tys.layouts[cur.ty as usize].fields[fi].offset;
                    }
                }
                ctx.body.push_str("    ");
                c_push_var(&mut ctx.body, bp_vid);
                ctx.body.push_str(" = tl_ld_ptr(tl_ptr_add(");
                ctx.body.push_str(ca.as_str());
                ctx.body.push_str(", ");
                mono_push_u32_dec(&mut ctx.body, ptr_off);
                ctx.body.push_str("UL));\n");
            }

            if is_range_idx {
                let sl_ty = if cur.ty == TY_STR { TY_STR } else { mod_st.wl.tys.intern(MonoTy::Slice(elem_ty)) };
                let dst = ctx.dst_or_alloc(mod_st, prog, dst_opt, sl_ty);
                let ia = ctx.addr_of_val(iv);
                let da = ctx.addr_of_val(dst);
                ctx.body.push_str("    { u64 _rs = tl_ld_u64(");
                ctx.body.push_str(ia.as_str());
                ctx.body.push_str("), _re = tl_ld_u64(");
                ctx.body.push_str(ia.as_str());
                ctx.body.push_str(" + 8); tl_bounds_range(_rs, _re, ");
                ctx.body.push_str(len_e.as_str());
                ctx.body.push_str("); tl_st_ptr(");
                ctx.body.push_str(da.as_str());
                ctx.body.push_str(", tl_ptr_add(");
                c_push_var(&mut ctx.body, bp_vid);
                ctx.body.push_str(", _rs * ");
                mono_push_u32_dec(&mut ctx.body, esz);
                ctx.body.push_str("UL)); tl_st_u64(");
                ctx.body.push_str(da.as_str());
                ctx.body.push_str(" + 8, _re - _rs); }\n");
                return dst;
            }

            let ise = ctx.load_scalar_expr(mod_st, prog, iv);
            ctx.body.push_str("    tl_bounds((u64)(");
            ctx.body.push_str(ise.as_str());
            ctx.body.push_str("), ");
            ctx.body.push_str(len_e.as_str());
            ctx.body.push_str(");\n");
            let pid = ctx.alloc_ptr_var();
            ctx.body.push_str("    ");
            c_push_var(&mut ctx.body, pid);
            ctx.body.push_str(" = tl_ptr_add(");
            c_push_var(&mut ctx.body, bp_vid);
            ctx.body.push_str(", (u64)(");
            ctx.body.push_str(ise.as_str());
            ctx.body.push_str(") * ");
            mono_push_u32_dec(&mut ctx.body, esz);
            ctx.body.push_str("UL);\n");
            CVal { ty: elem_ty, rep: VAL_PTR, var_id: pid, is_lval: true, is_never: false }
        }

        ExprKind::Try(inner) => {
            let sv = lower_expr(ctx, mod_st, prog, *inner, Option::None, Option::None);
            if sv.is_never { return CVal::never(); }
            mod_st.wl.tys.ensure_layout(prog, sv.ty);
            let mut ok_idx: Option<usize> = Option::None;
            let mut err_idx: Option<usize> = Option::None;
            let n_vars = mod_st.wl.tys.layouts[sv.ty as usize].variants.len();
            for vi in 0usize..n_vars {
                let vn = mod_st.wl.tys.layouts[sv.ty as usize].variants[vi].name.as_str();
                if vn == "Ok" || vn == "Some" { ok_idx = Option::Some(vi); }
                else if vn == "Err" || vn == "None" { err_idx = Option::Some(vi); }
            }
            let (Option::Some(oi), Option::Some(ei)) = (ok_idx, err_idx) else {
                return sv;
            };
            let ok_discr = mod_st.wl.tys.layouts[sv.ty as usize].variants[oi].discr;
            let ok_ty = if mod_st.wl.tys.layouts[sv.ty as usize].variants[oi].fields.len() > 0usize {
                mod_st.wl.tys.layouts[sv.ty as usize].variants[oi].fields[0usize].ty
            } else { TY_UNIT };
            let ok_off = if mod_st.wl.tys.layouts[sv.ty as usize].variants[oi].fields.len() > 0usize {
                mod_st.wl.tys.layouts[sv.ty as usize].variants[oi].fields[0usize].offset
            } else { 0u32 };

            let ok_lbl = ctx.alloc_lbl();
            let sa = ctx.addr_of_val(sv);
            ctx.body.push_str("    if (tl_ld_u32(");
            ctx.body.push_str(sa.as_str());
            ctx.body.push_str(") == ");
            mono_push_u64_dec(&mut ctx.body, ok_discr);
            ctx.body.push_str("u) goto ");
            c_push_lbl(&mut ctx.body, ok_lbl);
            ctx.body.push_str(";\n");

            // Err/None early return
            mod_st.wl.tys.ensure_layout(prog, ctx.ret_ty);
            let ret_v = ctx.alloc_ty_val(mod_st, prog, ctx.ret_ty);
            emit_zero_agg(ctx, mod_st, prog, ret_v);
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
            let ra = ctx.addr_of_val(ret_v);
            ctx.body.push_str("    tl_st_u32(");
            ctx.body.push_str(ra.as_str());
            ctx.body.push_str(", ");
            mono_push_u64_dec(&mut ctx.body, ret_err_discr);
            ctx.body.push_str("u);\n");
            if mod_st.wl.tys.layouts[sv.ty as usize].variants[ei].fields.len() > 0usize {
                let err_off = mod_st.wl.tys.layouts[sv.ty as usize].variants[ei].fields[0usize].offset;
                let err_ty = mod_st.wl.tys.layouts[sv.ty as usize].variants[ei].fields[0usize].ty;
                let ev = project_val_field(ctx, mod_st, prog, sv, err_off, err_ty);
                let edst = project_val_field(ctx, mod_st, prog, ret_v, ret_err_off, err_ty);
                ctx.emit_copy_val_to_dst(mod_st, prog, ev, edst);
            }
            ctx.emit_defers_down_to(mod_st, prog, 0usize);
            ctx.emit_pop_all_fail_frames();
            ctx.emit_return_val(mod_st, prog, ret_v);

            ctx.emit_lbl(ok_lbl);
            if ok_ty == TY_UNIT {
                CVal::unit()
            } else {
                let ov = project_val_field(ctx, mod_st, prog, sv, ok_off, ok_ty);
                ctx.materialize_val(mod_st, prog, ov, dst_opt)
            }
        }

        ExprKind::Unary { op, operand } => match op {
            UnOp::Neg => {
                // A negated literal is one constant (`-128i8`), not a negation that could stop.
                if let Option::Some(oe) = arena.exprs.get(*operand) {
                    if let ExprKind::Lit(LitAst::Int { data, .. }) = &oe.kind {
                        let ity = int_suffix_to_ty(data.suffix, expected_ty);
                        if let Option::Some(raw) = data.value_u64 {
                            let neg = 0u64.wrapping_sub(raw);
                            if mod_st.wl.tys.is_signed(ity) && c_int_fits(ity, neg) {
                                let dst = ctx.dst_or_alloc(mod_st, prog, dst_opt, ity);
                                let ce = c_scalar_const_expr(&mod_st.wl.tys, ity, neg);
                                ctx.emit_store_scalar(mod_st, dst, ce.as_str());
                                return dst;
                            }
                        }
                    }
                }
                let v = lower_expr(ctx, mod_st, prog, *operand, expected_ty, Option::None);
                if v.is_never { return CVal::never(); }
                if !mod_st.wl.tys.is_int(v.ty) { ctx.set_err("C back end: operators on user types are not supported; call the method"); }
                let dst = ctx.dst_or_alloc(mod_st, prog, dst_opt, v.ty);
                let se = ctx.load_scalar_expr(mod_st, prog, v);
                let suf = c_scalar_helper_suf(&mod_st.wl.tys, v.ty);
                let mut e = String::from_str("tl_neg_");
                e.push_str(suf);
                e.push('(');
                e.push_str(se.as_str());
                e.push(')');
                ctx.emit_store_scalar(mod_st, dst, e.as_str());
                dst
            }
            UnOp::Not => {
                let v = lower_expr(ctx, mod_st, prog, *operand, expected_ty, Option::None);
                if v.is_never { return CVal::never(); }
                if v.ty != TY_BOOL && !mod_st.wl.tys.is_int(v.ty) { ctx.set_err("C back end: operators on user types are not supported; call the method"); }
                let dst = ctx.dst_or_alloc(mod_st, prog, dst_opt, v.ty);
                let se = ctx.load_scalar_expr(mod_st, prog, v);
                let mut e = String::with_capacity(se.len() + 32usize);
                if v.ty == TY_BOOL {
                    e.push_str("(u8)((");
                    e.push_str(se.as_str());
                    e.push_str(") == 0u ? 1u : 0u)");
                } else {
                    let suf = c_scalar_helper_suf(&mod_st.wl.tys, v.ty);
                    e.push_str("tl_bnot_");
                    e.push_str(suf);
                    e.push('(');
                    e.push_str(se.as_str());
                    e.push(')');
                }
                ctx.emit_store_scalar(mod_st, dst, e.as_str());
                dst
            }
            UnOp::Deref => {
                let v = lower_expr(ctx, mod_st, prog, *operand, Option::None, Option::None);
                if v.is_never { return CVal::never(); }
                match mod_st.wl.tys.deref_inner(v.ty) {
                    Option::Some(inner) => deref_val_once(ctx, mod_st, prog, v, inner),
                    Option::None => {
                        if let MonoTy::Struct { name, targs, .. } = mod_st.wl.tys.get(v.ty) {
                            if name.as_str() == "Box" && targs.len() > 0usize {
                                return adapt_method_receiver(ctx, mod_st, prog, v, 1u32, 0u8);
                            }
                        }
                        if prog.has_trait_method("Deref", mod_st.wl.tys.type_key(v.ty).as_str(), "deref") { ctx.set_err("C back end: `*` on a type with a `Deref` impl is not supported"); }
                        v
                    }
                }
            }
            UnOp::Ref | UnOp::RefMut => {
                let is_mut = match op { UnOp::RefMut => true, _ => false };
                let literal = match arena.exprs.get(*operand) {
                    Option::Some(x) => match &x.kind { ExprKind::Array(_) | ExprKind::Repeat { .. } => true, _ => false },
                    Option::None => false,
                };
                // `&[x, y]` where a `&[T]` is expected: its elements are `T`s.
                let inner_exp: Option<u32> = match expected_ty {
                    Option::Some(et) => match mod_st.wl.tys.get(et) {
                        MonoTy::Slice(_) | MonoTy::MutSlice(_) if literal => Option::Some(et),
                        _ => mod_st.wl.tys.deref_inner(et),
                    },
                    Option::None => Option::None,
                };
                let v = lower_expr(ctx, mod_st, prog, *operand, inner_exp, Option::None);
                if v.is_never { return CVal::never(); }
                if mod_st.wl.tys.is_fat_slice(v.ty) {
                    if let Option::Some(et) = expected_ty {
                        if mod_st.wl.tys.is_fat_slice(et) {
                            return ctx.coerce_val(mod_st, prog, v, et, dst_opt);
                        }
                    }
                    if expected_ty.is_none() {
                        return v;
                    }
                }
                if let MonoTy::Array(_, count) = mod_st.wl.tys.get(v.ty) {
                    let n = *count;
                    if let Option::Some(et) = expected_ty {
                        if mod_st.wl.tys.is_fat_slice(et) {
                            let dst = ctx.dst_or_alloc(mod_st, prog, dst_opt, et);
                            let da = ctx.addr_of_val(dst);
                            if n == 0u64 {
                                ctx.body.push_str("    tl_st_ptr(");
                                ctx.body.push_str(da.as_str());
                                ctx.body.push_str(", (u8 *)(tl_usize)16UL);\n");
                            } else {
                                let va = ctx.addr_of_val(v);
                                ctx.body.push_str("    tl_st_ptr(");
                                ctx.body.push_str(da.as_str());
                                ctx.body.push_str(", ");
                                ctx.body.push_str(va.as_str());
                                ctx.body.push_str(");\n");
                            }
                            ctx.body.push_str("    tl_st_u64(");
                            ctx.body.push_str(da.as_str());
                            ctx.body.push_str(" + 8, ");
                            mono_push_u64_dec(&mut ctx.body, n);
                            ctx.body.push_str("UL);\n");
                            return dst;
                        }
                    }
                }
                let ref_ty = if is_mut {
                    mod_st.wl.tys.intern(MonoTy::MutRef(v.ty))
                } else {
                    mod_st.wl.tys.intern(MonoTy::Ref(v.ty))
                };
                let dst = ctx.dst_or_alloc(mod_st, prog, dst_opt, ref_ty);
                let va = ctx.addr_of_val(v);
                ctx.emit_store_scalar(mod_st, dst, va.as_str());
                dst
            }
        },

        ExprKind::Binary { op, lhs, rhs } => {
            if *op == BinOp::And || *op == BinOp::Or {
                // Short circuit: `&&` skips `rhs` on false, `||` on true, with that value.
                let and = *op == BinOp::And;
                let dst = ctx.dst_or_alloc(mod_st, prog, dst_opt, TY_BOOL);
                let lv = lower_expr(ctx, mod_st, prog, *lhs, Option::Some(TY_BOOL), Option::None);
                if lv.is_never { return CVal::never(); }
                let skip_lbl = ctx.alloc_lbl();
                let end_lbl = ctx.alloc_lbl();
                let le = ctx.load_scalar_expr(mod_st, prog, lv);
                ctx.body.push_str("    if ((");
                ctx.body.push_str(le.as_str());
                ctx.body.push_str(if and { ") == 0u) goto " } else { ") != 0u) goto " });
                c_push_lbl(&mut ctx.body, skip_lbl);
                ctx.body.push_str(";\n");
                let rv = lower_expr(ctx, mod_st, prog, *rhs, Option::Some(TY_BOOL), Option::None);
                if !rv.is_never {
                    let re = ctx.load_scalar_expr(mod_st, prog, rv);
                    ctx.emit_store_scalar(mod_st, dst, re.as_str());
                }
                ctx.emit_goto(end_lbl);
                ctx.emit_lbl(skip_lbl);
                ctx.emit_store_scalar(mod_st, dst, if and { "(u8)0u" } else { "(u8)1u" });
                ctx.emit_lbl(end_lbl);
                return dst;
            }

            let is_cmp = match op {
                BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => true,
                _ => false,
            };
            let (lv, rv) = if is_cmp {
                c_lower_cmp_operands(ctx, mod_st, prog, *lhs, *rhs)
            } else {
                let mut lv = lower_expr(ctx, mod_st, prog, *lhs, expected_ty, Option::None);
                if lv.is_never { return CVal::never(); }
                if c_may_write(arena, *rhs) { lv = ctx.snapshot_val(mod_st, prog, lv); }
                let rhs_exp = match op {
                    BinOp::Shl | BinOp::Shr => Option::Some(TY_U32),
                    _ => Option::Some(lv.ty),
                };
                (lv, lower_expr(ctx, mod_st, prog, *rhs, rhs_exp, Option::None))
            };
            if lv.is_never || rv.is_never { return CVal::never(); }

            // Comparisons see through references, and aggregates compare structurally; only words,
            // raw pointers and fieldless enum tags compare as scalars.
            let mut sa = lv;
            let mut sb = rv;
            if is_cmp {
                let (x, y) = c_strip_ref_pair(ctx, mod_st, prog, lv, rv);
                sa = x;
                sb = y;
            }
            if *op == BinOp::Eq || *op == BinOp::Ne {
                if let Option::Some(res) = c_lower_eq(ctx, mod_st, prog, *op, sa, sb, *lhs, *rhs, dst_opt) {
                    return res;
                }
            } else if is_cmp {
                if let Option::Some(res) = c_lower_ord(ctx, mod_st, prog, *op, sa, sb, dst_opt) {
                    return res;
                }
            }

            if !is_cmp && sa.ty != TY_BOOL && !mod_st.wl.tys.is_int(sa.ty) {
                ctx.set_err("C back end: operators on user types are not supported; call the method");
            }
            if *op != BinOp::Shl && *op != BinOp::Shr && c_int_clash(&mod_st.wl.tys, sa.ty, sb.ty) {
                ctx.set_slot_err(mod_st, "C back end: operands of different integer types; suffix the literal", sb.ty, sa.ty);
            }
            let res_ty = if is_cmp { TY_BOOL } else { lv.ty };
            let dst = ctx.dst_or_alloc(mod_st, prog, dst_opt, res_ty);
            let le = ctx.load_scalar_expr(mod_st, prog, sa);
            let re = ctx.load_scalar_expr(mod_st, prog, sb);
            let cmp_ty = if is_fieldless_enum(mod_st, prog, sa.ty) { TY_U32 } else { sa.ty };
            let re_adj = if *op != BinOp::Shl && *op != BinOp::Shr
                && is_c_scalar_ty(&mod_st.wl.tys, sb.ty)
                && sb.ty != cmp_ty
            {
                c_scalar_cast_expr(&mod_st.wl.tys, sb.ty, cmp_ty, re.as_str())
            } else {
                re
            };
            let be = c_scalar_binop_expr(&mod_st.wl.tys, cmp_ty, *op, false, le.as_str(), re_adj.as_str());
            ctx.emit_store_scalar(mod_st, dst, be.as_str());
            dst
        }

        ExprKind::Cast { expr, target } => {
            let v = lower_expr(ctx, mod_st, prog, *expr, Option::None, Option::None);
            if v.is_never { return CVal::never(); }
            // Keeping the operand's type would skip the conversion an alias asks for.
            let to_ty = match c_cast_target(prog, ctx.file_idx, &target.segs) {
                Option::Some(pt) => pt,
                Option::None => { ctx.set_err("C back end: cast to a type alias is not supported; name the primitive type"); v.ty }
            };
            let dst = ctx.dst_or_alloc(mod_st, prog, dst_opt, to_ty);
            let from_ty = if is_fieldless_enum(mod_st, prog, v.ty) { TY_U32 } else { v.ty };
            let se = ctx.load_scalar_expr(mod_st, prog, v);
            let ce = c_scalar_cast_expr(&mod_st.wl.tys, from_ty, to_ty, se.as_str());
            ctx.emit_store_scalar(mod_st, dst, ce.as_str());
            dst
        }

        ExprKind::Range { lo, hi, inclusive } => {
            let mut elem_ty = TY_USIZE;
            let lo_v = match *lo {
                Option::Some(le) => {
                    let mut v = lower_expr(ctx, mod_st, prog, le, Option::Some(TY_USIZE), Option::None);
                    elem_ty = v.ty;
                    if let Option::Some(he) = *hi {
                        if c_may_write(arena, he) { v = ctx.snapshot_val(mod_st, prog, v); }
                    }
                    v
                }
                Option::None => CVal::unit(),
            };
            let hi_v = match *hi {
                Option::Some(he) => lower_expr(ctx, mod_st, prog, he, Option::Some(elem_ty), Option::None),
                Option::None => CVal::unit(),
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
            let dst = ctx.dst_or_alloc(mod_st, prog, dst_opt, rty);
            mod_st.wl.tys.ensure_layout(prog, rty);
            emit_zero_agg(ctx, mod_st, prog, dst);
            if mod_st.wl.tys.layouts[rty as usize].fields.len() >= 2usize {
                let off0 = mod_st.wl.tys.layouts[rty as usize].fields[0usize].offset;
                let off1 = mod_st.wl.tys.layouts[rty as usize].fields[1usize].offset;
                if lo.is_some() {
                    let f0 = project_val_field(ctx, mod_st, prog, dst, off0, elem_ty);
                    ctx.emit_copy_val_to_dst(mod_st, prog, lo_v, f0);
                }
                if hi.is_some() {
                    let f1 = project_val_field(ctx, mod_st, prog, dst, off1, elem_ty);
                    ctx.emit_copy_val_to_dst(mod_st, prog, hi_v, f1);
                }
            }
            dst
        }

        ExprKind::Return(opt) => {
            let exp_r = if ctx.allow_infer_ret { Option::None } else { Option::Some(ctx.ret_ty) };
            let rv = match *opt {
                Option::Some(reid) => lower_expr(ctx, mod_st, prog, reid, exp_r, Option::None),
                Option::None => CVal::unit(),
            };
            if !rv.is_never {
                let kept = ctx.detach_from_defers(mod_st, prog, rv, 0usize);
                ctx.emit_defers_down_to(mod_st, prog, 0usize);
                ctx.emit_pop_all_fail_frames();
                ctx.emit_return_val(mod_st, prog, kept);
            }
            CVal::never()
        }

        ExprKind::Resume(opt) => {
            if let Option::Some(reid) = *opt {
                let rv = lower_expr(ctx, mod_st, prog, reid, Option::Some(ctx.ret_ty), Option::None);
                if !rv.is_never && ctx.is_eff_handler {
                    let rty = ctx.ret_ty;
                    let cv = ctx.coerce_val(mod_st, prog, rv, rty, Option::None);
                    let rk = c_ty_kind(prog, &mut mod_st.wl.tys, rty);
                    if rk == CK_SCALAR {
                        let se = ctx.load_scalar_expr(mod_st, prog, cv);
                        let suf = c_scalar_helper_suf(&mod_st.wl.tys, rty);
                        ctx.body.push_str("    tl_st_");
                        ctx.body.push_str(suf);
                        ctx.body.push_str("((u8 *)_ret, ");
                        ctx.body.push_str(se.as_str());
                        ctx.body.push_str(");\n");
                    } else if rk == CK_AGG {
                        let sz = mod_st.wl.tys.size_of(prog, rty);
                        let sa = ctx.addr_of_val(cv);
                        ctx.body.push_str("    tl_memcpy(_ret, ");
                        ctx.body.push_str(sa.as_str());
                        ctx.body.push_str(", ");
                        mono_push_u32_dec(&mut ctx.body, sz);
                        ctx.body.push_str("u);\n");
                    }
                }
            }
            ctx.body.push_str("    return;\n");
            CVal::never()
        }

        ExprKind::Break { label, value } => {
            let target_lbl = match *label { Option::Some(sp) => mono_span_ident(src, sp), Option::None => String::new() };
            let mut lidx_opt: Option<usize> = Option::None;
            let mut i = ctx.loops.len();
            while i > 0usize
                decreases i
            {
                i -= 1usize;
                let named = ctx.loops[i].label.as_str() == target_lbl.as_str();
                if (target_lbl.is_empty() && !ctx.loops[i].is_block) || (!target_lbl.is_empty() && named) {
                    lidx_opt = Option::Some(i);
                    break;
                }
            }
            if let Option::Some(li) = lidx_opt {
                let l_res_val = ctx.loops[li].res_val;
                let l_res_ty = ctx.loops[li].res_ty;
                let l_scope = ctx.loops[li].scope_depth;
                let l_break = ctx.loops[li].break_lbl;
                if let Option::Some(veid) = *value {
                    let exp_o = if l_res_ty != TY_UNIT { Option::Some(l_res_ty) } else { Option::None };
                    let bv = lower_expr(ctx, mod_st, prog, veid, exp_o, l_res_val);
                    if !bv.is_never {
                        if let Option::Some(rs) = l_res_val {
                            let cv = if l_res_ty != TY_UNIT {
                                ctx.coerce_val(mod_st, prog, bv, l_res_ty, Option::Some(rs))
                            } else { bv };
                            ctx.emit_copy_val_to_dst(mod_st, prog, cv, rs);
                        } else if c_ty_kind(prog, &mut mod_st.wl.tys, bv.ty) != CK_ZST {
                            let rs = ctx.alloc_ty_val(mod_st, prog, bv.ty);
                            ctx.emit_copy_val_to_dst(mod_st, prog, bv, rs);
                            ctx.loops.update(li, |lp| {
                                lp.res_val = Option::Some(rs);
                                lp.res_ty = bv.ty;
                            });
                        }
                    }
                }
                ctx.loops.update(li, |lp| { lp.has_break = true; });
                ctx.emit_defers_down_to(mod_st, prog, l_scope);
                ctx.emit_goto(l_break);
            }
            CVal::never()
        }

        ExprKind::Continue { label } => {
            let target_lbl = match *label { Option::Some(sp) => mono_span_ident(src, sp), Option::None => String::new() };
            let mut lidx_opt: Option<usize> = Option::None;
            let mut i = ctx.loops.len();
            while i > 0usize
                decreases i
            {
                i -= 1usize;
                let named = ctx.loops[i].label.as_str() == target_lbl.as_str();
                if (target_lbl.is_empty() && !ctx.loops[i].is_block) || (!target_lbl.is_empty() && named) {
                    lidx_opt = Option::Some(i);
                    break;
                }
            }
            if let Option::Some(li) = lidx_opt {
                let l_scope = ctx.loops[li].scope_depth;
                let l_cont = ctx.loops[li].cont_lbl;
                ctx.emit_defers_down_to(mod_st, prog, l_scope);
                ctx.emit_goto(l_cont);
            }
            CVal::never()
        }

        ExprKind::Closure { .. } => {
            let empty_h: Vec<u32> = Vec::new();
            let (fv, _, _) = lower_closure_to_fat(ctx, mod_st, prog, expr_id, &empty_h, expected_ty);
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
                    ExprKind::Block(bid) => {
                        return lower_labeled_block(ctx, mod_st, prog, lbl_s, *bid, expected_ty, dst_opt);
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
                    if cv.is_never { return CVal::never(); }
                    let then_lbl = ctx.alloc_lbl();
                    let end_lbl = ctx.alloc_lbl();
                    let ce = ctx.load_scalar_expr(mod_st, prog, cv);
                    ctx.body.push_str("    if ((");
                    ctx.body.push_str(ce.as_str());
                    ctx.body.push_str(") != 0u) goto ");
                    c_push_lbl(&mut ctx.body, then_lbl);
                    ctx.body.push_str(";\n");

                    let ev = lower_expr(ctx, mod_st, prog, ee, Option::None, dst_opt);
                    let final_ty = if !ev.is_never { ev.ty } else { TY_UNIT };
                    let final_res = match dst_opt {
                        Option::Some(d) => d,
                        Option::None => if !ev.is_never { ctx.alloc_ty_val(mod_st, prog, final_ty) } else { CVal::unit() },
                    };
                    if !ev.is_never && final_res.rep != VAL_ZST {
                        ctx.emit_copy_val_to_dst(mod_st, prog, ev, final_res);
                    }
                    ctx.emit_goto(end_lbl);

                    ctx.emit_lbl(then_lbl);
                    let then_exp = if !ev.is_never { Option::Some(final_ty) } else { eff_expected };
                    let then_dst = if !ev.is_never && final_res.rep != VAL_ZST { Option::Some(final_res) } else { dst_opt };
                    let tv = ctx.lower_block(mod_st, prog, *then_block, then_exp, then_dst);
                    if !tv.is_never && final_res.rep != VAL_ZST {
                        let ctv = ctx.coerce_val(mod_st, prog, tv, final_ty, Option::Some(final_res));
                        ctx.emit_copy_val_to_dst(mod_st, prog, ctv, final_res);
                    }
                    ctx.emit_lbl(end_lbl);
                    if ev.is_never && tv.is_never { return CVal::never(); }
                    return final_res;
                }
            }

            // With no caller's slot and no complete type yet, the then-value waits for the else
            // value to type the slot.
            let join = dst_opt.is_none() && c_slot_ty_pending(prog, mod_st, eff_expected);
            let pre_res: Option<CVal> = match dst_opt {
                Option::Some(d) => Option::Some(d),
                Option::None => match eff_expected {
                    Option::Some(et) => {
                        if !join && c_ty_kind(prog, &mut mod_st.wl.tys, et) != CK_ZST {
                            Option::Some(ctx.alloc_ty_val(mod_st, prog, et))
                        } else { Option::None }
                    }
                    Option::None => Option::None,
                },
            };

            let else_lbl = ctx.alloc_lbl();
            let end_lbl = ctx.alloc_lbl();
            ctx.push_scope();
            emit_cond_false_jump(ctx, mod_st, prog, *cond, else_lbl);
            let then_v = ctx.lower_block(mod_st, prog, *then_block, eff_expected, pre_res);
            let res_ty_opt: Option<u32> = if !then_v.is_never {
                merge_inferred_tys(mod_st, prog, eff_expected, Option::Some(then_v.ty))
            } else { eff_expected };
            let mut pending: Vec<(usize, CVal)> = Vec::new();
            if join && !then_v.is_never && (*else_expr).is_some() && c_slot_ty_pending(prog, mod_st, res_ty_opt) {
                pending.push((ctx.body.len(), then_v));
            }
            let res_val_opt: Option<CVal> = match pre_res {
                Option::Some(d) => Option::Some(d),
                Option::None => match res_ty_opt {
                    Option::Some(rt) => {
                        let natural_else = join && then_v.is_never;
                        if pending.len() == 0usize && !natural_else && c_ty_kind(prog, &mut mod_st.wl.tys, rt) != CK_ZST {
                            Option::Some(ctx.alloc_ty_val(mod_st, prog, rt))
                        } else { Option::None }
                    }
                    Option::None => Option::None,
                },
            };
            if !then_v.is_never {
                if let Option::Some(rs) = res_val_opt {
                    let ctv = match res_ty_opt {
                        Option::Some(rt) => ctx.coerce_val(mod_st, prog, then_v, rt, Option::Some(rs)),
                        Option::None => then_v,
                    };
                    ctx.emit_copy_val_to_dst(mod_st, prog, ctv, rs);
                }
            }
            ctx.emit_defers_for_top(mod_st, prog);
            ctx.pop_scope();
            ctx.emit_goto(end_lbl);

            ctx.emit_lbl(else_lbl);
            let mut final_ty = match res_ty_opt { Option::Some(t) => t, Option::None => TY_UNIT };
            let mut final_res = match res_val_opt { Option::Some(s) => s, Option::None => CVal::zst(final_ty) };
            let mut both_never = then_v.is_never;
            match *else_expr {
                Option::Some(ee) => {
                    let ev = lower_expr(ctx, mod_st, prog, ee, res_ty_opt, res_val_opt);
                    if pending.len() > 0usize {
                        if !ev.is_never {
                            if let Option::Some(mt) = merge_inferred_tys(mod_st, prog, res_ty_opt, Option::Some(ev.ty)) {
                                final_ty = mt;
                            }
                            pending.push((ctx.body.len(), ev));
                        }
                        if c_ty_kind(prog, &mut mod_st.wl.tys, final_ty) != CK_ZST {
                            final_res = ctx.alloc_ty_val(mod_st, prog, final_ty);
                            c_join_into_slot(ctx, mod_st, prog, &pending, final_ty, final_res);
                        } else {
                            c_check_dropped(ctx, mod_st, prog, &pending);
                            final_res = CVal::zst(final_ty);
                        }
                    } else if !ev.is_never {
                        both_never = false;
                        if then_v.is_never {
                            final_ty = ev.ty;
                            if res_val_opt.is_none() {
                                final_res = ctx.alloc_ty_val(mod_st, prog, final_ty);
                            }
                        }
                        if final_res.rep != VAL_ZST {
                            let cv = ctx.coerce_val(mod_st, prog, ev, final_ty, Option::Some(final_res));
                            ctx.emit_copy_val_to_dst(mod_st, prog, cv, final_res);
                        }
                    }
                }
                Option::None => {
                    both_never = false;
                    final_ty = TY_UNIT;
                    final_res = CVal::unit();
                }
            }
            ctx.emit_lbl(end_lbl);
            if both_never { CVal::never() } else { final_res }
        }

        ExprKind::CondLet { pat, scrutinee } => {
            let dst = ctx.dst_or_alloc(mod_st, prog, dst_opt, TY_BOOL);
            let sv = lower_expr(ctx, mod_st, prog, *scrutinee, Option::None, Option::None);
            if sv.is_never { return CVal::never(); }
            let fail_lbl = ctx.alloc_lbl();
            let end_lbl = ctx.alloc_lbl();
            emit_pat_match(ctx, mod_st, prog, *pat, sv, 0u8, Option::Some(fail_lbl));
            ctx.emit_store_scalar(mod_st, dst, "(u8)1u");
            ctx.emit_goto(end_lbl);
            ctx.emit_lbl(fail_lbl);
            ctx.emit_store_scalar(mod_st, dst, "(u8)0u");
            ctx.emit_lbl(end_lbl);
            dst
        }

        ExprKind::Match { scrutinee, arms } => {
            let sv = lower_expr(ctx, mod_st, prog, *scrutinee, Option::None, Option::None);
            if sv.is_never { return CVal::never(); }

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
                        collect_pat_ty_hints(ctx, mod_st, prog, *pat, sv.ty, 0u8, &mut arm_extra);
                        let at = peek_expr_ty(ctx, mod_st, prog, *beid, &arm_extra, 0u32);
                        if let Option::Some(t) = at {
                            if ty_is_incomplete(prog, mod_st, t) { any_incomplete = true; }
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
            // With no caller's slot and no complete type yet, arm values wait until they type the slot.
            let join = dst_opt.is_none() && c_slot_ty_pending(prog, mod_st, res_ty_opt);
            let mut pending: Vec<(usize, CVal)> = Vec::new();
            let mut res_val_opt: Option<CVal> = match dst_opt {
                Option::Some(d) => Option::Some(d),
                Option::None => match res_ty_opt {
                    Option::Some(et) => {
                        if !join && c_ty_kind(prog, &mut mod_st.wl.tys, et) != CK_ZST {
                            Option::Some(ctx.alloc_ty_val(mod_st, prog, et))
                        } else { Option::None }
                    }
                    Option::None => Option::None,
                },
            };

            // Cache top-level enum discriminant in a local `u32` so clang -O2 builds an optimal switch/jump table
            let mut match_tag_var: Option<u32> = Option::None;
            if arms.len() >= 2u32 {
                let mut peeled_ty = sv.ty;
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
                if mod_st.wl.tys.layouts[peeled_ty as usize].tag_size == 4u32
                    && mod_st.wl.tys.layouts[peeled_ty as usize].variants.len() >= 2usize
                {
                    let (peeled_v, _) = peel_ref_for_pat(ctx, mod_st, prog, sv, 0u8);
                    let pa = ctx.addr_of_val(peeled_v);
                    let tv = ctx.alloc_scalar_var(TY_U32);
                    ctx.body.push_str("    ");
                    c_push_var(&mut ctx.body, tv);
                    ctx.body.push_str(" = tl_ld_u32(");
                    ctx.body.push_str(pa.as_str());
                    ctx.body.push_str(");\n");
                    match_tag_var = Option::Some(tv);
                }
            }

            let end_lbl = ctx.alloc_lbl();
            let mut all_never = true;
            for ai in 0u32..arms.len() {
                let Option::Some(MatchArm::Arm { pat, guard, body, .. }) = arena.arms.get(arms.at(ai)) else {
                    continue;
                };
                let next_arm_lbl = ctx.alloc_lbl();
                ctx.push_scope();
                ctx.match_cached_tag_var = match_tag_var;
                emit_pat_match(ctx, mod_st, prog, *pat, sv, 0u8, Option::Some(next_arm_lbl));
                ctx.match_cached_tag_var = Option::None;
                if let Option::Some(g_eid) = *guard {
                    emit_cond_false_jump(ctx, mod_st, prog, g_eid, next_arm_lbl);
                }

                let av = match body {
                    ArmBody::Expr(beid) => lower_expr(ctx, mod_st, prog, *beid, res_ty_opt, res_val_opt),
                    ArmBody::Assign { lhs, op, rhs } => {
                        lower_assign_stmt(ctx, mod_st, prog, *lhs, *op, *rhs);
                        CVal::unit()
                    }
                };
                if !av.is_never {
                    all_never = false;
                    if join && res_val_opt.is_none() {
                        res_ty_opt = merge_inferred_tys(mod_st, prog, res_ty_opt, Option::Some(av.ty));
                        pending.push((ctx.body.len(), av));
                        if let Option::Some(t) = res_ty_opt {
                            if !ty_is_incomplete(prog, mod_st, t) && c_ty_kind(prog, &mut mod_st.wl.tys, t) != CK_ZST {
                                let rs = ctx.alloc_ty_val(mod_st, prog, t);
                                c_join_into_slot(ctx, mod_st, prog, &pending, t, rs);
                                pending = Vec::new();
                                res_val_opt = Option::Some(rs);
                            }
                        }
                    } else {
                        if res_ty_opt.is_none() { res_ty_opt = Option::Some(av.ty); }
                        let rt = match res_ty_opt { Option::Some(t) => t, Option::None => TY_UNIT };
                        if res_val_opt.is_none() && c_ty_kind(prog, &mut mod_st.wl.tys, rt) != CK_ZST {
                            res_val_opt = Option::Some(ctx.alloc_ty_val(mod_st, prog, rt));
                        }
                        if let Option::Some(rs) = res_val_opt {
                            let cv = ctx.coerce_val(mod_st, prog, av, rt, Option::Some(rs));
                            ctx.emit_copy_val_to_dst(mod_st, prog, cv, rs);
                        } else if mod_st.wl.tys.size_of(prog, av.ty) > 0u32 {
                            ctx.set_err("C back end: a value would be dropped into a `()` slot; annotate the type");
                        }
                    }
                }
                ctx.emit_defers_for_top(mod_st, prog);
                ctx.pop_scope();
                ctx.emit_goto(end_lbl);
                ctx.emit_lbl(next_arm_lbl);
            }
            // Reached only when no arm matched. A match that owes a value must not go on with an
            // unset one (the front end checks exhaustiveness for enum scrutinees only).
            let owes_value = match res_ty_opt {
                Option::Some(t) => c_ty_kind(prog, &mut mod_st.wl.tys, t) != CK_ZST,
                Option::None => false,
            };
            if owes_value || all_never {
                ctx.body.push_str("    tl_a64_trap(0UL);\n");
            }
            if pending.len() > 0usize {
                let t = match res_ty_opt { Option::Some(x) => x, Option::None => TY_UNIT };
                if c_ty_kind(prog, &mut mod_st.wl.tys, t) != CK_ZST {
                    let rs = ctx.alloc_ty_val(mod_st, prog, t);
                    c_join_into_slot(ctx, mod_st, prog, &pending, t, rs);
                    res_val_opt = Option::Some(rs);
                } else {
                    c_check_dropped(ctx, mod_st, prog, &pending);
                }
            }
            ctx.emit_lbl(end_lbl);
            if all_never && arms.len() > 0u32 {
                CVal::never()
            } else {
                let final_ty = match res_ty_opt { Option::Some(t) => t, Option::None => TY_UNIT };
                match res_val_opt { Option::Some(s) => s, Option::None => CVal::zst(final_ty) }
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
    ctx: &mut CFnCtx,
    mod_st: &mut CModule,
    prog: &MonoProgram,
    label: String,
    body: BlockId,
    expected_ty: Option<u32>,
    dst_opt: Option<CVal>,
) -> CVal with Alloc + div {
    let res_ty = match expected_ty { Option::Some(t) => t, Option::None => TY_UNIT };
    let res_val: Option<CVal> = match dst_opt {
        Option::Some(d) => Option::Some(d),
        Option::None => {
            if expected_ty.is_some() && c_ty_kind(prog, &mut mod_st.wl.tys, res_ty) != CK_ZST {
                Option::Some(ctx.alloc_ty_val(mod_st, prog, res_ty))
            } else { Option::None }
        }
    };
    let head_lbl = ctx.alloc_lbl();
    let break_lbl = ctx.alloc_lbl();
    let scope_depth = ctx.defers.len();
    ctx.loops.push(CLoop {
        label,
        cont_lbl: head_lbl,
        break_lbl,
        has_break: false,
        res_val,
        res_ty,
        scope_depth,
        is_block: false,
    });
    ctx.emit_lbl(head_lbl);
    let _ = ctx.lower_block(mod_st, prog, body, Option::None, Option::None);
    ctx.emit_goto(head_lbl);
    ctx.emit_lbl(break_lbl);
    let Option::Some(entry) = ctx.loops.pop() else {
        return CVal::unit();
    };
    if !entry.has_break {
        CVal::never()
    } else {
        match entry.res_val { Option::Some(s) => s, Option::None => CVal::zst(entry.res_ty) }
    }
}

/// `'a: { .. }`: the value is the tail's, or the one a `break 'a` carries past the rest.
fn lower_labeled_block(
    ctx: &mut CFnCtx,
    mod_st: &mut CModule,
    prog: &MonoProgram,
    label: String,
    body: BlockId,
    expected_ty: Option<u32>,
    dst_opt: Option<CVal>,
) -> CVal with Alloc + div {
    let res_ty = match expected_ty { Option::Some(t) => t, Option::None => TY_UNIT };
    let res_val: Option<CVal> = match dst_opt {
        Option::Some(d) => Option::Some(d),
        Option::None => {
            if expected_ty.is_some() && c_ty_kind(prog, &mut mod_st.wl.tys, res_ty) != CK_ZST {
                Option::Some(ctx.alloc_ty_val(mod_st, prog, res_ty))
            } else { Option::None }
        }
    };
    let break_lbl = ctx.alloc_lbl();
    let scope_depth = ctx.defers.len();
    ctx.loops.push(CLoop {
        label,
        cont_lbl: break_lbl,
        break_lbl,
        has_break: false,
        res_val,
        res_ty,
        scope_depth,
        is_block: true,
    });
    let tail = ctx.lower_block(mod_st, prog, body, expected_ty, Option::None);
    let Option::Some(entry) = ctx.loops.pop() else {
        return tail;
    };
    if !entry.has_break {
        return tail;
    }
    if !tail.is_never {
        if let Option::Some(rs) = entry.res_val {
            let cv = if entry.res_ty != TY_UNIT {
                ctx.coerce_val(mod_st, prog, tail, entry.res_ty, Option::Some(rs))
            } else { tail };
            ctx.emit_copy_val_to_dst(mod_st, prog, cv, rs);
        }
    }
    ctx.emit_lbl(break_lbl);
    match entry.res_val { Option::Some(s) => s, Option::None => CVal::zst(entry.res_ty) }
}

fn lower_while_expr(
    ctx: &mut CFnCtx,
    mod_st: &mut CModule,
    prog: &MonoProgram,
    label: String,
    cond: ExprId,
    body: BlockId,
) -> CVal with Alloc + div {
    let head_lbl = ctx.alloc_lbl();
    let break_lbl = ctx.alloc_lbl();
    let scope_depth = ctx.defers.len();
    ctx.loops.push(CLoop {
        label,
        cont_lbl: head_lbl,
        break_lbl,
        has_break: false,
        res_val: Option::None,
        res_ty: TY_UNIT,
        scope_depth,
        is_block: false,
    });
    ctx.emit_lbl(head_lbl);
    ctx.push_scope();
    emit_cond_false_jump(ctx, mod_st, prog, cond, break_lbl);
    let _ = ctx.lower_block(mod_st, prog, body, Option::None, Option::None);
    ctx.emit_defers_for_top(mod_st, prog);
    ctx.pop_scope();
    ctx.emit_goto(head_lbl);
    ctx.emit_lbl(break_lbl);
    let _ = ctx.loops.pop();
    CVal::unit()
}

fn lower_for_expr(
    ctx: &mut CFnCtx,
    mod_st: &mut CModule,
    prog: &MonoProgram,
    label: String,
    pat: PatId,
    iter_expr: ExprId,
    body: BlockId,
) -> CVal with Alloc + div {
    let fidx = ctx.file_idx;
    let arena = prog.file_arena(fidx);

    // Case 1: Direct integer range `for i in lo..hi` or `for i in lo..=hi`
    if let Option::Some(iex) = arena.exprs.get(iter_expr) {
        if let ExprKind::Range { lo: Option::Some(lo_e), hi: Option::Some(hi_e), inclusive } = &iex.kind {
            let lo_v = lower_expr(ctx, mod_st, prog, *lo_e, Option::None, Option::None);
            if lo_v.is_never { return CVal::never(); }
            let ity = lo_v.ty;
            let idx_val = ctx.alloc_ty_val(mod_st, prog, ity);
            ctx.emit_copy_val_to_dst(mod_st, prog, lo_v, idx_val);
            let hi_v = lower_expr(ctx, mod_st, prog, *hi_e, Option::Some(ity), Option::None);
            if hi_v.is_never { return CVal::never(); }
            let hi_val = ctx.alloc_ty_val(mod_st, prog, ity);
            ctx.emit_copy_val_to_dst(mod_st, prog, hi_v, hi_val);

            let head_lbl = ctx.alloc_lbl();
            let cont_lbl = ctx.alloc_lbl();
            let break_lbl = ctx.alloc_lbl();
            let scope_depth = ctx.defers.len();
            ctx.loops.push(CLoop {
                label,
                cont_lbl,
                break_lbl,
                has_break: false,
                res_val: Option::None,
                res_ty: TY_UNIT,
                scope_depth,
                is_block: false,
            });

            ctx.emit_lbl(head_lbl);
            let ie = ctx.load_scalar_expr(mod_st, prog, idx_val);
            let he = ctx.load_scalar_expr(mod_st, prog, hi_val);
            ctx.body.push_str("    if ((");
            ctx.body.push_str(ie.as_str());
            ctx.body.push_str(if *inclusive { ") > (" } else { ") >= (" });
            ctx.body.push_str(he.as_str());
            ctx.body.push_str(")) goto ");
            c_push_lbl(&mut ctx.body, break_lbl);
            ctx.body.push_str(";\n");

            ctx.push_scope();
            emit_pat_match(ctx, mod_st, prog, pat, idx_val, 0u8, Option::None);
            let _ = ctx.lower_block(mod_st, prog, body, Option::None, Option::None);
            ctx.emit_defers_for_top(mod_st, prog);
            ctx.pop_scope();

            ctx.emit_lbl(cont_lbl);
            let ie2 = ctx.load_scalar_expr(mod_st, prog, idx_val);
            let he2 = ctx.load_scalar_expr(mod_st, prog, hi_val);
            if *inclusive {
                ctx.body.push_str("    if ((");
                ctx.body.push_str(ie2.as_str());
                ctx.body.push_str(") == (");
                ctx.body.push_str(he2.as_str());
                ctx.body.push_str(")) goto ");
                c_push_lbl(&mut ctx.body, break_lbl);
                ctx.body.push_str(";\n");
            }
            let one_e = c_scalar_const_expr(&mod_st.wl.tys, ity, 1u64);
            let inc_e = c_scalar_binop_expr(&mod_st.wl.tys, ity, BinOp::Add, true, ie2.as_str(), one_e.as_str());
            ctx.emit_store_scalar(mod_st, idx_val, inc_e.as_str());
            ctx.emit_goto(head_lbl);
            ctx.emit_lbl(break_lbl);
            let _ = ctx.loops.pop();
            return CVal::unit();
        }
    }

    // Case 2: Slice / Array / Vec iteration
    let iter_v = lower_expr(ctx, mod_st, prog, iter_expr, Option::None, Option::None);
    if iter_v.is_never { return CVal::never(); }
    let mut cur = iter_v;
    if let Option::Some(inner) = mod_st.wl.tys.deref_inner(cur.ty) {
        cur = deref_val_once(ctx, mod_st, prog, cur, inner);
    }
    let mut elem_ty_opt: Option<u32> = Option::None;
    let ptr_vid = ctx.alloc_ptr_var();
    let len_vid = ctx.alloc_scalar_var(TY_USIZE);
    match mod_st.wl.tys.get(cur.ty) {
        MonoTy::Slice(e) | MonoTy::MutSlice(e) => {
            elem_ty_opt = Option::Some(*e);
            let ca = ctx.addr_of_val(cur);
            ctx.body.push_str("    ");
            c_push_var(&mut ctx.body, ptr_vid);
            ctx.body.push_str(" = tl_ld_ptr(");
            ctx.body.push_str(ca.as_str());
            ctx.body.push_str(");\n    ");
            c_push_var(&mut ctx.body, len_vid);
            ctx.body.push_str(" = tl_ld_u64(");
            ctx.body.push_str(ca.as_str());
            ctx.body.push_str(" + 8);\n");
        }
        MonoTy::Array(e, n) => {
            elem_ty_opt = Option::Some(*e);
            let cnt = *n;
            let ca = ctx.addr_of_val(cur);
            ctx.body.push_str("    ");
            c_push_var(&mut ctx.body, ptr_vid);
            ctx.body.push_str(" = ");
            ctx.body.push_str(ca.as_str());
            ctx.body.push_str(";\n    ");
            c_push_var(&mut ctx.body, len_vid);
            ctx.body.push_str(" = ");
            mono_push_u64_dec(&mut ctx.body, cnt);
            ctx.body.push_str("UL;\n");
        }
        MonoTy::Struct { mod_path, name, targs } => {
            if name.as_str() == "Vec" && targs.len() > 0usize && mod_path.as_str().starts_with("std::") {
                elem_ty_opt = Option::Some(targs[0usize]);
                mod_st.wl.tys.ensure_layout(prog, cur.ty);
                let mut poff: u32 = 0u32;
                let mut loff: u32 = 8u32;
                for fi in 0usize..mod_st.wl.tys.layouts[cur.ty as usize].fields.len() {
                    let fl = &mod_st.wl.tys.layouts[cur.ty as usize].fields[fi];
                    if fl.name.as_str() == "ptr" { poff = fl.offset; }
                    else if fl.name.as_str() == "len" { loff = fl.offset; }
                }
                let ca = ctx.addr_of_val(cur);
                ctx.body.push_str("    ");
                c_push_var(&mut ctx.body, ptr_vid);
                ctx.body.push_str(" = tl_ld_ptr(tl_ptr_add(");
                ctx.body.push_str(ca.as_str());
                ctx.body.push_str(", ");
                mono_push_u32_dec(&mut ctx.body, poff);
                ctx.body.push_str("UL));\n    ");
                c_push_var(&mut ctx.body, len_vid);
                ctx.body.push_str(" = tl_ld_u64(tl_ptr_add(");
                ctx.body.push_str(ca.as_str());
                ctx.body.push_str(", ");
                mono_push_u32_dec(&mut ctx.body, loff);
                ctx.body.push_str("UL));\n");
            }
        }
        _ => {}
    }

    if let Option::Some(ety) = elem_ty_opt {
        let esz = mod_st.wl.tys.size_of(prog, ety);
        let idx_vid = ctx.alloc_scalar_var(TY_USIZE);
        ctx.body.push_str("    ");
        c_push_var(&mut ctx.body, idx_vid);
        ctx.body.push_str(" = 0UL;\n");

        let head_lbl = ctx.alloc_lbl();
        let cont_lbl = ctx.alloc_lbl();
        let break_lbl = ctx.alloc_lbl();
        let scope_depth = ctx.defers.len();
        ctx.loops.push(CLoop {
            label,
            cont_lbl,
            break_lbl,
            has_break: false,
            res_val: Option::None,
            res_ty: TY_UNIT,
            scope_depth,
            is_block: false,
        });

        ctx.emit_lbl(head_lbl);
        ctx.body.push_str("    if (");
        c_push_var(&mut ctx.body, idx_vid);
        ctx.body.push_str(" >= ");
        c_push_var(&mut ctx.body, len_vid);
        ctx.body.push_str(") goto ");
        c_push_lbl(&mut ctx.body, break_lbl);
        ctx.body.push_str(";\n");

        ctx.push_scope();
        let epid = ctx.alloc_ptr_var();
        ctx.body.push_str("    ");
        c_push_var(&mut ctx.body, epid);
        ctx.body.push_str(" = tl_ptr_add(");
        c_push_var(&mut ctx.body, ptr_vid);
        ctx.body.push_str(", ");
        c_push_var(&mut ctx.body, idx_vid);
        ctx.body.push_str(" * ");
        mono_push_u32_dec(&mut ctx.body, esz);
        ctx.body.push_str("UL);\n");
        let ev = CVal { ty: ety, rep: VAL_PTR, var_id: epid, is_lval: true, is_never: false };
        emit_pat_match(ctx, mod_st, prog, pat, ev, 0u8, Option::None);
        let _ = ctx.lower_block(mod_st, prog, body, Option::None, Option::None);
        ctx.emit_defers_for_top(mod_st, prog);
        ctx.pop_scope();

        ctx.emit_lbl(cont_lbl);
        ctx.body.push_str("    ");
        c_push_var(&mut ctx.body, idx_vid);
        ctx.body.push_str(" = ");
        c_push_var(&mut ctx.body, idx_vid);
        ctx.body.push_str(" + 1UL;\n");
        ctx.emit_goto(head_lbl);
        ctx.emit_lbl(break_lbl);
        let _ = ctx.loops.pop();
        return CVal::unit();
    }

    // Case 3: General `Iterator::next(&mut iter)` loop
    let empty_args: Vec<u32> = Vec::new();
    let mut active_iter_v = iter_v;
    let mut next_rm_opt = mod_st.wl.resolve_method_call(
        prog, fidx, active_iter_v.ty, "next", &Option::None,
        ctx.self_ty, &ctx.ty_subst, &ctx.const_subst, &empty_args,
    );
    if next_rm_opt.is_none() {
        if let Option::Some(ii_rm) = mod_st.wl.resolve_method_call(
            prog, fidx, active_iter_v.ty, "into_iter", &Option::None,
            ctx.self_ty, &ctx.ty_subst, &ctx.const_subst, &empty_args,
        ) {
            let adapted = adapt_method_receiver(ctx, mod_st, prog, active_iter_v, ii_rm.deref_steps, ii_rm.auto_ref);
            let call_args: [CVal; 1] = [adapted];
            active_iter_v = emit_inst_call(ctx, mod_st, prog, ii_rm.inst_idx, call_args.as_slice(), Option::None);
            next_rm_opt = mod_st.wl.resolve_method_call(
                prog, fidx, active_iter_v.ty, "next", &Option::None,
                ctx.self_ty, &ctx.ty_subst, &ctx.const_subst, &empty_args,
            );
        }
    }
    c_refuse_shadowed(mod_st, prog, iter_v.ty, "into_iter");
    c_refuse_shadowed(mod_st, prog, active_iter_v.ty, "next");
    if let Option::Some(rm) = next_rm_opt {
        let iter_home = ctx.alloc_ty_val(mod_st, prog, active_iter_v.ty);
        ctx.emit_copy_val_to_dst(mod_st, prog, active_iter_v, iter_home);
        let opt_ty = mod_st.wl.insts[rm.inst_idx].ret_ty;
        mod_st.wl.tys.ensure_layout(prog, opt_ty);
        let mut some_discr: u64 = 1u64;
        let mut some_off: u32 = 0u32;
        let mut some_ty: u32 = TY_UNIT;
        for vi in 0usize..mod_st.wl.tys.layouts[opt_ty as usize].variants.len() {
            if mod_st.wl.tys.layouts[opt_ty as usize].variants[vi].name.as_str() == "Some" {
                some_discr = mod_st.wl.tys.layouts[opt_ty as usize].variants[vi].discr;
                if mod_st.wl.tys.layouts[opt_ty as usize].variants[vi].fields.len() > 0usize {
                    some_off = mod_st.wl.tys.layouts[opt_ty as usize].variants[vi].fields[0usize].offset;
                    some_ty = mod_st.wl.tys.layouts[opt_ty as usize].variants[vi].fields[0usize].ty;
                }
                break;
            }
        }
        let head_lbl = ctx.alloc_lbl();
        let break_lbl = ctx.alloc_lbl();
        let scope_depth = ctx.defers.len();
        ctx.loops.push(CLoop {
            label,
            cont_lbl: head_lbl,
            break_lbl,
            has_break: false,
            res_val: Option::None,
            res_ty: TY_UNIT,
            scope_depth,
            is_block: false,
        });

        ctx.emit_lbl(head_lbl);
        let adapted_it = adapt_method_receiver(ctx, mod_st, prog, iter_home, rm.deref_steps, rm.auto_ref);
        let next_args: [CVal; 1] = [adapted_it];
        let opt_v = emit_inst_call(ctx, mod_st, prog, rm.inst_idx, next_args.as_slice(), Option::None);
        let oa = ctx.addr_of_val(opt_v);
        ctx.body.push_str("    if (tl_ld_u32(");
        ctx.body.push_str(oa.as_str());
        ctx.body.push_str(") != ");
        mono_push_u64_dec(&mut ctx.body, some_discr);
        ctx.body.push_str("u) goto ");
        c_push_lbl(&mut ctx.body, break_lbl);
        ctx.body.push_str(";\n");

        ctx.push_scope();
        let payload_v = project_val_field(ctx, mod_st, prog, opt_v, some_off, some_ty);
        emit_pat_match(ctx, mod_st, prog, pat, payload_v, 0u8, Option::None);
        let _ = ctx.lower_block(mod_st, prog, body, Option::None, Option::None);
        ctx.emit_defers_for_top(mod_st, prog);
        ctx.pop_scope();
        ctx.emit_goto(head_lbl);
        ctx.emit_lbl(break_lbl);
        let _ = ctx.loops.pop();
    }
    CVal::unit()
}

// ---- Standard Function Body Lowering (`lower_mono_fn_inst_c`) ---------------------------------------

fn lower_mono_fn_inst_c(
    mod_st: &mut CModule,
    prog: &MonoProgram,
    inst_idx: usize,
) with Alloc + div {
    if try_lower_special_fn_c(mod_st, prog, inst_idx) {
        return;
    }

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

    let mut body_opt: Option<BlockId> = Option::None;
    let mut has_self = false;
    let mut param_pats: Vec<PatId> = Vec::new();
    let arena = prog.file_arena(fidx);
    if let Option::Some(it) = arena.items.get(iid) {
        if imem.is_none() {
            if let ItemKind::AsmFn(af) = &it.kind {
                let tpl_vec = c_extract_asm_template_bytes(prog.file_src(fidx), &af.templates);
                let tpl = tpl_vec.as_slice();
                let rk = c_ty_kind(prog, &mut mod_st.wl.tys, ret_ty);
                let mut ab = String::with_capacity(128usize);
                if c_bytes_contains(tpl, b"adrp") && c_bytes_contains(tpl, b"@PAGE") {
                    if let Option::Some(sym_str) = c_extract_asm_page_symbol(tpl) {
                        if !mod_st.extra_extern_map.contains_key(&sym_str) {
                            let mut decl = String::from_str("extern const u8 ");
                            decl.push_str(sym_str.as_str());
                            decl.push_str("[];\n");
                            mod_st.extra_externs.push((sym_str.clone(), decl));
                            let _ = mod_st.extra_extern_map.insert(sym_str.clone(), true);
                        }
                        if rk == CK_SCALAR {
                            ab.push_str("    return (u64)(tl_usize)&");
                            ab.push_str(sym_str.as_str());
                            ab.push_str("[0];\n");
                        }
                    } else if rk == CK_SCALAR {
                        ab.push_str("    return ");
                        ab.push_str(c_scalar_zero_lit(&mod_st.wl.tys, ret_ty));
                        ab.push_str(";\n");
                    }
                } else if c_bytes_contains(tpl, b"ldrb") && rk == CK_SCALAR {
                    ab.push_str("    return *(const volatile u8 *)(tl_usize)p0;\n");
                } else if c_bytes_contains(tpl, b"ldr") && c_bytes_contains(tpl, b":w}") && rk == CK_SCALAR {
                    ab.push_str("    return *(const volatile u32 *)(tl_usize)p0;\n");
                } else if c_bytes_contains(tpl, b"ldr") && c_bytes_contains(tpl, b":x}") && rk == CK_SCALAR {
                    ab.push_str("    return *(const volatile u64 *)(tl_usize)p0;\n");
                } else if rk == CK_SCALAR {
                    ab.push_str("    return ");
                    ab.push_str(c_scalar_zero_lit(&mod_st.wl.tys, ret_ty));
                    ab.push_str(";\n");
                }
                c_push_inst_fn(mod_st, prog, inst_idx, ab.as_str());
                return;
            }
        }
        let mut may_fail = false;
        let f_opt: Option<&FnItem> = match imem {
            Option::None => match &it.kind { ItemKind::Fn(f) => Option::Some(f), _ => Option::None },
            Option::Some(mi) => match &it.kind {
                ItemKind::Impl(imp) => {
                    for gi in 0usize..imp.generics.len() {
                        if let GenericParamAst::Effect { .. } = &imp.generics[gi] {
                            may_fail = true;
                        }
                    }
                    if mi < imp.members.len() {
                        match &imp.members[mi].kind { ImplMemberKind::Fn(f) => Option::Some(f), _ => Option::None }
                    } else { Option::None }
                }
                _ => Option::None,
            },
        };
        if let Option::Some(f) = f_opt {
            if fn_item_may_fail(prog.file_src(fidx), f) {
                may_fail = true;
            }
            body_opt = f.body;
            if let Option::Some(sp) = f.params.self_param {
                if !sp.is_ghost { has_self = true; }
            }
            for pi in 0usize..f.params.params.len() {
                if !f.params.params[pi].is_ghost {
                    param_pats.push(f.params.params[pi].pat);
                }
            }
        }
        let _ = may_fail;
    }

    // Re-check `may_fail` outside item borrow for CFnCtx construction
    let mut fn_may_fail = false;
    if let Option::Some(it) = arena.items.get(iid) {
        match imem {
            Option::None => {
                if let ItemKind::Fn(f) = &it.kind {
                    fn_may_fail = fn_item_may_fail(prog.file_src(fidx), f);
                }
            }
            Option::Some(mi) => {
                if let ItemKind::Impl(imp) = &it.kind {
                    for gi in 0usize..imp.generics.len() {
                        if let GenericParamAst::Effect { .. } = &imp.generics[gi] {
                            fn_may_fail = true;
                        }
                    }
                    if mi < imp.members.len() {
                        if let ImplMemberKind::Fn(f) = &imp.members[mi].kind {
                            if fn_item_may_fail(prog.file_src(fidx), f) {
                                fn_may_fail = true;
                            }
                        }
                    }
                }
            }
        }
    }

    let Option::Some(body_bid) = body_opt else {
        let mut tb = String::from_str("    tl_a64_trap(3UL);\n");
        if c_ty_kind(prog, &mut mod_st.wl.tys, ret_ty) == CK_SCALAR {
            tb.push_str("    return ");
            tb.push_str(c_scalar_zero_lit(&mod_st.wl.tys, ret_ty));
            tb.push_str(";\n");
        }
        c_push_inst_fn(mod_st, prog, inst_idx, tb.as_str());
        return;
    };

    let parent_sym = mod_st.c_sym_for_inst(prog, inst_idx);
    let mod_path_str = String::from_str(prog.file_mod_path(fidx));
    let mut ctx = CFnCtx::new(
        fidx,
        iid,
        imem,
        self_ty,
        ty_subst,
        const_subst,
        ret_ty,
        mod_path_str,
        parent_sym,
        fn_may_fail,
    );

    // Receive all incoming C parameters into local stack slots (exact by-value copy semantics)
    let mut recv_vals: Vec<CVal> = Vec::with_capacity(param_tys.len());
    for i in 0usize..param_tys.len() {
        let pty = param_tys[i];
        let pk = c_ty_kind(prog, &mut mod_st.wl.tys, pty);
        if pk == CK_ZST {
            recv_vals.push(CVal::zst(pty));
        } else if pk == CK_SCALAR {
            let vid = ctx.alloc_scalar_var(pty);
            ctx.body.push_str("    ");
            c_push_var(&mut ctx.body, vid);
            ctx.body.push_str(" = p");
            mono_push_u64_dec(&mut ctx.body, i as u64);
            ctx.body.push_str(";\n");
            recv_vals.push(CVal { ty: pty, rep: VAL_SCALAR, var_id: vid, is_lval: true, is_never: false });
        } else {
            let sz = mod_st.wl.tys.size_of(prog, pty);
            let vid = ctx.alloc_agg_var(sz);
            ctx.body.push_str("    tl_memcpy(");
            c_push_var(&mut ctx.body, vid);
            ctx.body.push_str(", p");
            mono_push_u64_dec(&mut ctx.body, i as u64);
            ctx.body.push_str(", ");
            mono_push_u32_dec(&mut ctx.body, sz);
            ctx.body.push_str("u);\n");
            recv_vals.push(CVal { ty: pty, rep: VAL_AGG, var_id: vid, is_lval: true, is_never: false });
        }
    }

    let mut p_cursor: usize = 0usize;
    if has_self && p_cursor < recv_vals.len() {
        let sv = recv_vals[p_cursor];
        ctx.bind_local(String::from_str("self"), sv.ty, sv.rep, sv.var_id);
        p_cursor += 1usize;
    }
    let fn_src = prog.file_src(fidx);
    for pi in 0usize..param_pats.len() {
        if p_cursor >= recv_vals.len() { break; }
        let pv = recv_vals[p_cursor];
        let mut bound_fast = false;
        if let Option::Some(pat_node) = arena.pats.get(param_pats[pi]) {
            match &pat_node.kind {
                PatKind::Wild => { bound_fast = true; }
                PatKind::Ident { name, subpat: Option::None, .. } => {
                    let nm = mono_span_ident(fn_src, *name);
                    ctx.bind_local(nm, pv.ty, pv.rep, pv.var_id);
                    bound_fast = true;
                }
                _ => {}
            }
        }
        if !bound_fast {
            emit_pat_match(&mut ctx, mod_st, prog, param_pats[pi], pv, 0u8, Option::None);
        }
        p_cursor += 1usize;
    }

    let body_res = ctx.lower_block(mod_st, prog, body_bid, Option::Some(ret_ty), Option::None);
    ctx.emit_defers_down_to(mod_st, prog, 0usize);
    if !body_res.is_never {
        ctx.emit_return_val(mod_st, prog, body_res);
    } else if c_ty_kind(prog, &mut mod_st.wl.tys, ret_ty) == CK_SCALAR {
        ctx.body.push_str("    return ");
        ctx.body.push_str(c_scalar_zero_lit(&mod_st.wl.tys, ret_ty));
        ctx.body.push_str(";\n");
    }
    ctx.emit_fn_unwind_epilogue(prog, &mut mod_st.wl.tys);

    if !ctx.err.is_empty() {
        mod_st.record_err(ctx.err.as_str());
    }
    let rendered = ctx.render_decls_and_body(&mod_st.wl.tys);
    c_push_inst_fn(mod_st, prog, inst_idx, rendered.as_str());
}

// ---- Cross-Module ICF, Header-Free Runtime (`tl_rt.c`) & Modular C99 Directory Packing --------------

fn c_body_has_ident(body: &str, ident: &str) -> bool {
    let hb = body.as_bytes();
    let nb = ident.as_bytes();
    let hlen = hb.len();
    let nlen = nb.len();
    if nlen == 0usize || nlen > hlen {
        return false;
    }
    let lim = hlen - nlen + 1usize;
    let mut i: usize = 0usize;
    while i < lim
        decreases lim - i
    {
        if hb[i] == nb[0usize] {
            let left_ok = i == 0usize || !c_is_ident_byte(hb[i - 1usize]);
            let right_ok = (i + nlen) == hlen || !c_is_ident_byte(hb[i + nlen]);
            if left_ok && right_ok {
                let mut ok = true;
                for j in 1usize..nlen {
                    if hb[i + j] != nb[j] {
                        ok = false;
                        break;
                    }
                }
                if ok {
                    return true;
                }
            }
        }
        i += 1usize;
    }
    false
}

fn c_resolve_alias(alias_of: &HashMap<String, String>, sym: &str) -> String with Alloc {
    let mut cur = String::from_str(sym);
    for _ in 0usize..16usize {
        if let Option::Some(next) = alias_of.get(&cur) {
            if next.as_str() == cur.as_str() {
                break;
            }
            cur = next.clone();
        } else {
            break;
        }
    }
    cur
}

fn c_rewrite_body_idents(body: &str, alias_of: &HashMap<String, String>) -> Option<String> with Alloc {
    let bs = body.as_bytes();
    let n = bs.len();
    let mut changed = false;
    let mut out = String::new();
    let mut last_copied: usize = 0usize;
    let mut i: usize = 0usize;
    while i < n
        decreases n - i
    {
        let c = bs[i];
        let is_start = (c >= b'A' && c <= b'Z') || (c >= b'a' && c <= b'z') || c == b'_';
        if is_start {
            let s = i;
            i += 1usize;
            while i < n && c_is_ident_byte(bs[i])
                decreases n - i
            {
                i += 1usize;
            }
            if i - s >= 5usize && bs[s] == b't' && bs[s + 1usize] == b'l' && bs[s + 2usize] == b'_' {
                let mut tok = String::with_capacity(i - s);
                for k in s..i {
                    tok.push(bs[k] as char);
                }
                if let Option::Some(target) = alias_of.get(&tok) {
                    if !changed {
                        out = String::with_capacity(n);
                        changed = true;
                    }
                    for k in last_copied..s {
                        out.push(bs[k] as char);
                    }
                    out.push_str(target.as_str());
                    last_copied = i;
                }
            }
        } else {
            i += 1usize;
        }
    }
    if !changed {
        return Option::None;
    }
    for k in last_copied..n {
        out.push(bs[k] as char);
    }
    Option::Some(out)
}

/// Transitive fixed-point cross-module ICF: repeatedly groups identical non-static, non-entry
/// function bodies, rewrites all callsites to the lexicographically-first canonical symbol, and
/// replaces every folded duplicate with a tiny 1-line forwarding stub. Returns `unique_fun_count`.
fn apply_c_icf(mod_st: &mut CModule) -> usize with Alloc {
    let n_fns = mod_st.fns.len();
    let mut alias_of: HashMap<String, String> = HashMap::with_capacity(n_fns);
    let mut folded_count: usize = 0usize;

    for _round in 0usize..10usize {
        let mut key_to_group: HashMap<String, usize> = HashMap::with_capacity(n_fns);
        let mut groups: Vec<Vec<usize>> = Vec::with_capacity(n_fns);
        for i in 0usize..n_fns {
            if mod_st.fns[i].is_static || mod_st.fns[i].is_entry || !mod_st.fns[i].icf_target.is_empty() {
                continue;
            }
            let mut key = String::with_capacity(mod_st.fns[i].sig_no_name.len() + mod_st.fns[i].body.len() + 2usize);
            key.push_str(mod_st.fns[i].sig_no_name.as_str());
            key.push('\n');
            key.push_str(mod_st.fns[i].body.as_str());
            if let Option::Some(gid) = key_to_group.get(&key) {
                let g = *gid;
                groups.update(g, |v| { v.push(i); });
            } else {
                let gid = groups.len();
                let mut v: Vec<usize> = Vec::with_capacity(2usize);
                v.push(i);
                groups.push(v);
                let _ = key_to_group.insert(key, gid);
            }
        }

        let mut round_merges: usize = 0usize;
        let mut round_aliases: HashMap<String, String> = HashMap::with_capacity(256usize);
        for gi in 0usize..groups.len() {
            let glen = groups[gi].len();
            if glen <= 1usize {
                continue;
            }
            let mut syms: Vec<String> = Vec::with_capacity(glen);
            let mut order: Vec<usize> = Vec::with_capacity(glen);
            for k in 0usize..glen {
                syms.push(mod_st.fns[groups[gi][k]].sym.clone());
                order.push(k);
            }
            heapsort_str_indices(&syms, &mut order);
            let canon_idx = groups[gi][order[0usize]];
            let canon_sym = mod_st.fns[canon_idx].sym.clone();
            let orig_body = mod_st.fns[canon_idx].body.clone();

            for k in 1usize..glen {
                let dup_idx = groups[gi][order[k]];
                let dup_sym = mod_st.fns[dup_idx].sym.clone();
                if c_body_has_ident(orig_body.as_str(), dup_sym.as_str()) {
                    continue;
                }
                let cs_copy = canon_sym.clone();
                mod_st.fns.update(dup_idx, |f| {
                    f.icf_target = cs_copy;
                });
                let _ = alias_of.insert(dup_sym.clone(), canon_sym.clone());
                let _ = round_aliases.insert(dup_sym, canon_sym.clone());
                round_merges += 1usize;
                folded_count += 1usize;
            }
        }
        if round_merges == 0usize {
            break;
        }

        // Rewrite all callsites in surviving function bodies to canonical symbols
        for i in 0usize..n_fns {
            if !mod_st.fns[i].icf_target.is_empty() {
                continue;
            }
            if let Option::Some(new_body) = c_rewrite_body_idents(mod_st.fns[i].body.as_str(), &round_aliases) {
                mod_st.fns.update(i, |f| {
                    f.body = new_body;
                });
            }
        }
    }

    // Replace every folded function body with a tiny 1-line forwarding stub calling its root canonical symbol
    for i in 0usize..n_fns {
        if mod_st.fns[i].icf_target.is_empty() {
            continue;
        }
        let root_canon = c_resolve_alias(&alias_of, mod_st.fns[i].icf_target.as_str());
        let ret_is_scalar = mod_st.fns[i].ret_is_scalar;
        let mut stub = String::with_capacity(root_canon.len() + 32usize);
        stub.push(' ');
        if ret_is_scalar {
            stub.push_str("return ");
        }
        stub.push_str(root_canon.as_str());
        stub.push('(');
        for pi in 0usize..mod_st.fns[i].param_names.len() {
            if pi > 0usize {
                stub.push(',');
            }
            stub.push_str(mod_st.fns[i].param_names[pi].as_str());
        }
        stub.push_str(");\n");
        let rc_copy = root_canon;
        mod_st.fns.update(i, |f| {
            f.body = stub;
            f.icf_target = rc_copy;
        });
    }

    n_fns - folded_count
}

fn emit_header_free_rt_c(entry_sym_name: &str) -> String with Alloc {
    let mut s = String::with_capacity(8192usize);
    s.push_str("/* Tactile header-free ISO C99 runtime. */\n");
    s.push_str("typedef signed char i8;\n");
    s.push_str("typedef unsigned char u8;\n");
    s.push_str("typedef short i16;\n");
    s.push_str("typedef unsigned short u16;\n");
    s.push_str("typedef int i32;\n");
    s.push_str("typedef unsigned int u32;\n");
    s.push_str("typedef long i64;\n");
    s.push_str("typedef unsigned long u64;\n");
    s.push_str("typedef unsigned long tl_usize;\n");
    s.push_str("typedef long tl_isize;\n");
    s.push_str("typedef char tl_chk_u8[sizeof(u8)==1?1:-1];\n");
    s.push_str("typedef char tl_chk_u16[sizeof(u16)==2?1:-1];\n");
    s.push_str("typedef char tl_chk_u32[sizeof(u32)==4?1:-1];\n");
    s.push_str("typedef char tl_chk_u64[sizeof(u64)==8?1:-1];\n");
    s.push_str("typedef char tl_chk_ptr[sizeof(void *)==8?1:-1];\n");
    s.push_str("typedef struct { const u8 *ptr; tl_usize len; } tl_slice_u8;\n");
    s.push_str("typedef struct { const tl_slice_u8 *ptr; tl_usize len; } tl_slice_argv;\n");
    s.push_str("typedef struct { tl_slice_u8 key; tl_slice_u8 val; } tl_env_pair;\n");
    s.push_str("typedef struct { const tl_env_pair *ptr; tl_usize len; } tl_slice_envp;\n");
    s.push_str("typedef void (*tl_eff_fn)(void *ctx, const void *arg, void *ret);\n");
    s.push_str("typedef struct tl_eff_frame { struct tl_eff_frame *prev; u64 op_tag; tl_eff_fn fn; void *ctx; } tl_eff_frame;\n");
    s.push_str("typedef struct tl_fail_frame { struct tl_fail_frame *prev; tl_eff_frame *saved_eff_top; void *payload_dst; tl_usize payload_size; u64 type_tag; u32 caught; u32 _pad; } tl_fail_frame;\n\n");

    s.push_str("extern char **environ;\n");
    s.push_str("extern void *calloc(tl_usize, tl_usize);\n");
    s.push_str("extern void free(void *);\n");
    s.push_str("extern int posix_memalign(void **, tl_usize, tl_usize);\n");
    s.push_str("extern void *memcpy(void *, const void *, tl_usize);\n");
    s.push_str("extern void *memmove(void *, const void *, tl_usize);\n");
    s.push_str("extern void *memset(void *, int, tl_usize);\n");
    s.push_str("extern int memcmp(const void *, const void *, tl_usize);\n");
    s.push_str("extern tl_usize strlen(const char *);\n");
    s.push_str("extern char *strchr(const char *, int);\n");
    s.push_str("extern tl_isize read(int, void *, tl_usize);\n");
    s.push_str("extern tl_isize write(int, const void *, tl_usize);\n");
    s.push_str("extern int close(int);\n");
    s.push_str("extern int openat(int, const char *, int, ...);\n");
    s.push_str("extern int fstat(int, void *);\n");
    s.push_str("extern int fstatat(int, const char *, void *, int);\n");
    s.push_str("extern int mkdirat(int, const char *, u32);\n");
    s.push_str("extern int unlinkat(int, const char *, int);\n");
    s.push_str("extern int renameat(int, const char *, int, const char *);\n");
    s.push_str("extern void *opendir(const char *);\n");
    s.push_str("extern void *readdir(void *);\n");
    s.push_str("extern int closedir(void *);\n");
    s.push_str("extern int dirfd(void *);\n");
    s.push_str("extern char *getcwd(char *, tl_usize);\n");
    s.push_str("extern int clock_gettime(int, void *);\n");
    s.push_str("extern int getrlimit(int, void *);\n");
    s.push_str("extern void *mmap(void *, tl_usize, int, int, int, i64);\n");
    s.push_str("extern int munmap(void *, tl_usize);\n");
    s.push_str("extern void abort(void);\n");
    s.push_str("extern void _exit(int);\n");
    s.push_str("extern int posix_spawnp(int *, const char *, const void *, const void *, char *const [], char *const []);\n");
    s.push_str("extern int waitpid(int, int *, int);\n\n");

    s.push_str("#ifdef __APPLE__\n");
    s.push_str("extern int *__error(void);\n");
    s.push_str("extern int _NSGetExecutablePath(char *, u32 *);\n");
    s.push_str("extern void arc4random_buf(void *, tl_usize);\n");
    s.push_str("#define TL_ERRNO (*__error())\n");
    s.push_str("#define TL_AT_FDCWD (-2)\n");
    s.push_str("#define TL_AT_REMOVEDIR 0x80\n");
    s.push_str("#define TL_O_CREAT 0x200\n");
    s.push_str("#define TL_O_EXCL 0x800\n");
    s.push_str("#define TL_O_TRUNC 0x400\n");
    s.push_str("#define TL_O_APPEND 0x8\n");
    s.push_str("#define TL_O_CLOEXEC 0x1000000\n");
    s.push_str("#define TL_CLOCK_REALTIME 0\n");
    s.push_str("#define TL_CLOCK_MONOTONIC 6\n");
    s.push_str("#define TL_MAP_PRIVATE 2\n");
    s.push_str("#define TL_MAP_SHARED 1\n");
    s.push_str("#define TL_MAP_ANON 0x1000\n");
    s.push_str("#define TL_RLIMIT_STACK 3\n");
    s.push_str("#define TL_RLIMIT_NOFILE 8\n");
    s.push_str("#define TL_RLIMIT_AS 5\n");
    s.push_str("#define TL_DTYPE_OFF 20UL\n");
    s.push_str("#define TL_DNAME_OFF 21UL\n");
    s.push_str("static u32 tl_st_mode(const u8 *b){u16 m=0u;memcpy(&m,b+4,2UL);return (u32)m;}\n");
    s.push_str("static u64 tl_st_size(const u8 *b){i64 v=0L;memcpy(&v,b+96,8UL);return (u64)v;}\n");
    s.push_str("static u64 tl_st_msec(const u8 *b){i64 v=0L;memcpy(&v,b+48,8UL);return (u64)v;}\n");
    s.push_str("static u64 tl_st_mnsec(const u8 *b){i64 v=0L;memcpy(&v,b+56,8UL);return (u64)v;}\n");
    s.push_str("#else\n");
    s.push_str("extern int *__errno_location(void);\n");
    s.push_str("extern tl_isize readlink(const char *, char *, tl_usize);\n");
    s.push_str("extern tl_isize getrandom(void *, tl_usize, unsigned int);\n");
    s.push_str("#define TL_ERRNO (*__errno_location())\n");
    s.push_str("#define TL_AT_FDCWD (-100)\n");
    s.push_str("#define TL_AT_REMOVEDIR 0x200\n");
    s.push_str("#define TL_O_CREAT 0100\n");
    s.push_str("#define TL_O_EXCL 0200\n");
    s.push_str("#define TL_O_TRUNC 01000\n");
    s.push_str("#define TL_O_APPEND 02000\n");
    s.push_str("#define TL_O_CLOEXEC 02000000\n");
    s.push_str("#define TL_CLOCK_REALTIME 0\n");
    s.push_str("#define TL_CLOCK_MONOTONIC 1\n");
    s.push_str("#define TL_MAP_PRIVATE 2\n");
    s.push_str("#define TL_MAP_SHARED 1\n");
    s.push_str("#define TL_MAP_ANON 0x20\n");
    s.push_str("#define TL_RLIMIT_STACK 3\n");
    s.push_str("#define TL_RLIMIT_NOFILE 7\n");
    s.push_str("#define TL_RLIMIT_AS 9\n");
    s.push_str("#define TL_DTYPE_OFF 18UL\n");
    s.push_str("#define TL_DNAME_OFF 19UL\n");
    s.push_str("#if defined(__aarch64__)\n");
    s.push_str("static u32 tl_st_mode(const u8 *b){u32 m=0u;memcpy(&m,b+16,4UL);return m;}\n");
    s.push_str("#else\n");
    s.push_str("static u32 tl_st_mode(const u8 *b){u32 m=0u;memcpy(&m,b+24,4UL);return m;}\n");
    s.push_str("#endif\n");
    s.push_str("static u64 tl_st_size(const u8 *b){i64 v=0L;memcpy(&v,b+48,8UL);return (u64)v;}\n");
    s.push_str("static u64 tl_st_msec(const u8 *b){i64 v=0L;memcpy(&v,b+88,8UL);return (u64)v;}\n");
    s.push_str("static u64 tl_st_mnsec(const u8 *b){i64 v=0L;memcpy(&v,b+96,8UL);return (u64)v;}\n");
    s.push_str("#endif\n\n");

    s.push_str("static tl_slice_u8 *g_argv_buf=(tl_slice_u8 *)0; static tl_usize g_argv_len=0UL;\n");
    s.push_str("static tl_env_pair *g_envp_buf=(tl_env_pair *)0; static tl_usize g_envp_len=0UL; static u32 g_envp_ready=0u;\n");
    s.push_str("static void tl_rt_init_envp(void){\n");
    s.push_str(" if(g_envp_ready)return;\n g_envp_ready=1u;\n if(!environ)return;\n");
    s.push_str(" tl_usize n=0UL; while(environ[n])n++;\n if(n==0UL)return;\n");
    s.push_str(" tl_env_pair *arr=(tl_env_pair *)calloc(n,sizeof(tl_env_pair));\n if(!arr)_exit(137);\n");
    s.push_str(" for(tl_usize i=0UL;i<n;i++){\n");
    s.push_str("  const char *e=environ[i],*eq=strchr(e,'=');\n");
    s.push_str("  arr[i].key.ptr=(const u8 *)e; arr[i].key.len=eq?(tl_usize)(eq-e):strlen(e);\n");
    s.push_str("  if(eq){arr[i].val.ptr=(const u8 *)(eq+1);arr[i].val.len=strlen(eq+1);}else{arr[i].val.ptr=(const u8 *)\"\";arr[i].val.len=0UL;}\n");
    s.push_str(" }\n g_envp_buf=arr; g_envp_len=n;\n}\n");
    s.push_str("static void tl_rt_init_args(int argc,char **argv){\n");
    s.push_str(" free(g_argv_buf); g_argv_buf=(tl_slice_u8 *)0; g_argv_len=0UL;\n");
    s.push_str(" if(argc>0&&argv){\n  tl_usize n=(tl_usize)argc;\n  tl_slice_u8 *arr=(tl_slice_u8 *)calloc(n,sizeof(tl_slice_u8));\n  if(!arr)_exit(137);\n");
    s.push_str("  for(tl_usize i=0UL;i<n;i++){const char *a=argv[i]?argv[i]:\"\";arr[i].ptr=(const u8 *)a;arr[i].len=strlen(a);}\n");
    s.push_str("  g_argv_buf=arr; g_argv_len=n;\n }\n tl_rt_init_envp();\n}\n");
    s.push_str("tl_slice_argv tl_a64_rt_argv(void){tl_slice_argv r;r.ptr=g_argv_buf;r.len=g_argv_len;return r;}\n");
    s.push_str("tl_slice_envp tl_a64_rt_envp(void){tl_rt_init_envp();tl_slice_envp r;r.ptr=g_envp_buf;r.len=g_envp_len;return r;}\n\n");

    s.push_str("static u8 *tl_dangling(tl_usize a){return (u8 *)(a?a:1UL);}\n");
    s.push_str("u8 *tl_a64_try_alloc_bytes(tl_usize sz,tl_usize al){if(sz==0UL)return tl_dangling(al);tl_usize a=al<sizeof(void *)?sizeof(void *):al;void *p=(void *)0;return posix_memalign(&p,a,sz)==0?(u8 *)p:(u8 *)0;}\n");
    s.push_str("u8 *tl_a64_alloc_bytes(tl_usize sz,tl_usize al){u8 *p=tl_a64_try_alloc_bytes(sz,al);if(!p)_exit(137);return p;}\n");
    s.push_str("void tl_a64_dealloc_bytes(u8 *p,tl_usize sz,tl_usize al){(void)al;if(sz&&p)free(p);}\n");
    s.push_str("u8 *tl_a64_realloc_bytes(u8 *p,tl_usize osz,tl_usize nsz,tl_usize al){u8 *np=tl_a64_alloc_bytes(nsz,al);tl_usize n=osz<nsz?osz:nsz;if(n&&p)memcpy(np,p,n);tl_a64_dealloc_bytes(p,osz,al);return np;}\n\n");

    s.push_str("static int tl_dirfd(i32 fd){return fd==-100?TL_AT_FDCWD:(int)fd;}\n");
    s.push_str("static int tl_oflags(u32 lf){u32 a=lf&3u;int hf=a==1u?1:(a==2u?2:0);if(lf&0100u)hf|=TL_O_CREAT;if(lf&0200u)hf|=TL_O_EXCL;if(lf&01000u)hf|=TL_O_TRUNC;if(lf&02000u)hf|=TL_O_APPEND;if(lf&02000000u)hf|=TL_O_CLOEXEC;return hf;}\n");
    s.push_str("static void tl_u32_le(u8 *b,tl_usize o,u32 v){b[o]=(u8)v;b[o+1]=(u8)(v>>8);b[o+2]=(u8)(v>>16);b[o+3]=(u8)(v>>24);}\n");
    s.push_str("static void tl_u64_le(u8 *b,tl_usize o,u64 v){tl_u32_le(b,o,(u32)v);tl_u32_le(b,o+4,(u32)(v>>32));}\n");
    s.push_str("tl_isize tl_a64_sys_write(i32 fd,const u8 *p,tl_usize n){tl_isize r=write(fd,p,n);return r<0L?-(tl_isize)TL_ERRNO:r;}\n");
    s.push_str("tl_isize tl_a64_sys_read(i32 fd,u8 *p,tl_usize n){tl_isize r=read(fd,p,n);return r<0L?-(tl_isize)TL_ERRNO:r;}\n");
    s.push_str("i32 tl_a64_sys_close(i32 fd){return close(fd)<0?-(i32)TL_ERRNO:0;}\n");
    s.push_str("i32 tl_a64_sys_openat(i32 dfd,const u8 *pz,u32 fl,u32 m){int r=openat(tl_dirfd(dfd),(const char *)pz,tl_oflags(fl),(int)m);return r<0?-(i32)TL_ERRNO:(i32)r;}\n");
    s.push_str("i32 tl_a64_sys_open(const u8 *pz,u32 fl,u32 m){return tl_a64_sys_openat(-100,pz,fl,m);}\n");
    s.push_str("i32 tl_a64_sys_fstat(i32 fd,u8 *raw144){u8 st[160];if(fstat(fd,(void *)st)<0)return -(i32)TL_ERRNO;u32 m=tl_st_mode(st);memset(raw144,0,144UL);tl_u32_le(raw144,16UL,m);tl_u32_le(raw144,24UL,m);tl_u64_le(raw144,48UL,tl_st_size(st));tl_u64_le(raw144,88UL,tl_st_msec(st));tl_u64_le(raw144,96UL,tl_st_mnsec(st));return 0;}\n");
    s.push_str("i32 tl_a64_rt_mkdirat(i32 dfd,const u8 *pz,u32 m){return mkdirat(tl_dirfd(dfd),(const char *)pz,m)<0?-(i32)TL_ERRNO:0;}\n");
    s.push_str("i32 tl_a64_rt_unlinkat(i32 dfd,const u8 *pz,u32 fl){return unlinkat(tl_dirfd(dfd),(const char *)pz,(fl&0x200u)?TL_AT_REMOVEDIR:0)<0?-(i32)TL_ERRNO:0;}\n");
    s.push_str("i32 tl_a64_rt_renameat(i32 od,const u8 *oz,i32 nd,const u8 *nz){return renameat(tl_dirfd(od),(const char *)oz,tl_dirfd(nd),(const char *)nz)<0?-(i32)TL_ERRNO:0;}\n");
    s.push_str("tl_isize tl_a64_rt_readdir(const u8 *pz,u8 *ptr,tl_usize len){\n");
    s.push_str(" void *d=opendir((const char *)pz); if(!d)return -(tl_isize)TL_ERRNO;\n");
    s.push_str(" int dfd=dirfd(d); tl_usize pos=0UL;\n");
    s.push_str(" for(;;){\n  TL_ERRNO=0; u8 *ent=(u8 *)readdir(d);\n");
    s.push_str("  if(!ent){int e=TL_ERRNO;closedir(d);return e?-(tl_isize)e:(tl_isize)pos;}\n");
    s.push_str("  const char *nm=(const char *)(ent+TL_DNAME_OFF);\n");
    s.push_str("  if(nm[0]=='.'&&(nm[1]=='\\0'||(nm[1]=='.'&&nm[2]=='\\0')))continue;\n");
    s.push_str("  u8 dt=ent[TL_DTYPE_OFF]; int is_dir=0;\n");
    s.push_str("  if(dt==4u)is_dir=1; else if(dt!=8u){u8 st[160];if(dfd>=0&&fstatat(dfd,nm,(void *)st,0)==0)is_dir=((tl_st_mode(st)&0xf000u)==0x4000u);}\n");
    s.push_str("  tl_usize nlen=strlen(nm);\n");
    s.push_str("  if(nlen>len||pos>len||(nlen+2UL)>(len-pos)){closedir(d);return -34L;}\n");
    s.push_str("  ptr[pos++]=is_dir?(u8)'D':(u8)'F'; memcpy(ptr+pos,nm,nlen); pos+=nlen; ptr[pos++]=0u;\n }\n}\n");
    s.push_str("tl_isize tl_a64_rt_getcwd(u8 *p,tl_usize n){return n==0UL?-34L:(getcwd((char *)p,n)?(tl_isize)strlen((const char *)p):-(tl_isize)TL_ERRNO);}\n");
    s.push_str("tl_isize tl_a64_rt_current_exe(u8 *p,tl_usize n){\n");
    s.push_str("#ifdef __APPLE__\n u32 sz=(u32)(n>0xffffffffUL?0xffffffffUL:n); return _NSGetExecutablePath((char *)p,&sz)==0?(tl_isize)strlen((const char *)p):-34L;\n");
    s.push_str("#else\n tl_isize r=readlink(\"/proc/self/exe\",(char *)p,n); return r<0L?-(tl_isize)TL_ERRNO:((tl_usize)r>=n?-34L:r);\n#endif\n}\n");
    s.push_str("i32 tl_a64_rt_exec(const u8 *argv_nul,tl_usize argc){\n");
    s.push_str(" if(!argv_nul||argc==0UL)return -22;\n");
    s.push_str(" char **argv=(char **)calloc(argc+1UL,sizeof(char *)); if(!argv)return -12;\n");
    s.push_str(" const char *p=(const char *)argv_nul;\n");
    s.push_str(" for(tl_usize i=0UL;i<argc;i++){argv[i]=(char *)(tl_usize)p;p+=strlen(p)+1UL;}\n");
    s.push_str(" int pid=0; int rc=posix_spawnp(&pid,argv[0],(const void *)0,(const void *)0,argv,environ); free(argv);\n");
    s.push_str(" if(rc!=0)return -(i32)rc;\n");
    s.push_str(" int st=0,w; do{w=waitpid(pid,&st,0);}while(w<0&&TL_ERRNO==4);\n");
    s.push_str(" if(w<0)return -(i32)TL_ERRNO;\n");
    s.push_str(" if((st&0x7f)==0)return (st>>8)&0xff;\n");
    s.push_str(" if(((i8)((st&0x7f)+1)>>1)>0)return 128+(st&0x7f);\n return 1;\n}\n");
    s.push_str("i32 tl_a64_sys_clock_gettime(i32 clk,void *outp){i64 ts[2];if(clock_gettime(clk==1?TL_CLOCK_MONOTONIC:TL_CLOCK_REALTIME,(void *)ts)<0)return -(i32)TL_ERRNO;memcpy(outp,ts,16UL);return 0;}\n");
    s.push_str("i32 tl_a64_sys_getrlimit(u32 res,void *outp){u64 rl[2];int hr=res==9u?TL_RLIMIT_AS:(res==7u?TL_RLIMIT_NOFILE:TL_RLIMIT_STACK);if(getrlimit(hr,(void *)rl)<0)return -(i32)TL_ERRNO;memcpy(outp,rl,16UL);return 0;}\n");
    s.push_str("tl_isize tl_a64_sys_getrandom(u8 *p,tl_usize n,u32 fl){\n");
    s.push_str("#ifdef __APPLE__\n (void)fl; arc4random_buf((void *)p,n); return (tl_isize)n;\n");
    s.push_str("#else\n tl_isize r=getrandom((void *)p,n,(unsigned int)fl); return r<0L?-(tl_isize)TL_ERRNO:r;\n#endif\n}\n");
    s.push_str("void *tl_a64_sys_mmap(void *a,tl_usize n,u32 pr,u32 fl,i32 fd,i64 off){int hf=((fl&2u)?TL_MAP_PRIVATE:0)|((fl&1u)?TL_MAP_SHARED:0)|((fl&0x20u)?TL_MAP_ANON:0);void *p=mmap(a,n,(int)pr,hf,fd,off);return p==(void *)(tl_isize)-1L?(void *)(tl_isize)(-(tl_isize)TL_ERRNO):p;}\n");
    s.push_str("i32 tl_a64_sys_munmap(void *a,tl_usize n){return munmap(a,n)<0?-(i32)TL_ERRNO:0;}\n");
    s.push_str("void tl_a64_sys_exit(i32 code){_exit(code);}\n");
    s.push_str("void tl_a64_trap(u64 kind){(void)kind;{tl_isize _r=write(2,\"tactile trap\\n\",13UL);(void)_r;}abort();}\n\n");

    s.push_str("static tl_eff_frame *tl_eff_top=(tl_eff_frame *)0;\n");
    s.push_str("static tl_fail_frame *tl_fail_top=(tl_fail_frame *)0;\n");
    s.push_str("static u32 tl_fail_active=0u;\n");
    s.push_str("void tl_a64_eff_push(tl_eff_frame *f,u64 tag,tl_eff_fn fn,void *ctx){f->prev=tl_eff_top;f->op_tag=tag;f->fn=fn;f->ctx=ctx;tl_eff_top=f;}\n");
    s.push_str("void tl_a64_eff_pop(tl_eff_frame *f){tl_eff_top=f->prev;}\n");
    s.push_str("u64 tl_a64_eff_dispatch(u64 tag,const void *arg,void *ret){\n");
    s.push_str(" for(tl_eff_frame *f=tl_eff_top;f;f=f->prev){\n");
    s.push_str("  if(f->op_tag==tag){tl_eff_frame *s=tl_eff_top;tl_eff_top=f->prev;f->fn(f->ctx,arg,ret);tl_eff_top=s;return 1UL;}\n }\n return 0UL;\n}\n");
    s.push_str("void tl_a64_fail_push(tl_fail_frame *f,u64 tag,void *dst,tl_usize sz){\n");
    s.push_str(" f->prev=tl_fail_top;f->saved_eff_top=tl_eff_top;f->payload_dst=dst;f->payload_size=sz;f->type_tag=tag;f->caught=0u;f->_pad=0u;tl_fail_top=f;\n}\n");
    s.push_str("void tl_a64_fail_pop(tl_fail_frame *f){tl_fail_top=f->prev;}\n");
    s.push_str("void tl_a64_fail_throw(u64 tag,const void *payload,tl_usize sz){\n");
    s.push_str(" for(tl_fail_frame *f=tl_fail_top;f;f=f->prev){\n");
    s.push_str("  if(f->type_tag==tag||f->type_tag==0UL){\n");
    s.push_str("   tl_usize n=sz; if(f->payload_size>0UL&&n>f->payload_size)n=f->payload_size;\n");
    s.push_str("   if(f->payload_dst&&payload&&n>0UL)memcpy(f->payload_dst,payload,n);\n");
    s.push_str("   f->caught=1u; tl_eff_top=f->saved_eff_top; tl_fail_top=f->prev; tl_fail_active=1u; return;\n  }\n }\n");
    s.push_str(" {tl_isize _r=write(2,\"tactile unhandled Fail\\n\",23UL);(void)_r;} abort();\n}\n");
    s.push_str("u32 tl_a64_fail_is_active(void){return tl_fail_active;}\n");
    s.push_str("u32 tl_a64_fail_take_caught(tl_fail_frame *f){if(f->caught){f->caught=0u;tl_fail_active=0u;return 1u;}return 0u;}\n\n");

    s.push_str("extern u8 ");
    s.push_str(entry_sym_name);
    s.push_str("(void);\n");
    s.push_str("int main(int argc,char **argv){tl_rt_init_args(argc,argv);return (int)");
    s.push_str(entry_sym_name);
    s.push_str("();}\n");
    s
}

// ---- Destructors ------------------------------------------------------------------------------------
// The C back end calls no destructor at the end of a scope, nor when `drop(x)` consumes `x`, so a
// `drop` that does more than release memory would be missing from the program.

fn c_in_library(prog: &MonoProgram, fidx: usize) -> bool {
    let krate = prog.files[fidx].crate_name.as_str();
    krate == "std" || krate == "lang"
}

/// Whether `callee` names a function that only releases what it is given.
fn c_is_release_callee(prog: &MonoProgram, fidx: usize, callee: ExprId) -> bool with Alloc + div {
    let Option::Some(x) = prog.file_arena(fidx).exprs.get(callee) else {
        return false;
    };
    let ExprKind::Path(tp) = &x.kind else {
        return false;
    };
    let mut segs: Vec<String> = Vec::with_capacity(tp.segs.len());
    for i in 0usize..tp.segs.len() {
        segs.push(mono_path_seg_str(prog.file_src(fidx), tp.segs[i].kind));
    }
    if segs.len() == 0usize {
        return false;
    }
    let Option::Some((m, n)) = prog.resolve_path_item(fidx, &segs) else {
        // The prelude's `drop`.
        return segs.len() == 1usize && segs[0usize].as_str() == "drop";
    };
    let key = join_two(m.as_str(), n.as_str());
    // The compiler's foreign free of what its native library allocated.
    if key.as_str() == "compiler::passes::precheck::pcb_native_free" {
        return true;
    }
    let Option::Some(loc) = prog.fns.get(&key) else {
        return false;
    };
    let (def_file, _) = *loc;
    let name = n.as_str();
    c_in_library(prog, def_file)
        && (name == "drop" || name == "drop_in_place" || name == "drop_prefix" || name == "dealloc"
            || name == "dealloc_array" || name == "dealloc_cell" || name == "dealloc_bytes"
            || name == "stack_free_uninit_array")
}

fn c_args_only_release(prog: &MonoProgram, fidx: usize, args: &Vec<ArgAst>, calls_drop: &mut bool) -> bool with Alloc + div {
    for i in 0usize..args.len() {
        if !args[i].is_ghost && !c_expr_only_releases(prog, fidx, args[i].expr, calls_drop) {
            return false;
        }
    }
    true
}

/// Whether running `e` in a destructor only takes values apart and frees memory, so that never
/// running it merely leaks. Sets `calls_drop` when it calls some `x.drop()`.
fn c_expr_only_releases(prog: &MonoProgram, fidx: usize, e: ExprId, calls_drop: &mut bool) -> bool with Alloc + div {
    let arena = prog.file_arena(fidx);
    let Option::Some(x) = arena.exprs.get(e) else {
        return false;
    };
    match &x.kind {
        ExprKind::Lit(_) | ExprKind::Path(_) | ExprKind::Return(Option::None) => true,
        ExprKind::Tuple(args) => c_args_only_release(prog, fidx, args, calls_drop),
        ExprKind::Field { base, .. } => c_expr_only_releases(prog, fidx, *base, calls_drop),
        ExprKind::TupleIndex { base, .. } => c_expr_only_releases(prog, fidx, *base, calls_drop),
        ExprKind::Unary { op, operand } => match op {
            UnOp::Ref | UnOp::RefMut | UnOp::Deref => c_expr_only_releases(prog, fidx, *operand, calls_drop),
            _ => false,
        },
        ExprKind::Block(b) => c_block_only_releases(prog, fidx, *b, calls_drop),
        ExprKind::CondLet { scrutinee, .. } => c_expr_only_releases(prog, fidx, *scrutinee, calls_drop),
        ExprKind::If { cond, then_block, else_expr } => {
            let other = match else_expr {
                Option::Some(el) => c_expr_only_releases(prog, fidx, *el, calls_drop),
                Option::None => true,
            };
            other && c_expr_only_releases(prog, fidx, *cond, calls_drop)
                && c_block_only_releases(prog, fidx, *then_block, calls_drop)
        }
        ExprKind::Match { scrutinee, arms } => {
            for i in 0u32..arms.len() {
                let Option::Some(MatchArm::Arm { guard, body, .. }) = arena.arms.get(arms.at(i)) else {
                    return false;
                };
                if guard.is_some() {
                    return false;
                }
                let ArmBody::Expr(be) = body else {
                    return false;
                };
                if !c_expr_only_releases(prog, fidx, *be, calls_drop) {
                    return false;
                }
            }
            c_expr_only_releases(prog, fidx, *scrutinee, calls_drop)
        }
        ExprKind::MethodCall { receiver, method, args, .. } => {
            let name = mono_span_ident(prog.file_src(fidx), *method);
            if name.as_str() != "drop" || args.len() != 0usize {
                return false;
            }
            *calls_drop = true;
            c_expr_only_releases(prog, fidx, *receiver, calls_drop)
        }
        ExprKind::Call { callee, args } => {
            c_is_release_callee(prog, fidx, *callee) && c_args_only_release(prog, fidx, args, calls_drop)
        }
        _ => false,
    }
}

fn c_block_only_releases(prog: &MonoProgram, fidx: usize, b: BlockId, calls_drop: &mut bool) -> bool with Alloc + div {
    let arena = prog.file_arena(fidx);
    let Option::Some(blk) = arena.blocks.get(b) else {
        return false;
    };
    let stmts = blk.stmts;
    for si in 0u32..stmts.len() {
        let Option::Some(st) = arena.stmts.get(stmts.at(si)) else {
            return false;
        };
        let ok = match &st.kind {
            StmtKind::Empty | StmtKind::GhostBlock(_) | StmtKind::GhostAssign { .. }
            | StmtKind::GhostExpr { .. } | StmtKind::Assert { .. } => true,
            StmtKind::Let { is_ghost, init, else_block, .. } => {
                *is_ghost || (else_block.is_none() && c_expr_only_releases(prog, fidx, *init, calls_drop))
            }
            StmtKind::Expr { expr, .. } => c_expr_only_releases(prog, fidx, *expr, calls_drop),
            _ => false,
        };
        if !ok {
            return false;
        }
    }
    match blk.tail {
        Option::Some(t) => c_expr_only_releases(prog, fidx, t, calls_drop),
        Option::None => true,
    }
}

/// Whether every one of `methods` outside `std` and `lang` only releases.
fn c_methods_only_release(
    prog: &MonoProgram,
    methods: Option<&Vec<(usize, ItemId, usize)>>,
    calls_drop: &mut bool,
) -> bool with Alloc + div {
    let Option::Some(found) = methods else {
        return true;
    };
    for i in 0usize..found.len() {
        let (fidx, iid, mi) = found[i];
        if c_in_library(prog, fidx) {
            continue;
        }
        let Option::Some(it) = prog.file_arena(fidx).items.get(iid) else {
            continue;
        };
        let ItemKind::Impl(imp) = &it.kind else {
            continue;
        };
        if mi >= imp.members.len() {
            continue;
        }
        let ImplMemberKind::Fn(f) = &imp.members[mi].kind else {
            continue;
        };
        let Option::Some(body) = f.body else {
            continue;
        };
        if !c_block_only_releases(prog, fidx, body, calls_drop) {
            return false;
        }
    }
    true
}

/// Whether some type of the program has a destructor whose absence can be observed.
fn c_skipped_drop_matters(mod_st: &CModule, prog: &MonoProgram) -> bool with Alloc + div {
    // An inherent method named `drop` matters only if a destructor may be calling it.
    let mut calls_drop = false;
    let mut inherent_acts = false;
    let mut unused = false;
    for i in 0usize..mod_st.wl.tys.ty_arena.len() {
        let key = match &mod_st.wl.tys.ty_arena[i] {
            MonoTy::Struct { mod_path, name, targs: _ } => join_two(mod_path.as_str(), name.as_str()),
            MonoTy::Enum { mod_path, name, targs: _ } => join_two(mod_path.as_str(), name.as_str()),
            _ => continue,
        };
        let method_key = join_two(key.as_str(), "drop");
        // Every trait's `drop`, as `Drop` may be imported under another name.
        if !c_methods_only_release(prog, prog.trait_methods.get(&method_key), &mut calls_drop) {
            return true;
        }
        if !c_methods_only_release(prog, prog.inherent_methods.get(&method_key), &mut unused) {
            inherent_acts = true;
        }
    }
    (calls_drop && inherent_acts) || c_alias_impl_acts(prog)
}

/// An impl written on a type alias is filed under the alias, which no value's type is named by.
fn c_alias_impl_acts(prog: &MonoProgram) -> bool with Alloc + div {
    let mut unused = false;
    for fidx in 0usize..prog.files.len() {
        if c_in_library(prog, fidx) {
            continue;
        }
        let items = prog.files[fidx].items;
        for i in 0u32..items.len() {
            let Option::Some(it) = prog.file_arena(fidx).items.get(items.at(i)) else {
                continue;
            };
            let ItemKind::Impl(imp) = &it.kind else {
                continue;
            };
            let self_key = impl_self_type_key(prog, fidx, imp.self_ty, &imp.generics);
            if imp.trait_ty.is_none() || !prog.type_aliases.contains_key(&self_key) {
                continue;
            }
            for mi in 0usize..imp.members.len() {
                let ImplMemberKind::Fn(f) = &imp.members[mi].kind else {
                    continue;
                };
                let Option::Some(body) = f.body else {
                    continue;
                };
                if mono_decl_ident(prog.file_src(fidx), f.name).as_str() == "drop"
                    && !c_block_only_releases(prog, fidx, body, &mut unused)
                {
                    return true;
                }
            }
        }
    }
    false
}

// ---- Public Multi-Crate C99 Compilation Entry Points ------------------------------------------------

fn run_emit_worklist_c(
    prog: &MonoProgram,
    entry_full_path: &str,
    entry_sym_name: &str,
) -> Result<CModule, String> with Alloc + div {
    let resolved_entry = resolve_default_entry_path(prog, entry_full_path);
    let mut mod_st = CModule::new(entry_sym_name);
    let Option::Some(entry_idx) = mod_st.wl.lookup_fn_by_full_path(
        prog,
        resolved_entry.as_str(),
        Option::Some(entry_sym_name),
    ) else {
        let mut msg = String::from_str("c_lower: entry function not found: ");
        msg.push_str(resolved_entry.as_str());
        return Result::Err(msg);
    };
    mod_st.entry_inst_idx = entry_idx;

    let _ = mod_st.c_sym_for_inst(prog, entry_idx);
    let mut next_used: usize = 0usize;
    while next_used < mod_st.used.len()
    {
        let inst_idx = mod_st.used[next_used];
        next_used += 1usize;
        let sym = mod_st.wl.insts[inst_idx].sym_name.clone();
        lower_mono_fn_inst_c(&mut mod_st, prog, inst_idx);
        if mod_st.wl.tys.unknown_len {
            mod_st.record_err("C back end: an array length that cannot be evaluated is not supported");
        }
        if mod_st.wl.tys.oversized {
            mod_st.record_err("C back end: a type of 2 GiB or more is not supported");
        }
        if !mod_st.wl.ambiguous.is_empty() {
            let mut why = String::from_str("C back end: ");
            why.push_str(mod_st.wl.ambiguous.as_str());
            mod_st.record_err(why.as_str());
        }
        if !mod_st.first_err.is_empty() {
            let mut full = mod_st.first_err.clone();
            full.push_str(" [fn=");
            full.push_str(sym.as_str());
            full.push_str("]");
            return Result::Err(full);
        }
    }
    // Tags are `u32` words: a discriminant outside them would be matched, ordered and cast wrongly.
    for i in 0usize..mod_st.wl.tys.layouts.len() {
        for vi in 0usize..mod_st.wl.tys.layouts[i].variants.len() {
            if mod_st.wl.tys.layouts[i].variants[vi].discr > 4294967295u64 {
                return Result::Err(String::from_str("C back end: an enum discriminant that is negative, above u32::MAX or not evaluable is not supported"));
            }
        }
    }
    if c_skipped_drop_matters(&mod_st, prog) {
        return Result::Err(String::from_str("C back end: a destructor does more than release memory, and destructors are never called"));
    }
    // The checks above may lay out more types.
    if mod_st.wl.tys.unknown_len {
        return Result::Err(String::from_str("C back end: an array length that cannot be evaluated is not supported"));
    }
    if mod_st.wl.tys.oversized {
        return Result::Err(String::from_str("C back end: a type of 2 GiB or more is not supported"));
    }
    Result::Ok(mod_st)
}

fn pack_c99_output(
    mod_st: &mut CModule,
    mono_us: u64,
    emit_us: u64,
) -> MultiC99Output with Alloc {
    let _ = apply_c_icf(mod_st);
    let n_fns = mod_st.fns.len();
    let mut sym_keys: Vec<String> = Vec::with_capacity(n_fns);
    let mut live_idxs: Vec<usize> = Vec::with_capacity(n_fns);
    let mut fn_order: Vec<usize> = Vec::with_capacity(n_fns);
    let mut refs: HashMap<String, bool> = HashMap::with_capacity(256usize);
    let mut total_est: usize = 4096usize + mod_st.rodata_total_bytes * 2usize;
    for i in 0usize..n_fns {
        if !mod_st.fns[i].icf_target.is_empty() {
            continue;
        }
        let k = live_idxs.len();
        live_idxs.push(i);
        sym_keys.push(mod_st.fns[i].sym.clone());
        fn_order.push(k);
        total_est += mod_st.fns[i].proto_no_static.len() * 2usize + mod_st.fns[i].body.len() + 64usize;
        scan_c_idents(mod_st.fns[i].body.as_str(), &mut refs);
    }
    heapsort_str_indices(&sym_keys, &mut fn_order);

    let mut out = String::with_capacity(total_est);
    out.push_str("/* Generated by Tactile strict ISO C99 backend. */\n");
    emit_c99_base_typedefs(&mut out);
    emit_c99_used_externs_and_helpers(&mut out, &mut refs);

    let n_ext = mod_st.extra_externs.len();
    if n_ext > 0usize {
        let mut ekeys: Vec<String> = Vec::with_capacity(n_ext);
        let mut eord: Vec<usize> = Vec::with_capacity(n_ext);
        for i in 0usize..n_ext {
            ekeys.push(mod_st.extra_externs[i].0.clone());
            eord.push(i);
        }
        heapsort_str_indices(&ekeys, &mut eord);
        for i in 0usize..n_ext {
            let idx = eord[i];
            if refs.contains_key(&mod_st.extra_externs[idx].0) {
                out.push_str(mod_st.extra_externs[idx].1.as_str());
            }
        }
    }

    emit_c99_rodata_sorted(&mut out, &mod_st.rodata_items, true);

    for i in 0usize..fn_order.len() {
        let f = &mod_st.fns[live_idxs[fn_order[i]]];
        if f.is_static {
            out.push_str("static ");
        }
        out.push_str(f.proto_no_static.as_str());
        out.push_str(";\n");
    }
    out.push('\n');
    for i in 0usize..fn_order.len() {
        let f = &mod_st.fns[live_idxs[fn_order[i]]];
        push_ascii_comment(&mut out, f.desc.as_str());
        if f.is_static {
            out.push_str("static ");
        }
        out.push_str(f.proto_no_static.as_str());
        out.push_str("{\n");
        out.push_str(f.body.as_str());
        out.push_str("}\n");
    }
    let lines = count_newlines(out.as_str());
    MultiC99Output {
        c_source: out,
        fun_count: mod_st.wl.insts.len(),
        line_count: lines,
        rodata_bytes: mod_st.rodata_total_bytes,
        mono_us,
        emit_us,
    }
}

fn pack_c99_dir_output(
    mod_st: &mut CModule,
    mono_us: u64,
    emit_us: u64,
) -> MultiC99DirOutput with Alloc {
    let unique_fun_count = apply_c_icf(mod_st);
    let n_fns = mod_st.fns.len();

    let mut sym_to_fn: HashMap<String, usize> = HashMap::with_capacity(n_fns);
    let mut mod_to_group: HashMap<String, usize> = HashMap::with_capacity(64usize);
    let mut mod_paths: Vec<String> = Vec::with_capacity(64usize);
    let mut mod_groups: Vec<Vec<usize>> = Vec::with_capacity(64usize);

    for i in 0usize..n_fns {
        if !mod_st.fns[i].icf_target.is_empty() {
            continue;
        }
        let _ = sym_to_fn.insert(mod_st.fns[i].sym.clone(), i);
        let mp = &mod_st.fns[i].mod_path;
        if let Option::Some(gid) = mod_to_group.get(mp) {
            let g = *gid;
            mod_groups.update(g, |v| { v.push(i); });
        } else {
            let gid = mod_paths.len();
            mod_paths.push(mp.clone());
            let mut v: Vec<usize> = Vec::with_capacity(16usize);
            v.push(i);
            mod_groups.push(v);
            let _ = mod_to_group.insert(mp.clone(), gid);
        }
    }

    let n_mods = mod_paths.len();
    let mut mod_order: Vec<usize> = Vec::with_capacity(n_mods);
    for i in 0usize..n_mods {
        mod_order.push(i);
    }
    heapsort_str_indices(&mod_paths, &mut mod_order);

    // Pre-sort rodata & extra_externs once
    let n_ro = mod_st.rodata_items.len();
    let mut ro_keys: Vec<String> = Vec::with_capacity(n_ro);
    let mut ro_order: Vec<usize> = Vec::with_capacity(n_ro);
    for i in 0usize..n_ro {
        ro_keys.push(mod_st.rodata_items[i].sym.clone());
        ro_order.push(i);
    }
    heapsort_str_indices(&ro_keys, &mut ro_order);

    let n_ext = mod_st.extra_externs.len();
    let mut ext_keys: Vec<String> = Vec::with_capacity(n_ext);
    let mut ext_order: Vec<usize> = Vec::with_capacity(n_ext);
    for i in 0usize..n_ext {
        ext_keys.push(mod_st.extra_externs[i].0.clone());
        ext_order.push(i);
    }
    heapsort_str_indices(&ext_keys, &mut ext_order);

    let mut files: Vec<(String, String)> = Vec::with_capacity(n_mods + 2usize);
    let mut used_fnames: HashMap<String, bool> = HashMap::with_capacity(n_mods + 4usize);

    for mi in 0usize..n_mods {
        let gid = mod_order[mi];
        let mp = mod_paths[gid].as_str();
        let g = &mod_groups[gid];
        let m_n = g.len();

        let mut fn_syms: Vec<String> = Vec::with_capacity(m_n);
        let mut fn_ord: Vec<usize> = Vec::with_capacity(m_n);
        let mut local_syms: HashMap<String, bool> = HashMap::with_capacity(m_n);
        let mut refs: HashMap<String, bool> = HashMap::with_capacity(128usize);
        let mut est: usize = 1024usize;
        for k in 0usize..m_n {
            let fi = g[k];
            fn_syms.push(mod_st.fns[fi].sym.clone());
            fn_ord.push(k);
            let _ = local_syms.insert(mod_st.fns[fi].sym.clone(), true);
            scan_c_idents(mod_st.fns[fi].body.as_str(), &mut refs);
            est += mod_st.fns[fi].proto_no_static.len() * 2usize + mod_st.fns[fi].body.len() + 64usize;
        }
        heapsort_str_indices(&fn_syms, &mut fn_ord);

        let mut src = String::with_capacity(est);
        let mut banner = String::from_str("module: ");
        banner.push_str(if mp.is_empty() { "root" } else { mp });
        push_ascii_comment(&mut src, banner.as_str());
        emit_c99_base_typedefs(&mut src);
        emit_c99_used_externs_and_helpers(&mut src, &mut refs);

        // Referenced extra externs (sorted)
        for i in 0usize..n_ext {
            let ei = ext_order[i];
            if refs.contains_key(&mod_st.extra_externs[ei].0) {
                src.push_str(mod_st.extra_externs[ei].1.as_str());
            }
        }

        // Referenced rodata externs (sorted, grouped 8 per line)
        let mut ro_used: Vec<usize> = Vec::new();
        for i in 0usize..n_ro {
            let ri = ro_order[i];
            if refs.contains_key(&mod_st.rodata_items[ri].sym) {
                ro_used.push(ri);
            }
        }
        let mut rui: usize = 0usize;
        while rui < ro_used.len()
            decreases ro_used.len() - rui
        {
            src.push_str("extern const u8 ");
            let lim = if rui + 8usize < ro_used.len() { rui + 8usize } else { ro_used.len() };
            for k in rui..lim {
                if k > rui {
                    src.push(',');
                }
                src.push_str(mod_st.rodata_items[ro_used[k]].sym.as_str());
                src.push_str("[]");
            }
            src.push_str(";\n");
            rui = lim;
        }

        // Referenced cross-module function prototypes (sorted alphabetically)
        let mut xsyms: Vec<String> = Vec::new();
        let mut xidxs: Vec<usize> = Vec::new();
        for fi in 0usize..n_fns {
            if mod_st.fns[fi].is_static || !mod_st.fns[fi].icf_target.is_empty() {
                continue;
            }
            let s = &mod_st.fns[fi].sym;
            if refs.contains_key(s) && !local_syms.contains_key(s) {
                xsyms.push(s.clone());
                xidxs.push(fi);
            }
        }
        if xsyms.len() > 0usize {
            let mut xord: Vec<usize> = Vec::with_capacity(xsyms.len());
            for k in 0usize..xsyms.len() {
                xord.push(k);
            }
            heapsort_str_indices(&xsyms, &mut xord);
            for k in 0usize..xord.len() {
                let fi = xidxs[xord[k]];
                src.push_str("extern ");
                src.push_str(mod_st.fns[fi].proto_no_static.as_str());
                src.push_str(";\n");
            }
        }

        // Forward declarations of functions defined in this module (sorted)
        for k in 0usize..m_n {
            let f = &mod_st.fns[g[fn_ord[k]]];
            if f.is_static {
                src.push_str("static ");
            }
            src.push_str(f.proto_no_static.as_str());
            src.push_str(";\n");
        }
        src.push('\n');

        // Definitions of functions defined in this module (sorted)
        for k in 0usize..m_n {
            let f = &mod_st.fns[g[fn_ord[k]]];
            push_ascii_comment(&mut src, f.desc.as_str());
            if f.is_static {
                src.push_str("static ");
            }
            src.push_str(f.proto_no_static.as_str());
            src.push_str("{\n");
            src.push_str(f.body.as_str());
            src.push_str("}\n");
        }

        let mut fname = String::with_capacity(mp.len() + 12usize);
        fname.push_str("m_");
        if mp.is_empty() {
            fname.push_str("root");
        } else {
            push_sanitized_c_ident(&mut fname, mp);
        }
        fname.push_str(".c");
        if used_fnames.contains_key(&fname) {
            let mut alt = String::with_capacity(fname.len() + 12usize);
            alt.push_str("m_");
            push_sanitized_c_ident(&mut alt, mp);
            alt.push('_');
            push_hex_u64_n(&mut alt, fnv1a_64(mp), 6usize);
            alt.push_str(".c");
            fname = alt;
        }
        let _ = used_fnames.insert(fname.clone(), true);
        files.push((fname, src));
    }

    // Emit `tl_core.c` (content-addressed rodata, ZERO `#` lines)
    let mut core_src = String::with_capacity(mod_st.rodata_total_bytes * 2usize + 256usize);
    core_src.push_str("/* Tactile content-addressed rodata (tl_core.c). */\n");
    core_src.push_str("typedef unsigned char u8;\n");
    emit_c99_rodata_sorted(&mut core_src, &mod_st.rodata_items, false);
    files.push((String::from_str("tl_core.c"), core_src));

    // Emit header-free `tl_rt.c`
    let rt_src = emit_header_free_rt_c(mod_st.entry_sym_name.as_str());
    files.push((String::from_str("tl_rt.c"), rt_src));

    let mut total_bytes: usize = 0usize;
    let mut total_lines: usize = 0usize;
    for i in 0usize..files.len() {
        total_bytes += files[i].1.len();
        total_lines += count_newlines(files[i].1.as_str());
    }

    MultiC99DirOutput {
        files,
        fun_count: mod_st.wl.insts.len(),
        unique_fun_count,
        total_bytes,
        total_lines,
        rodata_bytes: mod_st.rodata_total_bytes,
        mono_us,
        emit_us,
    }
}

/// Loads `manifest_path` (plus optional extra file) and compiles `entry_full_path` to strict ISO C99.
pub fn compile_entry_to_c99(
    manifest_path: &str,
    extra_mod_path: &str,
    extra_file_path: &str,
    entry_full_path: &str,
    entry_sym_name: &str,
    checked: Option<Checked>,
) -> Result<MultiC99Output, String> with World + Alloc + div {
    let t0 = c_now_ns();
    let prog = if extra_file_path.len() == 0usize {
        load_mono_program(manifest_path, checked)?
    } else {
        load_mono_program_with_extra(manifest_path, extra_mod_path, extra_file_path, checked)?
    };
    let t1 = c_now_ns();
    let mut mod_st = run_emit_worklist_c(&prog, entry_full_path, entry_sym_name)?;
    let out = pack_c99_output(&mut mod_st, 0u64, 0u64);
    let t2 = c_now_ns();
    let mut final_out = out;
    final_out.mono_us = t1.saturating_sub(t0) / 1000u64;
    final_out.emit_us = t2.saturating_sub(t1) / 1000u64;
    Result::Ok(final_out)
}

/// Loads `manifest_path` (plus optional extra file) and compiles `entry_full_path` into a modular C99 directory.
pub fn compile_entry_to_c_dir(
    manifest_path: &str,
    extra_mod_path: &str,
    extra_file_path: &str,
    entry_full_path: &str,
    entry_sym_name: &str,
    checked: Option<Checked>,
) -> Result<MultiC99DirOutput, String> with World + Alloc + div {
    let t0 = c_now_ns();
    let prog = if extra_file_path.len() == 0usize {
        load_mono_program(manifest_path, checked)?
    } else {
        load_mono_program_with_extra(manifest_path, extra_mod_path, extra_file_path, checked)?
    };
    let t1 = c_now_ns();
    let mut mod_st = run_emit_worklist_c(&prog, entry_full_path, entry_sym_name)?;
    let out = pack_c99_dir_output(&mut mod_st, 0u64, 0u64);
    let t2 = c_now_ns();
    let mut final_out = out;
    final_out.mono_us = t1.saturating_sub(t0) / 1000u64;
    final_out.emit_us = t2.saturating_sub(t1) / 1000u64;
    Result::Ok(final_out)
}
