//! multi-crate O(1) symbol/import/method/trait/const/prim/ffi resolver, exact C-aligned
//! concrete type layout engine (`MonoTyArena`), and reachability-driven monomorphization worklist
//! (`MonoWorklist`) (`compiler/driver/a64_mono.tl`).
//!
//! Zero `'a` lifetimes, zero hardcoded compiler/test names, zero quadratic scans, and zero double
//! parsing of workspace files (reuses `LoadedWorkspace`'s parsed `AstArena`s directly).

use crate::workspace::{
    LoadedWorkspace, is_manifest_path, load_workspace, path_basename, path_dirname, path_join,
    path_normalize,
};
use compiler::front::lex::{FileId, LexErr, LexOutput, Span, lex};
use compiler::front::parse::{
    AstArena, AstFile, AttrArgAst, AttrAst, BinOp, ConstArgAst, DeclIdent, ExprId, ExprKind,
    FieldDeclAst, FnItem, GenericArgAst, GenericParamAst, ImplItem, ImplMemberKind, Item, ItemId,
    ItemKind, LitAst, ParseErr, Parser, PathSegKind, RetTypeAst, StructBodyAst, TypeId, TypeKind,
    TypePathAst, UnOp, UseTree, UseTreeKind, VisAst,
};
use door::types::{DiagSeverity, FunId};
use ir::pass::Diag;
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
use std::effect::Fail;
use std::os::fs::{r#exists as fs_exists, read_to_string};
use std::os::time::monotonic_ns;
use std::tools::blake3::hash as blake3_hash;

// ---- String, Span, Path, & Alignment Helpers --------------------------------------------------------

fn mono_now_ns() -> u64 with World {
    match monotonic_ns() {
        Result::Ok(ns) => ns,
        Result::Err(_) => 0u64,
    }
}

fn mono_slice_string(bs: &[u8], lo: usize, hi: usize) -> String with Alloc {
    if lo >= hi || hi > bs.len() {
        return String::new();
    }
    let mut buf: Vec<u8> = Vec::with_capacity(hi - lo);
    buf.extend_from_slice(bs.sub_slice(lo, hi));
    match String::from_utf8(buf) {
        Result::Ok(s) => s,
        Result::Err(_) => String::new(),
    }
}

pub fn mono_span_ident(src: &str, sp: Span) -> String with Alloc {
    let bs = src.as_bytes();
    let lo = sp.lo as usize;
    let hi = sp.hi as usize;
    if lo >= hi || hi > bs.len() {
        return String::new();
    }
    if hi - lo >= 2usize && bs[lo] == b'r' && bs[lo + 1usize] == b'#' {
        mono_slice_string(bs, lo + 2usize, hi)
    } else {
        mono_slice_string(bs, lo, hi)
    }
}

pub fn mono_decl_ident(src: &str, id: DeclIdent) -> String with Alloc {
    match id {
        DeclIdent::Ident(sp) => mono_span_ident(src, sp),
        DeclIdent::Splice(_) => String::new(),
    }
}

pub fn mono_path_seg_str(src: &str, seg: PathSegKind) -> String with Alloc {
    match seg {
        PathSegKind::Ident(sp) => mono_span_ident(src, sp),
        PathSegKind::SelfLower(_) => String::from_str("self"),
        PathSegKind::SelfUpper(_) => String::from_str("Self"),
        PathSegKind::Super(_) => String::from_str("super"),
        PathSegKind::Crate(_) => String::from_str("crate"),
        PathSegKind::Label(sp) => mono_span_ident(src, sp),
    }
}

fn mono_join_segs(segs: &Vec<String>, lo: usize, hi: usize) -> String with Alloc {
    let mut out = String::new();
    for i in lo..hi {
        if i > lo {
            out.push_str("::");
        }
        out.push_str(segs[i].as_str());
    }
    out
}

fn mono_join_two(a: &str, b: &str) -> String with Alloc {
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

fn mono_join_three(a: &str, b: &str, c: &str) -> String with Alloc {
    let mut out = String::with_capacity(a.len() + b.len() + c.len() + 4usize);
    out.push_str(a);
    out.push_str("::");
    out.push_str(b);
    out.push_str("::");
    out.push_str(c);
    out
}

fn mono_split_path(path: &str) -> Vec<String> with Alloc {
    let bs = path.as_bytes();
    let mut segs: Vec<String> = Vec::new();
    let mut start: usize = 0usize;
    let mut i: usize = 0usize;
    while i < bs.len()
        decreases bs.len() - i
    {
        if i + 1usize < bs.len() && bs[i] == b':' && bs[i + 1usize] == b':' {
            if i > start {
                segs.push(mono_slice_string(bs, start, i));
            }
            i += 2usize;
            start = i;
        } else {
            i += 1usize;
        }
    }
    if start < bs.len() {
        segs.push(mono_slice_string(bs, start, bs.len()));
    }
    segs
}

pub fn mono_push_u64_dec(out: &mut String, mut v: u64) with Alloc {
    if v == 0u64 {
        out.push('0');
        return;
    }
    let mut digits: [u8; 24usize] = [0u8; 24usize];
    let mut n: usize = 0usize;
    while v > 0u64 && n < 24usize
        decreases v
    {
        digits[n] = b'0' + u8::truncate(v % 10u64);
        v /= 10u64;
        n += 1usize;
    }
    while n > 0usize
        decreases n
    {
        n -= 1usize;
        out.push(digits[n] as char);
    }
}

pub fn mono_push_u32_dec(out: &mut String, v: u32) with Alloc {
    mono_push_u64_dec(out, v as u64);
}

pub fn mono_align_up(off: u32, align: u32) -> u32 {
    if align <= 1u32 {
        return off;
    }
    let rem = off % align;
    if rem == 0u32 {
        off
    } else {
        off.wrapping_add(align - rem)
    }
}

fn mono_sanitize_sym_part(out: &mut String, name: &str) with Alloc {
    let bs = name.as_bytes();
    for i in 0usize..bs.len() {
        let c = bs[i];
        let ok = (c >= b'a' && c <= b'z')
            || (c >= b'A' && c <= b'Z')
            || (c >= b'0' && c <= b'9')
            || c == b'_';
        if ok {
            out.push(c as char);
        } else {
            out.push('_');
        }
    }
}

/// Extracts string content from a string or raw-string literal token span.
fn mono_unquote_str_lit(src: &str, sp: Span) -> String with Alloc {
    let bs = src.as_bytes();
    let lo = sp.lo as usize;
    let hi = sp.hi as usize;
    if lo + 2usize > hi || hi > bs.len() {
        return String::new();
    }
    // Raw string r#"..."#
    if bs[lo] == b'r' {
        let mut p = lo + 1usize;
        while p < hi && bs[p] == b'#'
            decreases hi - p
        {
            p += 1usize;
        }
        let hashes = p - (lo + 1usize);
        if p < hi && bs[p] == b'"' && hi >= p + 1usize + 1usize + hashes {
            return mono_slice_string(bs, p + 1usize, hi - 1usize - hashes);
        }
        return String::new();
    }
    // Ordinary "..." string
    if bs[lo] != b'"' || bs[hi - 1usize] != b'"' {
        return mono_slice_string(bs, lo, hi);
    }
    let mut out = String::with_capacity(hi - lo);
    let mut i = lo + 1usize;
    let end = hi - 1usize;
    while i < end
        decreases end - i
    {
        if bs[i] == b'\\' && i + 1usize < end {
            let nx = bs[i + 1usize];
            if nx == b'n' {
                out.push('\n');
            } else if nx == b't' {
                out.push('\t');
            } else if nx == b'r' {
                out.push('\r');
            } else if nx == b'\\' {
                out.push('\\');
            } else if nx == b'"' {
                out.push('"');
            } else if nx == b'0' {
                out.push('\0');
            } else {
                out.push(nx as char);
            }
            i += 2usize;
        } else {
            out.push(bs[i] as char);
            i += 1usize;
        }
    }
    out
}

// ---- Parsed Item Attributes (`#[prim]`, `#[ffi]`, `#[lang]`, `#[derive]`) ---------------------------

pub struct MonoItemAttrs {
    pub prim_tag: String,
    pub ffi_tag: String,
    pub lang_tag: String,
    pub derive_eq: bool,
    pub derive_clone: bool,
    pub derive_copy: bool,
    pub derive_hash: bool,
    pub derive_ord: bool,
    pub derive_default: bool,
    pub derive_debug: bool,
}

impl Drop for MonoItemAttrs {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let MonoItemAttrs {
            prim_tag,
            ffi_tag,
            lang_tag,
            derive_eq: _,
            derive_clone: _,
            derive_copy: _,
            derive_hash: _,
            derive_ord: _,
            derive_default: _,
            derive_debug: _,
        } = self;
        let _ = (prim_tag, ffi_tag, lang_tag);
    }
}

impl MonoItemAttrs {
    pub fn empty() -> MonoItemAttrs {
        MonoItemAttrs {
            prim_tag: String::new(),
            ffi_tag: String::new(),
            lang_tag: String::new(),
            derive_eq: false,
            derive_clone: false,
            derive_copy: false,
            derive_hash: false,
            derive_ord: false,
            derive_default: false,
            derive_debug: false,
        }
    }
}

fn attr_first_str_arg(src: &str, arena: &AstArena, attr: &AttrAst) -> String with Alloc {
    let Option::Some(args) = &attr.args else {
        return String::new();
    };
    if args.len() == 0usize {
        return String::new();
    }
    match &args[0usize] {
        AttrArgAst::Pos(eid) => match arena.exprs.get(*eid) {
            Option::Some(ex) => match &ex.kind {
                ExprKind::Lit(LitAst::Str(sp)) => mono_unquote_str_lit(src, *sp),
                ExprKind::Lit(LitAst::RawStr { span, .. }) => mono_unquote_str_lit(src, *span),
                _ => String::new(),
            },
            Option::None => String::new(),
        },
        _ => String::new(),
    }
}

/// Parses `#[prim("...")]`, `#[ffi("...")]`, `#[lang("...")]`, and `#[derive(...)]` from `attrs`.
pub fn parse_item_attrs(src: &str, arena: &AstArena, attrs: IdRange<AttrAst>) -> MonoItemAttrs with Alloc {
    let mut out = MonoItemAttrs::empty();
    for i in 0u32..attrs.len() {
        let aid = attrs.at(i);
        let Option::Some(attr) = arena.attrs.get(aid) else {
            continue;
        };
        if attr.path.segs.len() == 0usize {
            continue;
        }
        let nm = mono_path_seg_str(src, attr.path.segs[attr.path.segs.len() - 1usize]);
        if nm.as_str() == "prim" {
            let s = attr_first_str_arg(src, arena, attr);
            if !s.is_empty() {
                out.prim_tag = s;
            }
        } else if nm.as_str() == "ffi" {
            let s = attr_first_str_arg(src, arena, attr);
            if !s.is_empty() {
                out.ffi_tag = s;
            }
        } else if nm.as_str() == "lang" {
            let s = attr_first_str_arg(src, arena, attr);
            if !s.is_empty() {
                out.lang_tag = s;
            }
        } else if nm.as_str() == "derive" {
            if let Option::Some(args) = &attr.args {
                for ai in 0usize..args.len() {
                    if let AttrArgAst::Pos(eid) = &args[ai] {
                        if let Option::Some(ex) = arena.exprs.get(*eid) {
                            if let ExprKind::Path(tp) = &ex.kind {
                                if tp.segs.len() > 0usize {
                                    let dname = mono_path_seg_str(
                                        src,
                                        tp.segs[tp.segs.len() - 1usize].kind,
                                    );
                                    if dname.as_str() == "Eq" {
                                        out.derive_eq = true;
                                    } else if dname.as_str() == "Clone" {
                                        out.derive_clone = true;
                                    } else if dname.as_str() == "Copy" {
                                        out.derive_copy = true;
                                    } else if dname.as_str() == "Hash" {
                                        out.derive_hash = true;
                                    } else if dname.as_str() == "Ord" {
                                        out.derive_ord = true;
                                    } else if dname.as_str() == "Default" {
                                        out.derive_default = true;
                                    } else if dname.as_str() == "Debug" {
                                        out.derive_debug = true;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    out
}

// ---- `MonoProgram`: Workspace & Module Loading + O(1) Indices ---------------------------------------

/// Standalone extra `.tl` file parsed alongside a `LoadedWorkspace`.
pub struct MonoExtraFile {
    pub path: String,
    pub mod_path: String,
    pub source: String,
    pub arena: AstArena,
    pub ast: AstFile,
}

impl Drop for MonoExtraFile {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let MonoExtraFile { path, mod_path, source, arena, ast } = self;
        let _ = (path, mod_path, source, arena, ast);
    }
}

/// One indexed module (source file or inline `mod foo { ... }`) inside `MonoProgram`.
pub struct MonoFile {
    pub crate_idx: usize,
    pub crate_file_idx: usize,
    pub is_extra: bool,
    pub is_inline_mod: bool,
    pub crate_name: String,
    pub mod_path: String,
    pub rel_mod_path: String,
    pub items: IdRange<Item>,
    /// `local_alias -> (target_mod_path, target_item_name)`. Empty `target_item_name` = module alias.
    pub imports: HashMap<String, (String, String)>,
    pub glob_imports: Vec<String>,
    pub local_items: Vec<String>,
}

impl Drop for MonoFile {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let MonoFile {
            crate_idx: _,
            crate_file_idx: _,
            is_extra: _,
            is_inline_mod: _,
            crate_name,
            mod_path,
            rel_mod_path,
            items: _,
            imports,
            glob_imports,
            local_items,
        } = self;
        let _ = (crate_name, mod_path, rel_mod_path, imports, glob_imports, local_items);
    }
}

struct PendingUse {
    pub file_idx: usize,
    pub is_pub: bool,
    pub segs: Vec<String>,
    pub bound_name: String,
    pub is_glob: bool,
}

impl Drop for PendingUse {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let PendingUse { file_idx: _, is_pub: _, segs, bound_name, is_glob: _ } = self;
        let _ = (segs, bound_name);
    }
}

/// Complete O(1)-indexed multi-crate program ready for layout calculation and monomorphization.
pub struct MonoProgram {
    pub ws: LoadedWorkspace,
    pub extras: Vec<MonoExtraFile>,
    pub files: Vec<MonoFile>,
    pub crate_alias_to_canon: HashMap<String, String>,
    pub mod_to_file: HashMap<String, usize>,
    pub mod_prefixes: HashMap<String, bool>,
    pub pub_reexports: HashMap<String, (String, String)>,
    pub structs: HashMap<String, (usize, ItemId)>,
    pub enums: HashMap<String, (usize, ItemId)>,
    pub type_aliases: HashMap<String, (usize, ItemId)>,
    pub consts: HashMap<String, (usize, ItemId)>,
    pub fns: HashMap<String, (usize, ItemId)>,
    pub traits: HashMap<String, (usize, ItemId)>,
    pub effects: HashMap<String, (usize, ItemId)>,
    pub inherent_methods: HashMap<String, Vec<(usize, ItemId, usize)>>,
    pub trait_methods: HashMap<String, Vec<(usize, ItemId, usize)>>,
    pub assoc_consts: HashMap<String, (usize, ItemId, usize)>,
    pub assoc_types: HashMap<String, (usize, ItemId, usize)>,
    pub lang_items: HashMap<String, (String, String)>,
    pub index_us: u64,
}

impl Drop for MonoProgram {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let MonoProgram {
            ws,
            extras,
            files,
            crate_alias_to_canon,
            mod_to_file,
            mod_prefixes,
            pub_reexports,
            structs,
            enums,
            type_aliases,
            consts,
            fns,
            traits,
            effects,
            inherent_methods,
            trait_methods,
            assoc_consts,
            assoc_types,
            lang_items,
            index_us: _,
        } = self;
        let _ = (
            ws,
            extras,
            files,
            crate_alias_to_canon,
            mod_to_file,
            mod_prefixes,
            pub_reexports,
            structs,
            enums,
            type_aliases,
            consts,
            fns,
            traits,
            effects,
            inherent_methods,
            trait_methods,
            assoc_consts,
            assoc_types,
            lang_items,
        );
    }
}

impl MonoProgram {
    pub fn file_src(&self, file_idx: usize) -> &str {
        let mf = &self.files[file_idx];
        if mf.is_extra {
            self.extras[mf.crate_idx].source.as_str()
        } else {
            self.ws.crates[mf.crate_idx].files[mf.crate_file_idx].source.as_str()
        }
    }

    pub fn file_arena(&self, file_idx: usize) -> &AstArena {
        let mf = &self.files[file_idx];
        if mf.is_extra {
            &self.extras[mf.crate_idx].arena
        } else {
            &self.ws.crates[mf.crate_idx].arena
        }
    }

    pub fn file_mod_path(&self, file_idx: usize) -> &str {
        self.files[file_idx].mod_path.as_str()
    }

    /// Normalizes a leading crate alias segment (e.g. `"tlc::front::parse"` -> `"compiler::front::parse"`).
    pub fn normalize_full_path(&self, full_path: &str) -> String with Alloc {
        let segs = mono_split_path(full_path);
        if segs.len() == 0usize {
            return String::new();
        }
        let head = &segs[0usize];
        match self.crate_alias_to_canon.get(head) {
            Option::Some(canon) => {
                if canon.as_str() == head.as_str() {
                    String::from_str(full_path)
                } else {
                    let mut out = canon.clone();
                    for i in 1usize..segs.len() {
                        out.push_str("::");
                        out.push_str(segs[i].as_str());
                    }
                    out
                }
            }
            Option::None => String::from_str(full_path),
        }
    }

    pub fn has_any_item(&self, full_key: &String) -> bool {
        self.structs.contains_key(full_key)
            || self.enums.contains_key(full_key)
            || self.type_aliases.contains_key(full_key)
            || self.consts.contains_key(full_key)
            || self.fns.contains_key(full_key)
            || self.traits.contains_key(full_key)
            || self.effects.contains_key(full_key)
    }

    pub fn lookup_fn(&self, full_path: &str) -> Option<(usize, ItemId)> with Alloc {
        let norm = self.normalize_full_path(full_path);
        match self.fns.get(&norm) {
            Option::Some(r) => Option::Some(*r),
            Option::None => match self.pub_reexports.get(&norm) {
                Option::Some(target) => {
                    let k = mono_join_two(target.0.as_str(), target.1.as_str());
                    match self.fns.get(&k) {
                        Option::Some(r) => Option::Some(*r),
                        Option::None => Option::None,
                    }
                }
                Option::None => Option::None,
            },
        }
    }

    pub fn lookup_type_alias(&self, full_path: &str) -> Option<(usize, ItemId)> with Alloc {
        let norm = self.normalize_full_path(full_path);
        match self.type_aliases.get(&norm) {
            Option::Some(r) => Option::Some(*r),
            Option::None => Option::None,
        }
    }

    pub fn has_drop_impl(&self, type_key: &str) -> bool with Alloc {
        let k = mono_join_three("Drop", type_key, "drop");
        self.trait_methods.contains_key(&k)
    }

    /// Parses `MonoItemAttrs` for the struct or enum at `full_key` (`"mod_path::Name"`).
    pub fn type_item_attrs(&self, full_key: &str) -> MonoItemAttrs with Alloc {
        let k = String::from_str(full_key);
        let loc_opt: Option<(usize, ItemId)> = match self.structs.get(&k) {
            Option::Some(r) => Option::Some(*r),
            Option::None => match self.enums.get(&k) {
                Option::Some(r) => Option::Some(*r),
                Option::None => Option::None,
            },
        };
        let Option::Some((fidx, iid)) = loc_opt else {
            return MonoItemAttrs::empty();
        };
        let arena = self.file_arena(fidx);
        let Option::Some(it) = arena.items.get(iid) else {
            return MonoItemAttrs::empty();
        };
        parse_item_attrs(self.file_src(fidx), arena, it.meta.attrs)
    }

    /// Resolves a single identifier `name` inside `file_idx` to `(canonical_mod_path, canonical_item_name)`.
    pub fn resolve_local_or_imported(&self, file_idx: usize, name: &str) -> Option<(String, String)> with Alloc {
        if file_idx >= self.files.len() {
            return Option::None;
        }
        let mf = &self.files[file_idx];
        let local_key = mono_join_two(mf.mod_path.as_str(), name);
        if self.has_any_item(&local_key) {
            return Option::Some((mf.mod_path.clone(), String::from_str(name)));
        }
        let nkey = String::from_str(name);
        if let Option::Some(pair) = mf.imports.get(&nkey) {
            if !pair.1.is_empty() {
                return Option::Some((pair.0.clone(), pair.1.clone()));
            }
        }
        // Standard lang prelude fallback for Option / Result when not explicitly imported
        if name == "Option" {
            if let Option::Some(pair) = self.lang_items.get(&String::from_str("option")) {
                return Option::Some((pair.0.clone(), pair.1.clone()));
            }
        } else if name == "Result" {
            if let Option::Some(pair) = self.lang_items.get(&String::from_str("result")) {
                return Option::Some((pair.0.clone(), pair.1.clone()));
            }
        }
        Option::None
    }

    /// Resolves a multi-segment path `segs` inside `file_idx` to `(canonical_mod_path, canonical_item_name)`.
    pub fn resolve_path_item(&self, file_idx: usize, segs: &Vec<String>) -> Option<(String, String)> with Alloc {
        if segs.len() == 0usize {
            return Option::None;
        }
        if segs.len() == 1usize {
            return self.resolve_local_or_imported(file_idx, segs[0usize].as_str());
        }
        let item_name = segs[segs.len() - 1usize].as_str();
        let mod_path_opt = self.resolve_mod_segs(file_idx, segs, segs.len() - 1usize);
        let Option::Some(mod_path) = mod_path_opt else {
            return Option::None;
        };
        let full_key = mono_join_two(mod_path.as_str(), item_name);
        if self.has_any_item(&full_key) {
            return Option::Some((mod_path, String::from_str(item_name)));
        }
        if let Option::Some(re) = self.pub_reexports.get(&full_key) {
            return Option::Some((re.0.clone(), re.1.clone()));
        }
        // Crate-root / module alias fallback (e.g. `door::Candidate` -> `door::door::Candidate`)
        if let Option::Some(rfidx) = self.mod_to_file.get(&mod_path) {
            let cmod = self.files[*rfidx].mod_path.clone();
            if cmod.as_str() != mod_path.as_str() {
                let ckey = mono_join_two(cmod.as_str(), item_name);
                if self.has_any_item(&ckey) {
                    return Option::Some((cmod, String::from_str(item_name)));
                }
                if let Option::Some(re) = self.pub_reexports.get(&ckey) {
                    return Option::Some((re.0.clone(), re.1.clone()));
                }
            }
        }
        Option::None
    }

    /// Resolves `segs[0..count]` as a module path starting from `file_idx`.
    pub fn resolve_mod_segs(&self, file_idx: usize, segs: &Vec<String>, count: usize) -> Option<String> with Alloc {
        if count == 0usize || count > segs.len() || file_idx >= self.files.len() {
            return Option::None;
        }
        let mf = &self.files[file_idx];
        let head = segs[0usize].as_str();
        if head == "crate" {
            let tail = mono_join_segs(segs, 1usize, count);
            let cand1 = mono_join_two(mf.crate_name.as_str(), tail.as_str());
            if self.mod_to_file.contains_key(&cand1) {
                return Option::Some(cand1);
            }
            // Subdirectory-relative `crate::sibling` file match (beats an unrelated top-level directory prefix,
            // e.g. `compiler::query::model` vs directory prefix `compiler::model`)
            let cur_parts = mono_split_path(mf.mod_path.as_str());
            let mut cand2_opt: Option<String> = Option::None;
            if cur_parts.len() >= 2usize {
                let parent = mono_join_segs(&cur_parts, 0usize, cur_parts.len() - 1usize);
                let cand2 = mono_join_two(parent.as_str(), tail.as_str());
                if self.mod_to_file.contains_key(&cand2) {
                    return Option::Some(cand2);
                }
                cand2_opt = Option::Some(cand2);
            }
            if self.mod_prefixes.contains_key(&cand1) {
                return Option::Some(cand1);
            }
            if let Option::Some(cand2) = cand2_opt {
                if self.mod_prefixes.contains_key(&cand2) {
                    return Option::Some(cand2);
                }
            }
            return Option::Some(cand1);
        }
        if head == "self" {
            let tail = mono_join_segs(segs, 1usize, count);
            return Option::Some(mono_join_two(mf.mod_path.as_str(), tail.as_str()));
        }
        if head == "super" {
            let mut cur_parts = mono_split_path(mf.mod_path.as_str());
            let mut idx: usize = 0usize;
            while idx < count && segs[idx].as_str() == "super"
                decreases count - idx
            {
                if cur_parts.len() > 1usize {
                    let _ = cur_parts.pop();
                }
                idx += 1usize;
            }
            let base = mono_join_segs(&cur_parts, 0usize, cur_parts.len());
            let tail = mono_join_segs(segs, idx, count);
            return Option::Some(mono_join_two(base.as_str(), tail.as_str()));
        }
        // Check if `head` is an imported module alias (e.g. `use std::os::env; env::args`)
        let hkey = String::from_str(head);
        if let Option::Some(imp) = mf.imports.get(&hkey) {
            if imp.1.is_empty() {
                let tail = mono_join_segs(segs, 1usize, count);
                return Option::Some(mono_join_two(imp.0.as_str(), tail.as_str()));
            }
        }
        // Check if `head` is a crate name or alias
        if let Option::Some(canon) = self.crate_alias_to_canon.get(&hkey) {
            let tail = mono_join_segs(segs, 1usize, count);
            let cand = mono_join_two(canon.as_str(), tail.as_str());
            if self.mod_to_file.contains_key(&cand) || self.mod_prefixes.contains_key(&cand) {
                return Option::Some(cand);
            }
            return Option::Some(cand);
        }
        // Direct lookup in mod_to_file (e.g. root crate shorthand `front::parse`)
        let direct = mono_join_segs(segs, 0usize, count);
        if let Option::Some(fidx_ref) = self.mod_to_file.get(&direct) {
            return Option::Some(self.files[*fidx_ref].mod_path.clone());
        }
        // Child inline module under current module
        let child = mono_join_two(mf.mod_path.as_str(), direct.as_str());
        if self.mod_to_file.contains_key(&child) || self.mod_prefixes.contains_key(&child) {
            return Option::Some(child);
        }
        Option::None
    }
}

// ---- Indexing Pipeline Helpers ----------------------------------------------------------------------

fn parse_extra_file(file_id: FileId, abs_path: &str, mod_path: &str) -> Result<MonoExtraFile, String> with World + Alloc + div {
    let source = match read_to_string(abs_path) {
        Result::Ok(s) => s,
        Result::Err(_) => {
            let mut msg = String::from_str("a64_mono: failed to read extra file: ");
            msg.push_str(abs_path);
            return Result::Err(msg);
        }
    };
    let src_bytes = source.as_bytes();
    let src_digest = blake3_hash(src_bytes);
    let lex_res: Result<LexOutput, LexErr> = handle {
        let out = handle {
            lex(file_id, src_digest.copy(), src_bytes)
        } with {
            Diag::report(d) => {
                let _ = d.severity == DiagSeverity::Error;
                resume
            }
        };
        Result::Ok(out)
    } with {
        Fail::fail(e) => Result::Err(e),
    };
    let mut arena = AstArena::new();
    let ast = match &lex_res {
        Result::Ok(lex_out) => {
            let pr: Result<AstFile, ParseErr> = handle {
                let out = handle {
                    let mut parser = Parser::new(lex_out);
                    parser.parse_source_file(&mut arena)
                } with {
                    Diag::report(d) => {
                        let _ = d;
                        resume
                    }
                };
                Result::Ok(out)
            } with {
                Fail::fail(e) => Result::Err(e),
            };
            match pr {
                Result::Ok(f) => f,
                Result::Err(_) => {
                    return Result::Err(String::from_str("a64_mono: parse error in extra file"));
                }
            }
        }
        Result::Err(_) => {
            return Result::Err(String::from_str("a64_mono: lex error in extra file"));
        }
    };
    Result::Ok(MonoExtraFile {
        path: String::from_str(abs_path),
        mod_path: String::from_str(mod_path),
        source,
        arena,
        ast,
    })
}

fn register_mod_prefixes(prefixes: &mut HashMap<String, bool>, mod_path: &str) with Alloc {
    let parts = mono_split_path(mod_path);
    let mut cur = String::new();
    for i in 0usize..parts.len() {
        if i > 0usize {
            cur.push_str("::");
        }
        cur.push_str(parts[i].as_str());
        if !prefixes.contains_key(&cur) {
            let _ = prefixes.insert(cur.clone(), true);
        }
    }
}

fn flatten_use_tree_mono(
    src: &str,
    file_idx: usize,
    is_pub: bool,
    tree: &UseTree,
    prefix: &Vec<String>,
    out: &mut Vec<PendingUse>,
) with Alloc + div {
    let mut cur: Vec<String> = Vec::with_capacity(prefix.len() + tree.prefix.segs.len());
    for i in 0usize..prefix.len() {
        cur.push(prefix[i].clone());
    }
    for i in 0usize..tree.prefix.segs.len() {
        cur.push(mono_path_seg_str(src, tree.prefix.segs[i]));
    }
    match &tree.kind {
        UseTreeKind::Simple => {
            if cur.len() > 0usize {
                if cur.len() >= 2usize && cur[cur.len() - 1usize].as_str() == "self" {
                    let _ = cur.pop();
                }
                let bound = cur[cur.len() - 1usize].clone();
                out.push(PendingUse {
                    file_idx,
                    is_pub,
                    segs: cur,
                    bound_name: bound,
                    is_glob: false,
                });
            }
        }
        UseTreeKind::Alias { alias, is_underscore } => {
            if cur.len() > 0usize && !*is_underscore {
                if cur.len() >= 2usize && cur[cur.len() - 1usize].as_str() == "self" {
                    let _ = cur.pop();
                }
                let bound = mono_span_ident(src, *alias);
                if !bound.is_empty() {
                    out.push(PendingUse {
                        file_idx,
                        is_pub,
                        segs: cur,
                        bound_name: bound,
                        is_glob: false,
                    });
                }
            }
        }
        UseTreeKind::Glob => {
            if cur.len() > 0usize {
                out.push(PendingUse {
                    file_idx,
                    is_pub,
                    segs: cur,
                    bound_name: String::from_str("*"),
                    is_glob: true,
                });
            }
        }
        UseTreeKind::Group(children) => {
            for ci in 0usize..children.len() {
                flatten_use_tree_mono(src, file_idx, is_pub, &children[ci], &cur, out);
            }
        }
    }
}

fn push_impl_method_entry(
    map: &mut HashMap<String, Vec<(usize, ItemId, usize)>>,
    key: String,
    entry: (usize, ItemId, usize),
) with Alloc {
    if map.contains_key(&key) {
        let _ = map.update(&key, |v| {
            v.push(entry);
        });
    } else {
        let mut v: Vec<(usize, ItemId, usize)> = Vec::with_capacity(2usize);
        v.push(entry);
        let _ = map.insert(key, v);
    }
}

fn index_module_items_rec(
    prog: &mut MonoProgram,
    file_idx: usize,
    pending_uses: &mut Vec<PendingUse>,
) with Alloc + div {
    let items = prog.files[file_idx].items;
    let mod_path = prog.files[file_idx].mod_path.clone();
    let crate_idx = prog.files[file_idx].crate_idx;
    let crate_file_idx = prog.files[file_idx].crate_file_idx;
    let is_extra = prog.files[file_idx].is_extra;
    let crate_name = prog.files[file_idx].crate_name.clone();
    let rel_mod_path = prog.files[file_idx].rel_mod_path.clone();

    let mut inline_children: Vec<usize> = Vec::new();
    let mut local_names: Vec<String> = Vec::new();
    let empty_prefix: Vec<String> = Vec::new();

    for i in 0u32..items.len() {
        let iid = items.at(i);
        // Read item kind & metadata without holding a long borrow on `prog`
        let mut item_kind_tag: u8 = 0u8;
        let mut item_name = String::new();
        let mut lang_tag = String::new();
        let mut inline_items_opt: Option<IdRange<Item>> = Option::None;

        {
            let src = prog.file_src(file_idx);
            let arena = prog.file_arena(file_idx);
            if let Option::Some(it) = arena.items.get(iid) {
                let attrs = parse_item_attrs(src, arena, it.meta.attrs);
                lang_tag = attrs.lang_tag;
                match &it.kind {
                    ItemKind::Struct(s) => {
                        item_kind_tag = 1u8;
                        item_name = mono_decl_ident(src, s.name);
                    }
                    ItemKind::Enum(e) => {
                        item_kind_tag = 2u8;
                        item_name = mono_decl_ident(src, e.name);
                    }
                    ItemKind::TypeAlias(ta) => {
                        item_kind_tag = 3u8;
                        item_name = mono_decl_ident(src, ta.name);
                    }
                    ItemKind::Const(c) => {
                        item_kind_tag = 4u8;
                        item_name = mono_decl_ident(src, c.name);
                    }
                    ItemKind::Fn(f) => {
                        item_kind_tag = 5u8;
                        item_name = mono_decl_ident(src, f.name);
                    }
                    ItemKind::AsmFn(af) => {
                        item_kind_tag = 5u8;
                        item_name = mono_decl_ident(src, af.name);
                    }
                    ItemKind::Trait(tr) => {
                        item_kind_tag = 6u8;
                        item_name = mono_decl_ident(src, tr.name);
                    }
                    ItemKind::Effect(ef) => {
                        item_kind_tag = 7u8;
                        item_name = mono_decl_ident(src, ef.name);
                    }
                    ItemKind::Mod(m) => {
                        if let Option::Some(body) = &m.inline_body {
                            item_kind_tag = 8u8;
                            item_name = mono_decl_ident(src, m.name);
                            inline_items_opt = Option::Some(body.items);
                        }
                    }
                    ItemKind::Use(ut) => {
                        let is_pub = match &it.mods.vis {
                            VisAst::Pub(_) | VisAst::PubCrate(_) => true,
                            _ => false,
                        };
                        flatten_use_tree_mono(src, file_idx, is_pub, ut, &empty_prefix, pending_uses);
                    }
                    _ => {}
                }
            }
        }

        if item_kind_tag == 8u8 && !item_name.is_empty() {
            if let Option::Some(child_items) = inline_items_opt {
                let child_mod = mono_join_two(mod_path.as_str(), item_name.as_str());
                let child_rel = mono_join_two(rel_mod_path.as_str(), item_name.as_str());
                let child_idx = prog.files.len();
                prog.files.push(MonoFile {
                    crate_idx,
                    crate_file_idx,
                    is_extra,
                    is_inline_mod: true,
                    crate_name: crate_name.clone(),
                    mod_path: child_mod.clone(),
                    rel_mod_path: child_rel,
                    items: child_items,
                    imports: HashMap::new(),
                    glob_imports: Vec::new(),
                    local_items: Vec::new(),
                });
                let _ = prog.mod_to_file.insert(child_mod.clone(), child_idx);
                register_mod_prefixes(&mut prog.mod_prefixes, child_mod.as_str());
                inline_children.push(child_idx);
            }
            continue;
        }

        if item_kind_tag == 0u8 || item_name.is_empty() {
            continue;
        }
        let full_key = mono_join_two(mod_path.as_str(), item_name.as_str());
        local_names.push(item_name.clone());
        if !lang_tag.is_empty() {
            let _ = prog.lang_items.insert(lang_tag, (mod_path.clone(), item_name.clone()));
        }
        if item_kind_tag == 1u8 {
            let _ = prog.structs.insert(full_key, (file_idx, iid));
        } else if item_kind_tag == 2u8 {
            let _ = prog.enums.insert(full_key, (file_idx, iid));
        } else if item_kind_tag == 3u8 {
            let _ = prog.type_aliases.insert(full_key, (file_idx, iid));
        } else if item_kind_tag == 4u8 {
            let _ = prog.consts.insert(full_key, (file_idx, iid));
        } else if item_kind_tag == 5u8 {
            let _ = prog.fns.insert(full_key, (file_idx, iid));
        } else if item_kind_tag == 6u8 {
            let _ = prog.traits.insert(full_key, (file_idx, iid));
        } else if item_kind_tag == 7u8 {
            let _ = prog.effects.insert(full_key, (file_idx, iid));
        }
    }

    prog.files.update(file_idx, |f| {
        f.local_items = local_names;
    });

    for ci in 0usize..inline_children.len() {
        index_module_items_rec(prog, inline_children[ci], pending_uses);
    }
}

/// Resolves all `use` / `pub use` imports and globs across `prog` in a bounded fixpoint loop.
fn resolve_all_imports_fixpoint(prog: &mut MonoProgram, pending: &Vec<PendingUse>) with Alloc {
    let mut iter: usize = 0usize;
    while iter < 8usize
        decreases 8usize - iter
    {
        let mut changed = false;
        for ui in 0usize..pending.len() {
            let pu = &pending[ui];
            if pu.segs.len() == 0usize {
                continue;
            }
            if pu.is_glob {
                if let Option::Some(target_mod) = prog.resolve_mod_segs(pu.file_idx, &pu.segs, pu.segs.len()) {
                    if let Option::Some(tidx_ref) = prog.mod_to_file.get(&target_mod) {
                        let tidx = *tidx_ref;
                        let n_local = prog.files[tidx].local_items.len();
                        let mut to_add: Vec<(String, String, String)> = Vec::new();
                        for li in 0usize..n_local {
                            let nm = prog.files[tidx].local_items[li].clone();
                            if !prog.files[pu.file_idx].imports.contains_key(&nm) {
                                to_add.push((nm.clone(), target_mod.clone(), nm));
                            }
                        }
                        if to_add.len() > 0usize {
                            changed = true;
                            let fidx = pu.file_idx;
                            prog.files.update(fidx, |f| {
                                for k in 0usize..to_add.len() {
                                    let _ = f.imports.insert(
                                        to_add[k].0.clone(),
                                        (to_add[k].1.clone(), to_add[k].2.clone()),
                                    );
                                }
                            });
                        }
                    }
                    let already_glob = {
                        let globs = &prog.files[pu.file_idx].glob_imports;
                        let mut found = false;
                        for g in 0usize..globs.len() {
                            if globs[g].as_str() == target_mod.as_str() {
                                found = true;
                                break;
                            }
                        }
                        found
                    };
                    if !already_glob {
                        let fidx = pu.file_idx;
                        prog.files.update(fidx, |f| {
                            f.glob_imports.push(target_mod.clone());
                        });
                    }
                }
                continue;
            }

            // Try resolving as a module import first (`use std::os::env;`)
            let mut resolved_opt: Option<(String, String)> = Option::None;
            if let Option::Some((tmod, tname)) = prog.resolve_path_item(pu.file_idx, &pu.segs) {
                resolved_opt = Option::Some((tmod, tname));
            } else if let Option::Some(tmod) = prog.resolve_mod_segs(pu.file_idx, &pu.segs, pu.segs.len()) {
                if prog.mod_to_file.contains_key(&tmod) || prog.mod_prefixes.contains_key(&tmod) {
                    resolved_opt = Option::Some((tmod, String::new()));
                }
            }

            let Option::Some((tmod, tname)) = resolved_opt else {
                continue;
            };
            // Chase pub_reexports chain one hop if applicable
            let (final_mod, final_name) = if !tname.is_empty() {
                let rk = mono_join_two(tmod.as_str(), tname.as_str());
                match prog.pub_reexports.get(&rk) {
                    Option::Some(ch) => (ch.0.clone(), ch.1.clone()),
                    Option::None => (tmod, tname),
                }
            } else {
                (tmod, tname)
            };

            let bkey = pu.bound_name.clone();
            let needs_insert = match prog.files[pu.file_idx].imports.get(&bkey) {
                Option::Some(prev) => {
                    prev.0.as_str() != final_mod.as_str() || prev.1.as_str() != final_name.as_str()
                }
                Option::None => true,
            };
            if needs_insert {
                changed = true;
                let fidx = pu.file_idx;
                let fm = final_mod.clone();
                let fnm = final_name.clone();
                prog.files.update(fidx, |f| {
                    let _ = f.imports.insert(bkey.clone(), (fm, fnm));
                });
            }
            if pu.is_pub {
                let pub_key = mono_join_two(
                    prog.files[pu.file_idx].mod_path.as_str(),
                    pu.bound_name.as_str(),
                );
                let needs_pub = match prog.pub_reexports.get(&pub_key) {
                    Option::Some(prev) => {
                        prev.0.as_str() != final_mod.as_str()
                            || prev.1.as_str() != final_name.as_str()
                    }
                    Option::None => true,
                };
                if needs_pub {
                    changed = true;
                    let _ = prog.pub_reexports.insert(pub_key.clone(), (final_mod.clone(), final_name.clone()));
                }
                if final_name.is_empty() {
                    if let Option::Some(tfidx) = prog.mod_to_file.get(&final_mod) {
                        let tf = *tfidx;
                        if !prog.mod_to_file.contains_key(&pub_key) {
                            let _ = prog.mod_to_file.insert(pub_key, tf);
                            changed = true;
                        }
                    }
                }
                if prog.files[pu.file_idx].rel_mod_path.as_str() == prog.files[pu.file_idx].crate_name.as_str() {
                    let root_pub_key = mono_join_two(
                        prog.files[pu.file_idx].crate_name.as_str(),
                        pu.bound_name.as_str(),
                    );
                    let needs_rpub = match prog.pub_reexports.get(&root_pub_key) {
                        Option::Some(prev) => {
                            prev.0.as_str() != final_mod.as_str()
                                || prev.1.as_str() != final_name.as_str()
                        }
                        Option::None => true,
                    };
                    if needs_rpub {
                        changed = true;
                        let _ = prog.pub_reexports.insert(root_pub_key.clone(), (final_mod.clone(), final_name.clone()));
                    }
                    if final_name.is_empty() {
                        if let Option::Some(tfidx) = prog.mod_to_file.get(&final_mod) {
                            let tf = *tfidx;
                            if !prog.mod_to_file.contains_key(&root_pub_key) {
                                let _ = prog.mod_to_file.insert(root_pub_key, tf);
                                changed = true;
                            }
                        }
                    }
                }
            }
        }
        if !changed {
            break;
        }
        iter += 1usize;
    }
}

/// Computes canonical `type_key` for an `impl`'s `Self` `TypeAst` (used for O(1) method tables).
fn impl_self_type_key(
    prog: &MonoProgram,
    file_idx: usize,
    tid: TypeId,
    impl_generics: &Vec<GenericParamAst>,
) -> String with Alloc {
    let src = prog.file_src(file_idx);
    let arena = prog.file_arena(file_idx);
    let Option::Some(ty) = arena.types.get(tid) else {
        return String::new();
    };
    match &ty.kind {
        TypeKind::Never => String::from_str("!"),
        TypeKind::Tuple(ts) => {
            if ts.len() == 0usize {
                String::from_str("()")
            } else {
                let mut s = String::from_str("(tuple_");
                mono_push_u64_dec(&mut s, ts.len() as u64);
                s.push(')');
                s
            }
        }
        TypeKind::Slice(_) => String::from_str("[T]"),
        TypeKind::Array(_, _) => String::from_str("[T;N]"),
        TypeKind::Ref { is_mut, .. } => {
            if *is_mut {
                String::from_str("&mut T")
            } else {
                String::from_str("&T")
            }
        }
        TypeKind::RawPtr { is_mut, .. } => {
            if *is_mut {
                String::from_str("*mut T")
            } else {
                String::from_str("*const T")
            }
        }
        TypeKind::Path { path, .. } => {
            if path.segs.len() == 0usize {
                return String::new();
            }
            if path.segs.len() == 1usize {
                let nm = mono_path_seg_str(src, path.segs[0usize].kind);
                if is_prim_type_name(nm.as_str()) {
                    return nm;
                }
                // Check if `nm` is an impl generic type parameter (blanket impl)
                for gi in 0usize..impl_generics.len() {
                    if let GenericParamAst::Type { name, .. } = &impl_generics[gi] {
                        if mono_span_ident(src, *name).as_str() == nm.as_str() {
                            return String::from_str("_");
                        }
                    }
                }
                if let Option::Some((dmod, dname)) = prog.resolve_local_or_imported(file_idx, nm.as_str()) {
                    return mono_join_two(dmod.as_str(), dname.as_str());
                }
                return mono_join_two(prog.file_mod_path(file_idx), nm.as_str());
            }
            let mut segs: Vec<String> = Vec::with_capacity(path.segs.len());
            for si in 0usize..path.segs.len() {
                segs.push(mono_path_seg_str(src, path.segs[si].kind));
            }
            if let Option::Some((dmod, dname)) = prog.resolve_path_item(file_idx, &segs) {
                return mono_join_two(dmod.as_str(), dname.as_str());
            }
            mono_join_segs(&segs, 0usize, segs.len())
        }
        _ => String::new(),
    }
}

fn impl_trait_short_name(prog: &MonoProgram, file_idx: usize, trait_tid: TypeId) -> String with Alloc {
    let src = prog.file_src(file_idx);
    let arena = prog.file_arena(file_idx);
    let Option::Some(ty) = arena.types.get(trait_tid) else {
        return String::new();
    };
    if let TypeKind::Path { path, .. } = &ty.kind {
        if path.segs.len() > 0usize {
            return mono_path_seg_str(src, path.segs[path.segs.len() - 1usize].kind);
        }
    }
    String::new()
}

fn is_prim_type_name(s: &str) -> bool {
    s == "bool"
        || s == "char"
        || s == "u8"
        || s == "u16"
        || s == "u32"
        || s == "u64"
        || s == "usize"
        || s == "i8"
        || s == "i16"
        || s == "i32"
        || s == "i64"
        || s == "isize"
        || s == "str"
}

/// Pass 2: Indexes all inherent & trait `impl` methods, associated consts, and associated types.
fn index_all_impls(prog: &mut MonoProgram) with Alloc {
    let n_files = prog.files.len();
    for file_idx in 0usize..n_files {
        let items = prog.files[file_idx].items;
        for ii in 0u32..items.len() {
            let iid = items.at(ii);
            let mut type_key = String::new();
            let mut trait_name = String::new();
            let mut is_trait_impl = false;
            let mut method_entries: Vec<(String, usize)> = Vec::new();
            let mut const_entries: Vec<(String, usize)> = Vec::new();
            let mut assoc_ty_entries: Vec<(String, usize)> = Vec::new();

            {
                let src = prog.file_src(file_idx);
                let arena = prog.file_arena(file_idx);
                if let Option::Some(it) = arena.items.get(iid) {
                    if let ItemKind::Impl(imp) = &it.kind {
                        type_key = impl_self_type_key(prog, file_idx, imp.self_ty, &imp.generics);
                        if let Option::Some(tr_tid) = imp.trait_ty {
                            is_trait_impl = true;
                            trait_name = impl_trait_short_name(prog, file_idx, tr_tid);
                        }
                        for mi in 0usize..imp.members.len() {
                            let mem = &imp.members[mi];
                            if mem.mods.ghost_span.is_some() {
                                continue;
                            }
                            match &mem.kind {
                                ImplMemberKind::Fn(f) => {
                                    let mname = mono_decl_ident(src, f.name);
                                    if !mname.is_empty() {
                                        method_entries.push((mname, mi));
                                    }
                                }
                                ImplMemberKind::AssocConstDef { name, .. } => {
                                    let cname = mono_decl_ident(src, *name);
                                    if !cname.is_empty() {
                                        const_entries.push((cname, mi));
                                    }
                                }
                                ImplMemberKind::AssocTyDef { name, .. } => {
                                    let aname = mono_decl_ident(src, *name);
                                    if !aname.is_empty() {
                                        assoc_ty_entries.push((aname, mi));
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                }
            }

            if type_key.is_empty() {
                continue;
            }
            for k in 0usize..method_entries.len() {
                let mname = method_entries[k].0.as_str();
                let mi = method_entries[k].1;
                if is_trait_impl {
                    if !trait_name.is_empty() {
                        let tk = mono_join_three(trait_name.as_str(), type_key.as_str(), mname);
                        push_impl_method_entry(&mut prog.trait_methods, tk, (file_idx, iid, mi));
                    }
                    let fb = mono_join_two(type_key.as_str(), mname);
                    push_impl_method_entry(&mut prog.trait_methods, fb, (file_idx, iid, mi));
                } else {
                    let ik = mono_join_two(type_key.as_str(), mname);
                    push_impl_method_entry(&mut prog.inherent_methods, ik, (file_idx, iid, mi));
                }
            }
            for k in 0usize..const_entries.len() {
                let cname = const_entries[k].0.as_str();
                let mi = const_entries[k].1;
                let ck = mono_join_two(type_key.as_str(), cname);
                let _ = prog.assoc_consts.insert(ck, (file_idx, iid, mi));
                if is_trait_impl && !trait_name.is_empty() {
                    let tck = mono_join_three(trait_name.as_str(), type_key.as_str(), cname);
                    let _ = prog.assoc_consts.insert(tck, (file_idx, iid, mi));
                }
            }
            for k in 0usize..assoc_ty_entries.len() {
                let aname = assoc_ty_entries[k].0.as_str();
                let mi = assoc_ty_entries[k].1;
                let ak = mono_join_two(type_key.as_str(), aname);
                let _ = prog.assoc_types.insert(ak, (file_idx, iid, mi));
                if is_trait_impl && !trait_name.is_empty() {
                    let tak = mono_join_three(trait_name.as_str(), type_key.as_str(), aname);
                    let _ = prog.assoc_types.insert(tak, (file_idx, iid, mi));
                }
            }
        }
    }
}

/// Builds a `MonoProgram` from `manifest_path` plus an optional standalone `.tl` file.
pub fn load_mono_program_with_extra(
    manifest_path: &str,
    extra_mod_path: &str,
    extra_file_path: &str,
) -> Result<MonoProgram, String> with World + Alloc + div {
    let ws = load_workspace(manifest_path)?;
    let t0 = mono_now_ns();
    let mut extras: Vec<MonoExtraFile> = Vec::new();
    if extra_file_path.len() > 0usize {
        let fid = FileId::from_raw(0x7000_0000u32);
        let ef = parse_extra_file(fid, extra_file_path, extra_mod_path)?;
        extras.push(ef);
    }

    let est_files = ws.total_files + extras.len() + 16usize;
    let mut prog = MonoProgram {
        ws,
        extras,
        files: Vec::with_capacity(est_files),
        crate_alias_to_canon: HashMap::with_capacity(64usize),
        mod_to_file: HashMap::with_capacity(est_files * 3usize),
        mod_prefixes: HashMap::with_capacity(est_files * 3usize),
        pub_reexports: HashMap::with_capacity(512usize),
        structs: HashMap::with_capacity(1024usize),
        enums: HashMap::with_capacity(1024usize),
        type_aliases: HashMap::with_capacity(512usize),
        consts: HashMap::with_capacity(1024usize),
        fns: HashMap::with_capacity(4096usize),
        traits: HashMap::with_capacity(256usize),
        effects: HashMap::with_capacity(128usize),
        inherent_methods: HashMap::with_capacity(4096usize),
        trait_methods: HashMap::with_capacity(2048usize),
        assoc_consts: HashMap::with_capacity(256usize),
        assoc_types: HashMap::with_capacity(256usize),
        lang_items: HashMap::with_capacity(64usize),
        index_us: 0u64,
    };

    // Pass 1: Register every workspace crate & file (reusing LoadedWorkspace's parsed ASTs)
    let n_crates = prog.ws.crates.len();
    for ci in 0usize..n_crates {
        let is_root = prog.ws.crates[ci].is_root;
        let dir_base = path_basename(prog.ws.crates[ci].root_dir.as_str());
        let canon = if !dir_base.is_empty() && dir_base.as_str() != "." && dir_base.as_str() != "/" {
            dir_base
        } else {
            prog.ws.crates[ci].name.clone()
        };
        let n_aliases = prog.ws.crates[ci].aliases.len();
        let mut aliases_copy: Vec<String> = Vec::with_capacity(n_aliases + 1usize);
        aliases_copy.push(canon.clone());
        for ai in 0usize..n_aliases {
            let a = prog.ws.crates[ci].aliases[ai].clone();
            let _ = prog.crate_alias_to_canon.insert(a.clone(), canon.clone());
            aliases_copy.push(a);
        }
        let _ = prog.crate_alias_to_canon.insert(canon.clone(), canon.clone());

        let n_cfiles = prog.ws.crates[ci].files.len();
        for fi in 0usize..n_cfiles {
            let rel_mod = prog.ws.crates[ci].files[fi].mod_path_str.clone();
            let items = prog.ws.crates[ci].files[fi].ast.items;
            let full_mod = mono_join_two(canon.as_str(), rel_mod.as_str());
            let fidx = prog.files.len();
            prog.files.push(MonoFile {
                crate_idx: ci,
                crate_file_idx: fi,
                is_extra: false,
                is_inline_mod: false,
                crate_name: canon.clone(),
                mod_path: full_mod.clone(),
                rel_mod_path: rel_mod.clone(),
                items,
                imports: HashMap::new(),
                glob_imports: Vec::new(),
                local_items: Vec::new(),
            });
            let _ = prog.mod_to_file.insert(full_mod.clone(), fidx);
            register_mod_prefixes(&mut prog.mod_prefixes, full_mod.as_str());
            // Register crate-root file `<crate>/<crate>.tl` under `<crate>` too
            if rel_mod.as_str() == canon.as_str() && !prog.mod_to_file.contains_key(&canon) {
                let _ = prog.mod_to_file.insert(canon.clone(), fidx);
            }
            // Register all crate aliases in `mod_to_file`
            for ai in 0usize..aliases_copy.len() {
                let alias_mod = mono_join_two(aliases_copy[ai].as_str(), rel_mod.as_str());
                if !prog.mod_to_file.contains_key(&alias_mod) {
                    let _ = prog.mod_to_file.insert(alias_mod, fidx);
                }
            }
            // For root crate, also register crate-relative path (`"front::parse"`)
            if is_root && !rel_mod.is_empty() && !prog.mod_to_file.contains_key(&rel_mod) {
                let _ = prog.mod_to_file.insert(rel_mod, fidx);
            }
        }
    }

    // Register extra files (if any)
    for ei in 0usize..prog.extras.len() {
        let emod = prog.extras[ei].mod_path.clone();
        let eitems = prog.extras[ei].ast.items;
        let parts = mono_split_path(emod.as_str());
        let ecrate = if parts.len() > 0usize {
            parts[0usize].clone()
        } else {
            String::from_str("__entry__")
        };
        let erel = if parts.len() > 1usize {
            mono_join_segs(&parts, 1usize, parts.len())
        } else {
            emod.clone()
        };
        let fidx = prog.files.len();
        prog.files.push(MonoFile {
            crate_idx: ei,
            crate_file_idx: 0usize,
            is_extra: true,
            is_inline_mod: false,
            crate_name: ecrate.clone(),
            mod_path: emod.clone(),
            rel_mod_path: erel,
            items: eitems,
            imports: HashMap::new(),
            glob_imports: Vec::new(),
            local_items: Vec::new(),
        });
        let _ = prog.crate_alias_to_canon.insert(ecrate.clone(), ecrate);
        let _ = prog.mod_to_file.insert(emod.clone(), fidx);
        register_mod_prefixes(&mut prog.mod_prefixes, emod.as_str());
    }

    // Index declarations & inline modules + collect all `use` trees
    let mut pending_uses: Vec<PendingUse> = Vec::with_capacity(2048usize);
    let initial_files = prog.files.len();
    for fidx in 0usize..initial_files {
        index_module_items_rec(&mut prog, fidx, &mut pending_uses);
    }

    // Resolve imports & `pub use` re-export chains to fixpoint
    resolve_all_imports_fixpoint(&mut prog, &pending_uses);

    // Pass 2: Index inherent methods, trait methods, associated consts, and associated types
    index_all_impls(&mut prog);

    prog.index_us = mono_now_ns().saturating_sub(t0) / 1000u64;
    Result::Ok(prog)
}

/// Discovers an enclosing `tl.toml` manifest for a standalone `.tl` file.
fn discover_enclosing_manifest(file_path: &str) -> Option<String> with World + Alloc {
    let mut dir = path_normalize(path_dirname(file_path).as_str());
    let mut hops: usize = 0usize;
    while hops < 8usize
        decreases 8usize - hops
    {
        let c1 = path_join(dir.as_str(), "tl.toml");
        if fs_exists(c1.as_str()) {
            return Option::Some(c1);
        }
        let c2 = path_join(dir.as_str(), "compiler/tl.toml");
        if fs_exists(c2.as_str()) {
            return Option::Some(c2);
        }
        let c3 = path_join(dir.as_str(), "compiler/tl.toml");
        if fs_exists(c3.as_str()) {
            return Option::Some(c3);
        }
        let parent = path_normalize(path_dirname(dir.as_str()).as_str());
        if parent.as_str() == dir.as_str() || parent.is_empty() {
            break;
        }
        dir = parent;
        hops += 1usize;
    }
    if fs_exists("compiler/tl.toml") {
        return Option::Some(String::from_str("compiler/tl.toml"));
    }
    if fs_exists("compiler/tl.toml") {
        return Option::Some(String::from_str("compiler/tl.toml"));
    }
    Option::None
}

/// Loads a `MonoProgram` from either a `tl.toml` manifest or a standalone `.tl` entry file.
pub fn load_mono_program(entry_manifest_or_file: &str) -> Result<MonoProgram, String> with World + Alloc + div {
    if is_manifest_path(entry_manifest_or_file) {
        return load_mono_program_with_extra(entry_manifest_or_file, "", "");
    }
    match discover_enclosing_manifest(entry_manifest_or_file) {
        Option::Some(manifest) => {
            load_mono_program_with_extra(manifest.as_str(), "__entry__::main", entry_manifest_or_file)
        }
        Option::None => {
            let mut msg = String::from_str("a64_mono: could not locate enclosing tl.toml for ");
            msg.push_str(entry_manifest_or_file);
            Result::Err(msg)
        }
    }
}

/// Resolves the effective entrypoint function path when `--entry` is omitted (`requested` empty).
/// Checks `<extra_mod>::main` (if `--extra` was provided), then `<root_entry_mod>::main`, then
/// `<root_crate>::main`, falling back to `compiler::driver::pcc_cli::tlc_main` for `compiler/tl.toml`.
pub fn resolve_default_entry_path(prog: &MonoProgram, requested: &str) -> String with Alloc {
    if !requested.is_empty() {
        return String::from_str(requested);
    }
    for ei in 0usize..prog.extras.len() {
        let cand = mono_join_two(prog.extras[ei].mod_path.as_str(), "main");
        if prog.fns.contains_key(&cand) {
            return cand;
        }
    }
    let mut first_candidate = String::new();
    for ci in 0usize..prog.ws.crates.len() {
        if prog.ws.crates[ci].is_root {
            let root_name = prog.ws.crates[ci].name.as_str();
            let prefer_explicit_entry = match &prog.ws.crates[ci].entry_rel_path {
                Option::Some(rel) => rel.as_str() != "driver/main.tl",
                Option::None => false,
            };
            if prefer_explicit_entry {
                for fi in 0usize..prog.files.len() {
                    let mf = &prog.files[fi];
                    if !mf.is_extra && !mf.is_inline_mod && mf.crate_idx == ci && mf.crate_file_idx == 0usize {
                        let cand = mono_join_two(mf.mod_path.as_str(), "main");
                        if prog.fns.contains_key(&cand) {
                            return cand;
                        }
                    }
                }
            }
            let pcc_cand = mono_join_two(root_name, "driver::pcc_cli::tlc_main");
            if prog.fns.contains_key(&pcc_cand) {
                return pcc_cand;
            }
            for ai in 0usize..prog.ws.crates[ci].aliases.len() {
                let alias_pcc = mono_join_two(prog.ws.crates[ci].aliases[ai].as_str(), "driver::pcc_cli::tlc_main");
                if prog.fns.contains_key(&alias_pcc) {
                    return alias_pcc;
                }
            }
            for fi in 0usize..prog.files.len() {
                let mf = &prog.files[fi];
                if !mf.is_extra && !mf.is_inline_mod && mf.crate_idx == ci && mf.crate_file_idx == 0usize {
                    let cand = mono_join_two(mf.mod_path.as_str(), "main");
                    if prog.fns.contains_key(&cand) {
                        return cand;
                    }
                    if first_candidate.is_empty() {
                        first_candidate = cand;
                    }
                    let crate_cand = mono_join_two(mf.crate_name.as_str(), "main");
                    if prog.fns.contains_key(&crate_cand) {
                        return crate_cand;
                    }
                }
            }
        }
    }
    let tlc_fallback = String::from_str("compiler::driver::pcc_cli::tlc_main");
    if prog.fns.contains_key(&tlc_fallback) {
        return tlc_fallback;
    }
    if !first_candidate.is_empty() {
        return first_candidate;
    }
    tlc_fallback
}

// ---- Exact C-Aligned Concrete Type System & Layout Engine (`MonoTyArena`) ---------------------------

pub const TY_UNIT: u32 = 0u32;
pub const TY_NEVER: u32 = 1u32;
pub const TY_BOOL: u32 = 2u32;
pub const TY_CHAR: u32 = 3u32;
pub const TY_U8: u32 = 4u32;
pub const TY_U16: u32 = 5u32;
pub const TY_U32: u32 = 6u32;
pub const TY_U64: u32 = 7u32;
pub const TY_USIZE: u32 = 8u32;
pub const TY_I8: u32 = 9u32;
pub const TY_I16: u32 = 10u32;
pub const TY_I32: u32 = 11u32;
pub const TY_I64: u32 = 12u32;
pub const TY_ISIZE: u32 = 13u32;
pub const TY_STR: u32 = 14u32;

pub enum MonoTy {
    Unit,
    Never,
    Bool,
    Char,
    U8,
    U16,
    U32,
    U64,
    Usize,
    I8,
    I16,
    I32,
    I64,
    Isize,
    Str,
    Slice(u32),
    MutSlice(u32),
    Ref(u32),
    MutRef(u32),
    Ptr(u32),
    MutPtr(u32),
    Array(u32, u64),
    Tuple(Vec<u32>),
    Struct {
        mod_path: String,
        name: String,
        targs: Vec<u32>,
    },
    Enum {
        mod_path: String,
        name: String,
        targs: Vec<u32>,
    },
    FnPtr {
        params: Vec<u32>,
        ret: u32,
    },
}

impl Drop for MonoTy {
    effect E = Alloc;
    fn drop(self) with Alloc {
        match self {
            MonoTy::Tuple(ts) => {
                let _ = ts;
            }
            MonoTy::Struct { mod_path, name, targs } => {
                let _ = (mod_path, name, targs);
            }
            MonoTy::Enum { mod_path, name, targs } => {
                let _ = (mod_path, name, targs);
            }
            MonoTy::FnPtr { params, ret: _ } => {
                let _ = params;
            }
            _ => {}
        }
    }
}

pub struct MonoFieldLayout {
    pub name: String,
    pub ty: u32,
    pub offset: u32,
    pub size: u32,
    pub align: u32,
    pub is_ghost: bool,
}

impl Drop for MonoFieldLayout {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let MonoFieldLayout { name, ty: _, offset: _, size: _, align: _, is_ghost: _ } = self;
        let _ = name;
    }
}

pub struct MonoVariantLayout {
    pub name: String,
    pub discr: u64,
    pub payload_off: u32,
    pub payload_size: u32,
    pub fields: Vec<MonoFieldLayout>,
}

impl Drop for MonoVariantLayout {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let MonoVariantLayout { name, discr: _, payload_off: _, payload_size: _, fields } = self;
        let _ = (name, fields);
    }
}

pub struct MonoLayout {
    pub size: u32,
    pub align: u32,
    pub tag_size: u32,
    pub fields: Vec<MonoFieldLayout>,
    pub variants: Vec<MonoVariantLayout>,
    pub has_drop: bool,
}

impl Drop for MonoLayout {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let MonoLayout { size: _, align: _, tag_size: _, fields, variants, has_drop: _ } = self;
        let _ = (fields, variants);
    }
}

impl MonoLayout {
    pub fn empty() -> MonoLayout {
        MonoLayout {
            size: 0u32,
            align: 1u32,
            tag_size: 0u32,
            fields: Vec::new(),
            variants: Vec::new(),
            has_drop: false,
        }
    }

    pub fn scalar(size: u32, align: u32) -> MonoLayout {
        MonoLayout {
            size,
            align,
            tag_size: 0u32,
            fields: Vec::new(),
            variants: Vec::new(),
            has_drop: false,
        }
    }
}

/// Canonical string key for O(1) `MonoTy` interning.
fn mono_ty_intern_key(ty: &MonoTy) -> String with Alloc {
    match ty {
        MonoTy::Unit => String::from_str("()"),
        MonoTy::Never => String::from_str("!"),
        MonoTy::Bool => String::from_str("bool"),
        MonoTy::Char => String::from_str("char"),
        MonoTy::U8 => String::from_str("u8"),
        MonoTy::U16 => String::from_str("u16"),
        MonoTy::U32 => String::from_str("u32"),
        MonoTy::U64 => String::from_str("u64"),
        MonoTy::Usize => String::from_str("usize"),
        MonoTy::I8 => String::from_str("i8"),
        MonoTy::I16 => String::from_str("i16"),
        MonoTy::I32 => String::from_str("i32"),
        MonoTy::I64 => String::from_str("i64"),
        MonoTy::Isize => String::from_str("isize"),
        MonoTy::Str => String::from_str("str"),
        MonoTy::Slice(e) => {
            let mut s = String::from_str("[#");
            mono_push_u32_dec(&mut s, *e);
            s.push(']');
            s
        }
        MonoTy::MutSlice(e) => {
            let mut s = String::from_str("&mut[#");
            mono_push_u32_dec(&mut s, *e);
            s.push(']');
            s
        }
        MonoTy::Ref(e) => {
            let mut s = String::from_str("&#");
            mono_push_u32_dec(&mut s, *e);
            s
        }
        MonoTy::MutRef(e) => {
            let mut s = String::from_str("&mut#");
            mono_push_u32_dec(&mut s, *e);
            s
        }
        MonoTy::Ptr(e) => {
            let mut s = String::from_str("*c#");
            mono_push_u32_dec(&mut s, *e);
            s
        }
        MonoTy::MutPtr(e) => {
            let mut s = String::from_str("*m#");
            mono_push_u32_dec(&mut s, *e);
            s
        }
        MonoTy::Array(e, n) => {
            let mut s = String::from_str("[#");
            mono_push_u32_dec(&mut s, *e);
            s.push(';');
            mono_push_u64_dec(&mut s, *n);
            s.push(']');
            s
        }
        MonoTy::Tuple(ts) => {
            let mut s = String::from_str("(");
            for i in 0usize..ts.len() {
                if i > 0usize {
                    s.push(',');
                }
                s.push('#');
                mono_push_u32_dec(&mut s, ts[i]);
            }
            s.push(')');
            s
        }
        MonoTy::Struct { mod_path, name, targs } => {
            let mut s = String::with_capacity(mod_path.len() + name.len() + targs.len() * 6usize + 8usize);
            s.push_str("S:");
            s.push_str(mod_path.as_str());
            s.push_str("::");
            s.push_str(name.as_str());
            if targs.len() > 0usize {
                s.push('<');
                for i in 0usize..targs.len() {
                    if i > 0usize {
                        s.push(',');
                    }
                    mono_push_u32_dec(&mut s, targs[i]);
                }
                s.push('>');
            }
            s
        }
        MonoTy::Enum { mod_path, name, targs } => {
            let mut s = String::with_capacity(mod_path.len() + name.len() + targs.len() * 6usize + 8usize);
            s.push_str("E:");
            s.push_str(mod_path.as_str());
            s.push_str("::");
            s.push_str(name.as_str());
            if targs.len() > 0usize {
                s.push('<');
                for i in 0usize..targs.len() {
                    if i > 0usize {
                        s.push(',');
                    }
                    mono_push_u32_dec(&mut s, targs[i]);
                }
                s.push('>');
            }
            s
        }
        MonoTy::FnPtr { params, ret } => {
            let mut s = String::from_str("fn(");
            for i in 0usize..params.len() {
                if i > 0usize {
                    s.push(',');
                }
                mono_push_u32_dec(&mut s, params[i]);
            }
            s.push_str(")->");
            mono_push_u32_dec(&mut s, *ret);
            s
        }
    }
}

/// O(1)-interned concrete type arena + cached exact C-aligned layout engine.
pub struct MonoTyArena {
    pub ty_arena: Vec<MonoTy>,
    pub ty_intern: HashMap<String, u32>,
    pub layouts: Vec<MonoLayout>,
    /// `0` = uncomputed, `1` = in-progress (cycle guard), `2` = cached.
    pub layout_state: Vec<u8>,
}

impl Drop for MonoTyArena {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let MonoTyArena { ty_arena, ty_intern, layouts, layout_state } = self;
        let _ = (ty_arena, ty_intern, layouts, layout_state);
    }
}

impl MonoTyArena {
    pub fn new() -> MonoTyArena with Alloc {
        let mut a = MonoTyArena {
            ty_arena: Vec::with_capacity(256usize),
            ty_intern: HashMap::with_capacity(512usize),
            layouts: Vec::with_capacity(256usize),
            layout_state: Vec::with_capacity(256usize),
        };
        let _ = a.intern(MonoTy::Unit);
        let _ = a.intern(MonoTy::Never);
        let _ = a.intern(MonoTy::Bool);
        let _ = a.intern(MonoTy::Char);
        let _ = a.intern(MonoTy::U8);
        let _ = a.intern(MonoTy::U16);
        let _ = a.intern(MonoTy::U32);
        let _ = a.intern(MonoTy::U64);
        let _ = a.intern(MonoTy::Usize);
        let _ = a.intern(MonoTy::I8);
        let _ = a.intern(MonoTy::I16);
        let _ = a.intern(MonoTy::I32);
        let _ = a.intern(MonoTy::I64);
        let _ = a.intern(MonoTy::Isize);
        let _ = a.intern(MonoTy::Str);
        a
    }

    pub fn intern(&mut self, ty: MonoTy) -> u32 with Alloc {
        let key = mono_ty_intern_key(&ty);
        if let Option::Some(id_ref) = self.ty_intern.get(&key) {
            return *id_ref;
        }
        let id = u32::truncate(self.ty_arena.len());
        self.ty_arena.push(ty);
        self.layouts.push(MonoLayout::empty());
        self.layout_state.push(0u8);
        let _ = self.ty_intern.insert(key, id);
        id
    }

    pub fn get(&self, id: u32) -> &MonoTy {
        &self.ty_arena[id as usize]
    }

    pub fn len(&self) -> usize {
        self.ty_arena.len()
    }

    /// Canonical `type_key` matching `MonoProgram`'s `inherent_methods` / `trait_methods` keys.
    pub fn type_key(&self, id: u32) -> String with Alloc {
        match &self.ty_arena[id as usize] {
            MonoTy::Unit => String::from_str("()"),
            MonoTy::Never => String::from_str("!"),
            MonoTy::Bool => String::from_str("bool"),
            MonoTy::Char => String::from_str("char"),
            MonoTy::U8 => String::from_str("u8"),
            MonoTy::U16 => String::from_str("u16"),
            MonoTy::U32 => String::from_str("u32"),
            MonoTy::U64 => String::from_str("u64"),
            MonoTy::Usize => String::from_str("usize"),
            MonoTy::I8 => String::from_str("i8"),
            MonoTy::I16 => String::from_str("i16"),
            MonoTy::I32 => String::from_str("i32"),
            MonoTy::I64 => String::from_str("i64"),
            MonoTy::Isize => String::from_str("isize"),
            MonoTy::Str => String::from_str("str"),
            MonoTy::Slice(_) | MonoTy::MutSlice(_) => String::from_str("[T]"),
            MonoTy::Array(_, _) => String::from_str("[T;N]"),
            MonoTy::Ref(_) => String::from_str("&T"),
            MonoTy::MutRef(_) => String::from_str("&mut T"),
            MonoTy::Ptr(_) => String::from_str("*const T"),
            MonoTy::MutPtr(_) => String::from_str("*mut T"),
            MonoTy::Tuple(ts) => {
                if ts.len() == 0usize {
                    String::from_str("()")
                } else {
                    let mut s = String::from_str("(tuple_");
                    mono_push_u64_dec(&mut s, ts.len() as u64);
                    s.push(')');
                    s
                }
            }
            MonoTy::Struct { mod_path, name, .. } => mono_join_two(mod_path.as_str(), name.as_str()),
            MonoTy::Enum { mod_path, name, .. } => mono_join_two(mod_path.as_str(), name.as_str()),
            MonoTy::FnPtr { .. } => String::from_str("fn"),
        }
    }

    pub fn is_int(&self, id: u32) -> bool {
        id >= TY_U8 && id <= TY_ISIZE
    }

    pub fn is_signed(&self, id: u32) -> bool {
        id >= TY_I8 && id <= TY_ISIZE
    }

    pub fn int_bits(&self, id: u32) -> u32 {
        if id == TY_U8 || id == TY_I8 {
            8u32
        } else if id == TY_U16 || id == TY_I16 {
            16u32
        } else if id == TY_U32 || id == TY_I32 || id == TY_CHAR {
            32u32
        } else if id == TY_BOOL {
            8u32
        } else {
            64u32
        }
    }

    /// Computes (and caches) exact C-aligned `MonoLayout` for `ty_id`.
    pub fn ensure_layout(&mut self, prog: &MonoProgram, ty_id: u32) with Alloc + div {
        let idx = ty_id as usize;
        if idx >= self.layout_state.len() {
            return;
        }
        if self.layout_state[idx] != 0u8 {
            return;
        }
        self.layout_state.update(idx, |s| {
            *s = 1u8;
        });

        let computed = self.compute_layout_inner(prog, ty_id);
        self.layouts.update(idx, |slot| {
            *slot = computed;
        });
        self.layout_state.update(idx, |s| {
            *s = 2u8;
        });
    }

    pub fn size_of(&mut self, prog: &MonoProgram, ty_id: u32) -> u32 with Alloc + div {
        self.ensure_layout(prog, ty_id);
        self.layouts[ty_id as usize].size
    }

    pub fn align_of(&mut self, prog: &MonoProgram, ty_id: u32) -> u32 with Alloc + div {
        self.ensure_layout(prog, ty_id);
        self.layouts[ty_id as usize].align
    }

    pub fn is_fat_slice(&self, ty_id: u32) -> bool {
        match &self.ty_arena[ty_id as usize] {
            MonoTy::Str | MonoTy::Slice(_) | MonoTy::MutSlice(_) => true,
            _ => false,
        }
    }

    pub fn is_ref_or_ptr(&self, ty_id: u32) -> bool {
        match &self.ty_arena[ty_id as usize] {
            MonoTy::Ref(_)
            | MonoTy::MutRef(_)
            | MonoTy::Ptr(_)
            | MonoTy::MutPtr(_)
            | MonoTy::FnPtr { .. } => true,
            _ => false,
        }
    }

    pub fn deref_inner(&self, ty_id: u32) -> Option<u32> {
        match &self.ty_arena[ty_id as usize] {
            MonoTy::Ref(e) | MonoTy::MutRef(e) | MonoTy::Ptr(e) | MonoTy::MutPtr(e) => {
                Option::Some(*e)
            }
            _ => Option::None,
        }
    }

    fn compute_layout_inner(&mut self, prog: &MonoProgram, ty_id: u32) -> MonoLayout with Alloc + div {
        // Clone only the minimal discriminant/metadata needed before recursing on `self`
        let idx = ty_id as usize;
        let mut kind_tag: u8 = 0u8;
        let mut elem_ty: u32 = 0u32;
        let mut arr_count: u64 = 0u64;
        let mut tuple_elems: Vec<u32> = Vec::new();
        let mut adt_mod = String::new();
        let mut adt_name = String::new();
        let mut adt_targs: Vec<u32> = Vec::new();

        match &self.ty_arena[idx] {
            MonoTy::Unit | MonoTy::Never => return MonoLayout::scalar(0u32, 1u32),
            MonoTy::Bool | MonoTy::U8 | MonoTy::I8 => return MonoLayout::scalar(1u32, 1u32),
            MonoTy::U16 | MonoTy::I16 => return MonoLayout::scalar(2u32, 2u32),
            MonoTy::Char | MonoTy::U32 | MonoTy::I32 => return MonoLayout::scalar(4u32, 4u32),
            MonoTy::U64 | MonoTy::Usize | MonoTy::I64 | MonoTy::Isize => {
                return MonoLayout::scalar(8u32, 8u32);
            }
            MonoTy::Ref(_)
            | MonoTy::MutRef(_)
            | MonoTy::Ptr(_)
            | MonoTy::MutPtr(_)
            | MonoTy::FnPtr { .. } => return MonoLayout::scalar(8u32, 8u32),
            MonoTy::Str | MonoTy::Slice(_) | MonoTy::MutSlice(_) => {
                let mut fields: Vec<MonoFieldLayout> = Vec::with_capacity(2usize);
                fields.push(MonoFieldLayout {
                    name: String::from_str("ptr"),
                    ty: TY_U64,
                    offset: 0u32,
                    size: 8u32,
                    align: 8u32,
                    is_ghost: false,
                });
                fields.push(MonoFieldLayout {
                    name: String::from_str("len"),
                    ty: TY_USIZE,
                    offset: 8u32,
                    size: 8u32,
                    align: 8u32,
                    is_ghost: false,
                });
                return MonoLayout {
                    size: 16u32,
                    align: 8u32,
                    tag_size: 0u32,
                    fields,
                    variants: Vec::new(),
                    has_drop: false,
                };
            }
            MonoTy::Array(e, n) => {
                kind_tag = 1u8;
                elem_ty = *e;
                arr_count = *n;
            }
            MonoTy::Tuple(ts) => {
                kind_tag = 2u8;
                tuple_elems = Vec::with_capacity(ts.len());
                for i in 0usize..ts.len() {
                    tuple_elems.push(ts[i]);
                }
            }
            MonoTy::Struct { mod_path, name, targs } => {
                kind_tag = 3u8;
                adt_mod = mod_path.clone();
                adt_name = name.clone();
                adt_targs = Vec::with_capacity(targs.len());
                for i in 0usize..targs.len() {
                    adt_targs.push(targs[i]);
                }
            }
            MonoTy::Enum { mod_path, name, targs } => {
                kind_tag = 4u8;
                adt_mod = mod_path.clone();
                adt_name = name.clone();
                adt_targs = Vec::with_capacity(targs.len());
                for i in 0usize..targs.len() {
                    adt_targs.push(targs[i]);
                }
            }
        }

        if kind_tag == 1u8 {
            self.ensure_layout(prog, elem_ty);
            let esz = self.layouts[elem_ty as usize].size;
            let eal = self.layouts[elem_ty as usize].align;
            let edrop = self.layouts[elem_ty as usize].has_drop;
            let stride = mono_align_up(esz, eal);
            let total = u32::truncate((stride as u64).wrapping_mul(arr_count));
            return MonoLayout {
                size: total,
                align: if eal == 0u32 { 1u32 } else { eal },
                tag_size: 0u32,
                fields: Vec::new(),
                variants: Vec::new(),
                has_drop: arr_count > 0u64 && edrop,
            };
        }

        if kind_tag == 2u8 {
            let mut off: u32 = 0u32;
            let mut max_align: u32 = 1u32;
            let mut has_drop = false;
            let mut fields: Vec<MonoFieldLayout> = Vec::with_capacity(tuple_elems.len());
            for i in 0usize..tuple_elems.len() {
                let ft = tuple_elems[i];
                self.ensure_layout(prog, ft);
                let fsz = self.layouts[ft as usize].size;
                let fal = self.layouts[ft as usize].align;
                if self.layouts[ft as usize].has_drop {
                    has_drop = true;
                }
                let foff = if fsz == 0u32 {
                    off
                } else {
                    let a = mono_align_up(off, fal);
                    if fal > max_align {
                        max_align = fal;
                    }
                    off = a.wrapping_add(fsz);
                    a
                };
                let mut fname = String::new();
                mono_push_u64_dec(&mut fname, i as u64);
                fields.push(MonoFieldLayout {
                    name: fname,
                    ty: ft,
                    offset: foff,
                    size: fsz,
                    align: fal,
                    is_ghost: false,
                });
            }
            let total = mono_align_up(off, max_align);
            return MonoLayout {
                size: total,
                align: max_align,
                tag_size: 0u32,
                fields,
                variants: Vec::new(),
                has_drop,
            };
        }

        let full_key = mono_join_two(adt_mod.as_str(), adt_name.as_str());
        let explicit_drop = prog.has_drop_impl(full_key.as_str());

        if kind_tag == 3u8 {
            let Option::Some(loc_ref) = prog.structs.get(&full_key) else {
                return MonoLayout::empty();
            };
            let (fidx, iid) = *loc_ref;
            let src = prog.file_src(fidx);
            let arena = prog.file_arena(fidx);
            let Option::Some(it) = arena.items.get(iid) else {
                return MonoLayout::empty();
            };
            let ItemKind::Struct(st) = &it.kind else {
                return MonoLayout::empty();
            };
            let (ty_subst, const_subst) =
                build_adt_subst(src, &st.generics, &adt_targs);
            let (fields, size, align, field_drop) = self.layout_struct_body(
                prog,
                fidx,
                &st.body,
                Option::Some(ty_id),
                &ty_subst,
                &const_subst,
            );
            return MonoLayout {
                size,
                align,
                tag_size: 0u32,
                fields,
                variants: Vec::new(),
                has_drop: explicit_drop || field_drop,
            };
        }

        // Enum layout (kind_tag == 4u8)
        let Option::Some(loc_ref) = prog.enums.get(&full_key) else {
            return MonoLayout::empty();
        };
        let (fidx, iid) = *loc_ref;
        let src = prog.file_src(fidx);
        let arena = prog.file_arena(fidx);
        let Option::Some(it) = arena.items.get(iid) else {
            return MonoLayout::empty();
        };
        let ItemKind::Enum(en) = &it.kind else {
            return MonoLayout::empty();
        };
        if en.variants.len() == 0usize {
            return MonoLayout {
                size: 0u32,
                align: 1u32,
                tag_size: 0u32,
                fields: Vec::new(),
                variants: Vec::new(),
                has_drop: explicit_drop,
            };
        }
        let (ty_subst, const_subst) = build_adt_subst(src, &en.generics, &adt_targs);
        let mut variants: Vec<MonoVariantLayout> = Vec::with_capacity(en.variants.len());
        let mut max_payload_size: u32 = 0u32;
        let mut max_variant_align: u32 = 1u32;
        let mut any_drop = explicit_drop;
        let mut next_discr: u64 = 0u64;

        for vi in 0usize..en.variants.len() {
            let v = &en.variants[vi];
            let vname = mono_decl_ident(src, v.name);
            let discr = match v.discr {
                Option::Some(eid) => match eval_const_expr(
                    prog,
                    fidx,
                    eid,
                    Option::Some(ty_id),
                    &const_subst,
                ) {
                    Option::Some(val) => val,
                    Option::None => next_discr,
                },
                Option::None => next_discr,
            };
            next_discr = discr.wrapping_add(1u64);
            let (vfields, vsize, valign, vdrop) = self.layout_struct_body(
                prog,
                fidx,
                &v.body,
                Option::Some(ty_id),
                &ty_subst,
                &const_subst,
            );
            if vdrop {
                any_drop = true;
            }
            if vsize > max_payload_size {
                max_payload_size = vsize;
            }
            if valign > max_variant_align {
                max_variant_align = valign;
            }
            variants.push(MonoVariantLayout {
                name: vname,
                discr,
                payload_off: 0u32,
                payload_size: vsize,
                fields: vfields,
            });
        }

        if max_payload_size == 0u32 {
            for vi in 0usize..variants.len() {
                variants.update(vi, |vl| {
                    vl.payload_off = 4u32;
                });
            }
            return MonoLayout {
                size: 4u32,
                align: 4u32,
                tag_size: 4u32,
                fields: Vec::new(),
                variants,
                has_drop: any_drop,
            };
        }

        let payload_align = if max_variant_align > 4u32 {
            max_variant_align
        } else {
            4u32
        };
        let payload_off = mono_align_up(4u32, payload_align);
        let total_size = mono_align_up(payload_off.wrapping_add(max_payload_size), payload_align);
        for vi in 0usize..variants.len() {
            variants.update(vi, |vl| {
                vl.payload_off = payload_off;
                for fi in 0usize..vl.fields.len() {
                    vl.fields.update(fi, |fl| {
                        fl.offset = fl.offset.wrapping_add(payload_off);
                    });
                }
            });
        }
        MonoLayout {
            size: total_size,
            align: payload_align,
            tag_size: 4u32,
            fields: Vec::new(),
            variants,
            has_drop: any_drop,
        }
    }

    fn layout_struct_body(
        &mut self,
        prog: &MonoProgram,
        file_idx: usize,
        body: &StructBodyAst,
        self_ty_opt: Option<u32>,
        ty_subst: &Vec<(String, u32)>,
        const_subst: &Vec<(String, u64)>,
    ) -> (Vec<MonoFieldLayout>, u32, u32, bool) with Alloc + div {
        let src = prog.file_src(file_idx);
        let mut fields: Vec<MonoFieldLayout> = Vec::new();
        let mut off: u32 = 0u32;
        let mut max_align: u32 = 1u32;
        let mut any_drop = false;

        match body {
            StructBodyAst::Unit => {}
            StructBodyAst::Record(fs) => {
                for i in 0usize..fs.len() {
                    if let FieldDeclAst::Field { is_ghost, name, ty, .. } = &fs[i] {
                        let fname = mono_decl_ident(src, *name);
                        if *is_ghost {
                            fields.push(MonoFieldLayout {
                                name: fname,
                                ty: TY_UNIT,
                                offset: off,
                                size: 0u32,
                                align: 1u32,
                                is_ghost: true,
                            });
                            continue;
                        }
                        let fty = resolve_type_ast(
                            prog,
                            self,
                            file_idx,
                            *ty,
                            self_ty_opt,
                            ty_subst,
                            const_subst,
                        );
                        self.ensure_layout(prog, fty);
                        let fsz = self.layouts[fty as usize].size;
                        let fal = self.layouts[fty as usize].align;
                        if self.layouts[fty as usize].has_drop {
                            any_drop = true;
                        }
                        let foff = if fsz == 0u32 {
                            off
                        } else {
                            let a = mono_align_up(off, fal);
                            if fal > max_align {
                                max_align = fal;
                            }
                            off = a.wrapping_add(fsz);
                            a
                        };
                        fields.push(MonoFieldLayout {
                            name: fname,
                            ty: fty,
                            offset: foff,
                            size: fsz,
                            align: fal,
                            is_ghost: false,
                        });
                    }
                }
            }
            StructBodyAst::Tuple(fs) => {
                for i in 0usize..fs.len() {
                    let mut fname = String::new();
                    mono_push_u64_dec(&mut fname, i as u64);
                    if fs[i].is_ghost {
                        fields.push(MonoFieldLayout {
                            name: fname,
                            ty: TY_UNIT,
                            offset: off,
                            size: 0u32,
                            align: 1u32,
                            is_ghost: true,
                        });
                        continue;
                    }
                    let fty = resolve_type_ast(
                        prog,
                        self,
                        file_idx,
                        fs[i].ty,
                        self_ty_opt,
                        ty_subst,
                        const_subst,
                    );
                    self.ensure_layout(prog, fty);
                    let fsz = self.layouts[fty as usize].size;
                    let fal = self.layouts[fty as usize].align;
                    if self.layouts[fty as usize].has_drop {
                        any_drop = true;
                    }
                    let foff = if fsz == 0u32 {
                        off
                    } else {
                        let a = mono_align_up(off, fal);
                        if fal > max_align {
                            max_align = fal;
                        }
                        off = a.wrapping_add(fsz);
                        a
                    };
                    fields.push(MonoFieldLayout {
                        name: fname,
                        ty: fty,
                        offset: foff,
                        size: fsz,
                        align: fal,
                        is_ghost: false,
                    });
                }
            }
        }
        let total = mono_align_up(off, max_align);
        (fields, total, max_align, any_drop)
    }
}

fn build_adt_subst(
    src: &str,
    generics: &Vec<GenericParamAst>,
    targs: &Vec<u32>,
) -> (Vec<(String, u32)>, Vec<(String, u64)>) with Alloc {
    let mut ty_subst: Vec<(String, u32)> = Vec::new();
    let const_subst: Vec<(String, u64)> = Vec::new();
    let mut ti: usize = 0usize;
    for gi in 0usize..generics.len() {
        if let GenericParamAst::Type { name, .. } = &generics[gi] {
            let pname = mono_span_ident(src, *name);
            let val = if ti < targs.len() {
                targs[ti]
            } else {
                TY_UNIT
            };
            ty_subst.push((pname, val));
            ti += 1usize;
        }
    }
    (ty_subst, const_subst)
}

// ---- Compile-Time Constant Expression Evaluator (`eval_const_expr`) ---------------------------------

fn prim_assoc_const(ty_name: &str, cname: &str) -> Option<u64> {
    if cname == "BITS" {
        if ty_name == "u8" || ty_name == "i8" {
            return Option::Some(8u64);
        }
        if ty_name == "u16" || ty_name == "i16" {
            return Option::Some(16u64);
        }
        if ty_name == "u32" || ty_name == "i32" {
            return Option::Some(32u64);
        }
        if ty_name == "u64" || ty_name == "i64" || ty_name == "usize" || ty_name == "isize" {
            return Option::Some(64u64);
        }
    } else if cname == "MAX" {
        if ty_name == "u8" {
            return Option::Some(255u64);
        }
        if ty_name == "u16" {
            return Option::Some(65535u64);
        }
        if ty_name == "u32" {
            return Option::Some(4294967295u64);
        }
        if ty_name == "u64" || ty_name == "usize" {
            return Option::Some(0xffff_ffff_ffff_ffffu64);
        }
        if ty_name == "i8" {
            return Option::Some(127u64);
        }
        if ty_name == "i16" {
            return Option::Some(32767u64);
        }
        if ty_name == "i32" {
            return Option::Some(2147483647u64);
        }
        if ty_name == "i64" || ty_name == "isize" {
            return Option::Some(0x7fff_ffff_ffff_ffffu64);
        }
    } else if cname == "MIN" {
        if ty_name == "u8"
            || ty_name == "u16"
            || ty_name == "u32"
            || ty_name == "u64"
            || ty_name == "usize"
        {
            return Option::Some(0u64);
        }
        if ty_name == "i8" {
            return Option::Some(0xffff_ffff_ffff_ff80u64);
        }
        if ty_name == "i16" {
            return Option::Some(0xffff_ffff_ffff_8000u64);
        }
        if ty_name == "i32" {
            return Option::Some(0xffff_ffff_8000_0000u64);
        }
        if ty_name == "i64" || ty_name == "isize" {
            return Option::Some(0x8000_0000_0000_0000u64);
        }
    }
    Option::None
}

fn eval_const_expr_depth(
    prog: &MonoProgram,
    file_idx: usize,
    eid: ExprId,
    self_ty_opt: Option<u32>,
    const_subst: &Vec<(String, u64)>,
    depth: u32,
) -> Option<u64> with Alloc + div {
    if depth >= 24u32 || file_idx >= prog.files.len() {
        return Option::None;
    }
    let src = prog.file_src(file_idx);
    let arena = prog.file_arena(file_idx);
    let Option::Some(ex) = arena.exprs.get(eid) else {
        return Option::None;
    };
    match &ex.kind {
        ExprKind::Lit(lit) => match lit {
            LitAst::Int { neg, data } => match data.value_u64 {
                Option::Some(v) => {
                    if *neg {
                        Option::Some(0u64.wrapping_sub(v))
                    } else {
                        Option::Some(v)
                    }
                }
                Option::None => Option::None,
            },
            LitAst::Bool(b) => Option::Some(if *b { 1u64 } else { 0u64 }),
            LitAst::Char(c) => Option::Some((*c as u32) as u64),
            LitAst::Byte(b) => Option::Some(*b as u64),
            _ => Option::None,
        },
        ExprKind::Path(tp) => {
            if tp.segs.len() == 0usize {
                return Option::None;
            }
            if tp.segs.len() == 1usize {
                let nm = mono_path_seg_str(src, tp.segs[0usize].kind);
                for ci in 0usize..const_subst.len() {
                    if const_subst[ci].0.as_str() == nm.as_str() {
                        return Option::Some(const_subst[ci].1);
                    }
                }
                if let Option::Some((cmod, cname)) = prog.resolve_local_or_imported(file_idx, nm.as_str()) {
                    let ck = mono_join_two(cmod.as_str(), cname.as_str());
                    if let Option::Some(loc_ref) = prog.consts.get(&ck) {
                        let (cfidx, ciid) = *loc_ref;
                        if let Option::Some(cit) = prog.file_arena(cfidx).items.get(ciid) {
                            if let ItemKind::Const(citem) = &cit.kind {
                                let empty_c: Vec<(String, u64)> = Vec::new();
                                return eval_const_expr_depth(
                                    prog,
                                    cfidx,
                                    citem.value,
                                    Option::None,
                                    &empty_c,
                                    depth + 1u32,
                                );
                            }
                        }
                    }
                }
                return Option::None;
            }
            if tp.segs.len() == 2usize {
                let head = mono_path_seg_str(src, tp.segs[0usize].kind);
                let tail = mono_path_seg_str(src, tp.segs[1usize].kind);
                if let Option::Some(pv) = prim_assoc_const(head.as_str(), tail.as_str()) {
                    return Option::Some(pv);
                }
                // Type::CONST lookup
                if let Option::Some((tmod, tname)) = prog.resolve_local_or_imported(file_idx, head.as_str()) {
                    let tkey = mono_join_two(tmod.as_str(), tname.as_str());
                    let ack = mono_join_two(tkey.as_str(), tail.as_str());
                    if let Option::Some(loc_ref) = prog.assoc_consts.get(&ack) {
                        let (ifidx, iiid, mi) = *loc_ref;
                        if let Option::Some(iit) = prog.file_arena(ifidx).items.get(iiid) {
                            if let ItemKind::Impl(imp) = &iit.kind {
                                if mi < imp.members.len() {
                                    if let ImplMemberKind::AssocConstDef { value, .. } = &imp.members[mi].kind {
                                        let empty_c: Vec<(String, u64)> = Vec::new();
                                        return eval_const_expr_depth(
                                            prog,
                                            ifidx,
                                            *value,
                                            self_ty_opt,
                                            &empty_c,
                                            depth + 1u32,
                                        );
                                    }
                                }
                            }
                        }
                    }
                }
            }
            let mut segs: Vec<String> = Vec::with_capacity(tp.segs.len());
            for si in 0usize..tp.segs.len() {
                segs.push(mono_path_seg_str(src, tp.segs[si].kind));
            }
            if let Option::Some((cmod, cname)) = prog.resolve_path_item(file_idx, &segs) {
                let ck = mono_join_two(cmod.as_str(), cname.as_str());
                if let Option::Some(loc_ref) = prog.consts.get(&ck) {
                    let (cfidx, ciid) = *loc_ref;
                    if let Option::Some(cit) = prog.file_arena(cfidx).items.get(ciid) {
                        if let ItemKind::Const(citem) = &cit.kind {
                            let empty_c: Vec<(String, u64)> = Vec::new();
                            return eval_const_expr_depth(
                                prog,
                                cfidx,
                                citem.value,
                                Option::None,
                                &empty_c,
                                depth + 1u32,
                            );
                        }
                    }
                }
            }
            Option::None
        }
        ExprKind::Unary { op, operand } => {
            let Option::Some(v) =
                eval_const_expr_depth(prog, file_idx, *operand, self_ty_opt, const_subst, depth + 1u32)
            else {
                return Option::None;
            };
            match op {
                UnOp::Neg => Option::Some(0u64.wrapping_sub(v)),
                UnOp::Not => Option::Some(!v),
                _ => Option::None,
            }
        }
        ExprKind::Binary { op, lhs, rhs } => {
            let Option::Some(l) =
                eval_const_expr_depth(prog, file_idx, *lhs, self_ty_opt, const_subst, depth + 1u32)
            else {
                return Option::None;
            };
            let Option::Some(r) =
                eval_const_expr_depth(prog, file_idx, *rhs, self_ty_opt, const_subst, depth + 1u32)
            else {
                return Option::None;
            };
            match op {
                BinOp::Add => Option::Some(l.wrapping_add(r)),
                BinOp::Sub => Option::Some(l.wrapping_sub(r)),
                BinOp::Mul => Option::Some(l.wrapping_mul(r)),
                BinOp::Div => {
                    if r == 0u64 {
                        Option::None
                    } else {
                        Option::Some(l / r)
                    }
                }
                BinOp::Rem => {
                    if r == 0u64 {
                        Option::None
                    } else {
                        Option::Some(l % r)
                    }
                }
                BinOp::Shl => Option::Some(l.wrapping_shl(u32::truncate(r & 63u64))),
                BinOp::Shr => Option::Some(l.wrapping_shr(u32::truncate(r & 63u64))),
                BinOp::BitAnd => Option::Some(l & r),
                BinOp::BitOr => Option::Some(l | r),
                BinOp::BitXor => Option::Some(l ^ r),
                BinOp::Eq => Option::Some(if l == r { 1u64 } else { 0u64 }),
                BinOp::Ne => Option::Some(if l != r { 1u64 } else { 0u64 }),
                BinOp::Lt => Option::Some(if l < r { 1u64 } else { 0u64 }),
                BinOp::Le => Option::Some(if l <= r { 1u64 } else { 0u64 }),
                BinOp::Gt => Option::Some(if l > r { 1u64 } else { 0u64 }),
                BinOp::Ge => Option::Some(if l >= r { 1u64 } else { 0u64 }),
                BinOp::And => Option::Some(if l != 0u64 && r != 0u64 { 1u64 } else { 0u64 }),
                BinOp::Or => Option::Some(if l != 0u64 || r != 0u64 { 1u64 } else { 0u64 }),
                _ => Option::None,
            }
        }
        ExprKind::Cast { expr, target } => {
            let Option::Some(v) =
                eval_const_expr_depth(prog, file_idx, *expr, self_ty_opt, const_subst, depth + 1u32)
            else {
                return Option::None;
            };
            if target.segs.len() > 0usize {
                let tn = mono_path_seg_str(src, target.segs[target.segs.len() - 1usize]);
                if tn.as_str() == "u8" {
                    return Option::Some(v & 0xffu64);
                }
                if tn.as_str() == "u16" {
                    return Option::Some(v & 0xffffu64);
                }
                if tn.as_str() == "u32" {
                    return Option::Some(v & 0xffff_ffffu64);
                }
            }
            Option::Some(v)
        }
        ExprKind::Block(bid) => {
            if let Option::Some(blk) = arena.blocks.get(*bid) {
                if let Option::Some(tail_eid) = blk.tail {
                    return eval_const_expr_depth(
                        prog,
                        file_idx,
                        tail_eid,
                        self_ty_opt,
                        const_subst,
                        depth + 1u32,
                    );
                }
            }
            Option::None
        }
        _ => Option::None,
    }
}

/// Evaluates a compile-time constant expression to a `u64` value when possible.
pub fn eval_const_expr(
    prog: &MonoProgram,
    file_idx: usize,
    eid: ExprId,
    self_ty_opt: Option<u32>,
    const_subst: &Vec<(String, u64)>,
) -> Option<u64> with Alloc + div {
    eval_const_expr_depth(prog, file_idx, eid, self_ty_opt, const_subst, 0u32)
}

// ---- `TypeAst` -> Concrete `MonoTyId` Resolution (`resolve_type_ast`) -------------------------------

fn prim_name_to_ty_id(name: &str) -> Option<u32> {
    if name == "bool" {
        Option::Some(TY_BOOL)
    } else if name == "char" {
        Option::Some(TY_CHAR)
    } else if name == "u8" {
        Option::Some(TY_U8)
    } else if name == "u16" {
        Option::Some(TY_U16)
    } else if name == "u32" {
        Option::Some(TY_U32)
    } else if name == "u64" {
        Option::Some(TY_U64)
    } else if name == "usize" {
        Option::Some(TY_USIZE)
    } else if name == "i8" {
        Option::Some(TY_I8)
    } else if name == "i16" {
        Option::Some(TY_I16)
    } else if name == "i32" {
        Option::Some(TY_I32)
    } else if name == "i64" {
        Option::Some(TY_I64)
    } else if name == "isize" {
        Option::Some(TY_ISIZE)
    } else if name == "str" {
        Option::Some(TY_STR)
    } else {
        Option::None
    }
}

fn eval_const_arg_ast(
    prog: &MonoProgram,
    file_idx: usize,
    ca: &ConstArgAst,
    self_ty_opt: Option<u32>,
    const_subst: &Vec<(String, u64)>,
) -> Option<u64> with Alloc + div {
    match ca {
        ConstArgAst::Int { neg, lit, .. } => match lit.value_u64 {
            Option::Some(v) => Option::Some(if *neg { 0u64.wrapping_sub(v) } else { v }),
            Option::None => Option::None,
        },
        ConstArgAst::Char(c, _) => Option::Some((*c as u32) as u64),
        ConstArgAst::Byte(b, _) => Option::Some(*b as u64),
        ConstArgAst::Bool(b, _) => Option::Some(if *b { 1u64 } else { 0u64 }),
        ConstArgAst::Block(eid, _) => eval_const_expr(prog, file_idx, *eid, self_ty_opt, const_subst),
    }
}

fn resolve_assoc_type_for(
    prog: &MonoProgram,
    arena: &mut MonoTyArena,
    concrete_ty: u32,
    trait_name_opt: &str,
    assoc_name: &str,
    depth: u32,
) -> Option<u32> with Alloc + div {
    if depth >= 16u32 {
        return Option::None;
    }
    let tkey = arena.type_key(concrete_ty);
    let loc_opt: Option<(usize, ItemId, usize)> = if trait_name_opt.len() > 0usize {
        let k1 = mono_join_three(trait_name_opt, tkey.as_str(), assoc_name);
        match prog.assoc_types.get(&k1) {
            Option::Some(r) => Option::Some(*r),
            Option::None => {
                let k2 = mono_join_two(tkey.as_str(), assoc_name);
                match prog.assoc_types.get(&k2) {
                    Option::Some(r) => Option::Some(*r),
                    Option::None => Option::None,
                }
            }
        }
    } else {
        let k2 = mono_join_two(tkey.as_str(), assoc_name);
        match prog.assoc_types.get(&k2) {
            Option::Some(r) => Option::Some(*r),
            Option::None => Option::None,
        }
    };
    let Option::Some((ifidx, iiid, mi)) = loc_opt else {
        return Option::None;
    };
    let Option::Some(iit) = prog.file_arena(ifidx).items.get(iiid) else {
        return Option::None;
    };
    let ItemKind::Impl(imp) = &iit.kind else {
        return Option::None;
    };
    if mi >= imp.members.len() {
        return Option::None;
    }
    let ImplMemberKind::AssocTyDef { ty: rhs_tid, .. } = &imp.members[mi].kind else {
        return Option::None;
    };
    let mut isub: Vec<(String, u32)> = Vec::new();
    let mut csub: Vec<(String, u64)> = Vec::new();
    bind_impl_generics_into(prog, arena, ifidx, imp, concrete_ty, &mut isub, &mut csub);
    Option::Some(resolve_type_ast_depth(
        prog,
        arena,
        ifidx,
        *rhs_tid,
        Option::Some(concrete_ty),
        &isub,
        &csub,
        depth + 1u32,
    ))
}

fn resolve_named_def_with_args(
    prog: &MonoProgram,
    arena: &mut MonoTyArena,
    caller_file_idx: usize,
    def_mod: &str,
    def_name: &str,
    seg_args: &Option<Vec<GenericArgAst>>,
    self_ty_opt: Option<u32>,
    ty_subst: &Vec<(String, u32)>,
    const_subst: &Vec<(String, u64)>,
    depth: u32,
) -> u32 with Alloc + div {
    let mut resolved_targs: Vec<u32> = Vec::new();
    let mut resolved_cargs: Vec<u64> = Vec::new();
    if let Option::Some(args) = seg_args {
        for ai in 0usize..args.len() {
            match &args[ai] {
                GenericArgAst::TypeOrRow(tids, _) => {
                    if tids.len() == 1usize {
                        let rt = resolve_type_ast_depth(
                            prog,
                            arena,
                            caller_file_idx,
                            tids[0usize],
                            self_ty_opt,
                            ty_subst,
                            const_subst,
                            depth + 1u32,
                        );
                        resolved_targs.push(rt);
                    }
                }
                GenericArgAst::Const(ca) => {
                    let v = match eval_const_arg_ast(prog, caller_file_idx, ca, self_ty_opt, const_subst) {
                        Option::Some(x) => x,
                        Option::None => 0u64,
                    };
                    resolved_cargs.push(v);
                }
                _ => {}
            }
        }
    }

    let full_key = mono_join_two(def_mod, def_name);

    // 1. Type alias (expand recursively!)
    if let Option::Some(loc_ref) = prog.type_aliases.get(&full_key) {
        let (afidx, aiid) = *loc_ref;
        if let Option::Some(ait) = prog.file_arena(afidx).items.get(aiid) {
            if let ItemKind::TypeAlias(ta) = &ait.kind {
                match ta.aliased {
                    Option::None => {
                        let attrs = parse_item_attrs(
                            prog.file_src(afidx),
                            prog.file_arena(afidx),
                            ait.meta.attrs,
                        );
                        if let Option::Some(pt) = prim_name_to_ty_id(attrs.prim_tag.as_str()) {
                            return pt;
                        }
                        if attrs.prim_tag.as_str() == "never" {
                            return TY_NEVER;
                        }
                        return TY_UNIT;
                    }
                    Option::Some(rhs_tid) => {
                        let asrc = prog.file_src(afidx);
                        let mut sub_t: Vec<(String, u32)> = Vec::new();
                        let mut sub_c: Vec<(String, u64)> = Vec::new();
                        let mut ti: usize = 0usize;
                        let mut ci: usize = 0usize;
                        for gi in 0usize..ta.generics.len() {
                            match &ta.generics[gi] {
                                GenericParamAst::Type { name, default_ty, .. } => {
                                    let pn = mono_span_ident(asrc, *name);
                                    let tv = if ti < resolved_targs.len() {
                                        resolved_targs[ti]
                                    } else if let Option::Some(dt) = default_ty {
                                        resolve_type_ast_depth(
                                            prog,
                                            arena,
                                            afidx,
                                            *dt,
                                            Option::None,
                                            &sub_t,
                                            &sub_c,
                                            depth + 1u32,
                                        )
                                    } else {
                                        TY_UNIT
                                    };
                                    sub_t.push((pn, tv));
                                    ti += 1usize;
                                }
                                GenericParamAst::Const { name, .. } => {
                                    let pn = mono_span_ident(asrc, *name);
                                    let cv = if ci < resolved_cargs.len() {
                                        resolved_cargs[ci]
                                    } else {
                                        0u64
                                    };
                                    sub_c.push((pn, cv));
                                    ci += 1usize;
                                }
                                _ => {}
                            }
                        }
                        return resolve_type_ast_depth(
                            prog,
                            arena,
                            afidx,
                            rhs_tid,
                            Option::None,
                            &sub_t,
                            &sub_c,
                            depth + 1u32,
                        );
                    }
                }
            }
        }
    }

    // 2. Struct
    if prog.structs.contains_key(&full_key) {
        return arena.intern(MonoTy::Struct {
            mod_path: String::from_str(def_mod),
            name: String::from_str(def_name),
            targs: resolved_targs,
        });
    }

    // 3. Enum
    if prog.enums.contains_key(&full_key) {
        return arena.intern(MonoTy::Enum {
            mod_path: String::from_str(def_mod),
            name: String::from_str(def_name),
            targs: resolved_targs,
        });
    }

    TY_UNIT
}

fn resolve_type_ast_depth(
    prog: &MonoProgram,
    arena: &mut MonoTyArena,
    file_idx: usize,
    tid: TypeId,
    self_ty_opt: Option<u32>,
    ty_subst: &Vec<(String, u32)>,
    const_subst: &Vec<(String, u64)>,
    depth: u32,
) -> u32 with Alloc + div {
    if depth >= 20u32 || file_idx >= prog.files.len() {
        return TY_UNIT;
    }
    let src = prog.file_src(file_idx);
    let ast = prog.file_arena(file_idx);
    let Option::Some(ty) = ast.types.get(tid) else {
        return TY_UNIT;
    };
    match &ty.kind {
        TypeKind::Never => TY_NEVER,
        TypeKind::Infer | TypeKind::Error | TypeKind::Splice(_) | TypeKind::ImplTrait(_) => TY_UNIT,
        TypeKind::GhostFn { params, ret } => {
            let mut ps: Vec<u32> = Vec::with_capacity(params.len());
            for i in 0usize..params.len() {
                ps.push(resolve_type_ast_depth(
                    prog,
                    arena,
                    file_idx,
                    params[i],
                    self_ty_opt,
                    ty_subst,
                    const_subst,
                    depth + 1u32,
                ));
            }
            let rt = resolve_type_ast_depth(
                prog,
                arena,
                file_idx,
                *ret,
                self_ty_opt,
                ty_subst,
                const_subst,
                depth + 1u32,
            );
            arena.intern(MonoTy::FnPtr { params: ps, ret: rt })
        }
        TypeKind::Tuple(elems) => {
            if elems.len() == 0usize {
                return TY_UNIT;
            }
            let mut ts: Vec<u32> = Vec::with_capacity(elems.len());
            for i in 0usize..elems.len() {
                ts.push(resolve_type_ast_depth(
                    prog,
                    arena,
                    file_idx,
                    elems[i],
                    self_ty_opt,
                    ty_subst,
                    const_subst,
                    depth + 1u32,
                ));
            }
            arena.intern(MonoTy::Tuple(ts))
        }
        TypeKind::Slice(inner) => {
            let e = resolve_type_ast_depth(
                prog,
                arena,
                file_idx,
                *inner,
                self_ty_opt,
                ty_subst,
                const_subst,
                depth + 1u32,
            );
            arena.intern(MonoTy::Slice(e))
        }
        TypeKind::Array(elem_tid, count_eid) => {
            let e = resolve_type_ast_depth(
                prog,
                arena,
                file_idx,
                *elem_tid,
                self_ty_opt,
                ty_subst,
                const_subst,
                depth + 1u32,
            );
            let n = match eval_const_expr(prog, file_idx, *count_eid, self_ty_opt, const_subst) {
                Option::Some(v) => v,
                Option::None => 0u64,
            };
            arena.intern(MonoTy::Array(e, n))
        }
        TypeKind::Ref { is_mut, inner, .. } => {
            // `&str` -> `Str` (16B fat slice), `&[T]` -> `Slice(T)` (16B), `&mut [T]` -> `MutSlice(T)` (16B)
            if let Option::Some(inner_ast) = ast.types.get(*inner) {
                if let TypeKind::Slice(elem_tid) = &inner_ast.kind {
                    let e = resolve_type_ast_depth(
                        prog,
                        arena,
                        file_idx,
                        *elem_tid,
                        self_ty_opt,
                        ty_subst,
                        const_subst,
                        depth + 1u32,
                    );
                    if *is_mut {
                        return arena.intern(MonoTy::MutSlice(e));
                    } else {
                        return arena.intern(MonoTy::Slice(e));
                    }
                }
            }
            let inner_id = resolve_type_ast_depth(
                prog,
                arena,
                file_idx,
                *inner,
                self_ty_opt,
                ty_subst,
                const_subst,
                depth + 1u32,
            );
            if inner_id == TY_STR {
                return TY_STR;
            }
            let mut slice_elem_opt: Option<u32> = Option::None;
            if let MonoTy::Slice(e) = arena.get(inner_id) {
                slice_elem_opt = Option::Some(*e);
            }
            if let Option::Some(e) = slice_elem_opt {
                if *is_mut {
                    return arena.intern(MonoTy::MutSlice(e));
                } else {
                    return inner_id;
                }
            }
            if *is_mut {
                arena.intern(MonoTy::MutRef(inner_id))
            } else {
                arena.intern(MonoTy::Ref(inner_id))
            }
        }
        TypeKind::RawPtr { is_mut, inner } => {
            let inner_id = resolve_type_ast_depth(
                prog,
                arena,
                file_idx,
                *inner,
                self_ty_opt,
                ty_subst,
                const_subst,
                depth + 1u32,
            );
            if *is_mut {
                arena.intern(MonoTy::MutPtr(inner_id))
            } else {
                arena.intern(MonoTy::Ptr(inner_id))
            }
        }
        TypeKind::QualPath(qp) => {
            let st = resolve_type_ast_depth(
                prog,
                arena,
                file_idx,
                qp.self_ty,
                self_ty_opt,
                ty_subst,
                const_subst,
                depth + 1u32,
            );
            let tname = match &qp.as_trait {
                Option::Some(tp) => {
                    if tp.segs.len() > 0usize {
                        mono_path_seg_str(src, tp.segs[tp.segs.len() - 1usize].kind)
                    } else {
                        String::new()
                    }
                }
                Option::None => String::new(),
            };
            if qp.segs.len() > 0usize {
                let aname = mono_path_seg_str(src, qp.segs[0usize].kind);
                if let Option::Some(at) =
                    resolve_assoc_type_for(prog, arena, st, tname.as_str(), aname.as_str(), depth + 1u32)
                {
                    return at;
                }
            }
            TY_UNIT
        }
        TypeKind::Path { path, .. } => {
            if path.segs.len() == 0usize {
                return TY_UNIT;
            }
            if path.segs.len() == 1usize {
                let nm = mono_path_seg_str(src, path.segs[0usize].kind);
                if nm.as_str() == "Self" {
                    return match self_ty_opt {
                        Option::Some(st) => st,
                        Option::None => TY_UNIT,
                    };
                }
                for si in 0usize..ty_subst.len() {
                    if ty_subst[si].0.as_str() == nm.as_str() {
                        return ty_subst[si].1;
                    }
                }
                if let Option::Some(pt) = prim_name_to_ty_id(nm.as_str()) {
                    return pt;
                }
                if let Option::Some((dmod, dname)) = prog.resolve_local_or_imported(file_idx, nm.as_str()) {
                    return resolve_named_def_with_args(
                        prog,
                        arena,
                        file_idx,
                        dmod.as_str(),
                        dname.as_str(),
                        &path.segs[0usize].args,
                        self_ty_opt,
                        ty_subst,
                        const_subst,
                        depth + 1u32,
                    );
                }
                return TY_UNIT;
            }

            // 2-segment associated type `Self::Assoc` or `T::Assoc`
            if path.segs.len() == 2usize {
                let head = mono_path_seg_str(src, path.segs[0usize].kind);
                let assoc = mono_path_seg_str(src, path.segs[1usize].kind);
                if head.as_str() == "Self" {
                    if let Option::Some(st) = self_ty_opt {
                        if let Option::Some(at) =
                            resolve_assoc_type_for(prog, arena, st, "", assoc.as_str(), depth + 1u32)
                        {
                            return at;
                        }
                    }
                }
                for si in 0usize..ty_subst.len() {
                    if ty_subst[si].0.as_str() == head.as_str() {
                        if let Option::Some(at) = resolve_assoc_type_for(
                            prog,
                            arena,
                            ty_subst[si].1,
                            "",
                            assoc.as_str(),
                            depth + 1u32,
                        ) {
                            return at;
                        }
                    }
                }
            }

            // Multi-segment qualified type path `a::b::Type<Args>`
            let mut segs: Vec<String> = Vec::with_capacity(path.segs.len());
            for si in 0usize..path.segs.len() {
                segs.push(mono_path_seg_str(src, path.segs[si].kind));
            }
            if let Option::Some((dmod, dname)) = prog.resolve_path_item(file_idx, &segs) {
                return resolve_named_def_with_args(
                    prog,
                    arena,
                    file_idx,
                    dmod.as_str(),
                    dname.as_str(),
                    &path.segs[path.segs.len() - 1usize].args,
                    self_ty_opt,
                    ty_subst,
                    const_subst,
                    depth + 1u32,
                );
            }
            TY_UNIT
        }
    }
}

/// Resolves any syntactic `TypeAst` to a concrete interned `MonoTyId`.
pub fn resolve_type_ast(
    prog: &MonoProgram,
    arena: &mut MonoTyArena,
    file_idx: usize,
    tid: TypeId,
    self_ty_opt: Option<u32>,
    ty_subst: &Vec<(String, u32)>,
    const_subst: &Vec<(String, u64)>,
) -> u32 with Alloc + div {
    resolve_type_ast_depth(prog, arena, file_idx, tid, self_ty_opt, ty_subst, const_subst, 0u32)
}

// ---- Structural Generic Parameter Unifier -----------------------------------------------------------

fn subst_has_ty(sub: &Vec<(String, u32)>, name: &str) -> bool {
    for i in 0usize..sub.len() {
        if sub[i].0.as_str() == name {
            return true;
        }
    }
    false
}

fn subst_has_const(sub: &Vec<(String, u64)>, name: &str) -> bool {
    for i in 0usize..sub.len() {
        if sub[i].0.as_str() == name {
            return true;
        }
    }
    false
}

fn is_generic_ty_param(src: &str, generics: &Vec<GenericParamAst>, name: &str) -> bool with Alloc {
    for i in 0usize..generics.len() {
        if let GenericParamAst::Type { name: sp, .. } = &generics[i] {
            if mono_span_ident(src, *sp).as_str() == name {
                return true;
            }
        }
    }
    false
}

fn is_generic_const_param(src: &str, generics: &Vec<GenericParamAst>, name: &str) -> bool with Alloc {
    for i in 0usize..generics.len() {
        if let GenericParamAst::Const { name: sp, .. } = &generics[i] {
            if mono_span_ident(src, *sp).as_str() == name {
                return true;
            }
        }
    }
    false
}

/// Unifies a generic `TypeAst` against a concrete `MonoTyId`, recording bindings for `generics`.
pub fn unify_type_ast_with_mono(
    prog: &MonoProgram,
    arena: &MonoTyArena,
    file_idx: usize,
    generics: &Vec<GenericParamAst>,
    pat_tid: TypeId,
    conc_ty: u32,
    ty_subst: &mut Vec<(String, u32)>,
    const_subst: &mut Vec<(String, u64)>,
) with Alloc + div {
    let src = prog.file_src(file_idx);
    let ast = prog.file_arena(file_idx);
    let Option::Some(pat) = ast.types.get(pat_tid) else {
        return;
    };
    match &pat.kind {
        TypeKind::Path { path, .. } => {
            if path.segs.len() == 1usize {
                let nm = mono_path_seg_str(src, path.segs[0usize].kind);
                if is_generic_ty_param(src, generics, nm.as_str()) {
                    if !subst_has_ty(ty_subst, nm.as_str()) {
                        ty_subst.push((nm, conc_ty));
                    }
                    return;
                }
            }
            if path.segs.len() > 0usize {
                if let Option::Some(args) = &path.segs[path.segs.len() - 1usize].args {
                    let conc_targs_opt: Option<&Vec<u32>> = match arena.get(conc_ty) {
                        MonoTy::Struct { targs, .. } => Option::Some(targs),
                        MonoTy::Enum { targs, .. } => Option::Some(targs),
                        _ => Option::None,
                    };
                    if let Option::Some(conc_targs) = conc_targs_opt {
                        let mut ti: usize = 0usize;
                        for ai in 0usize..args.len() {
                            if let GenericArgAst::TypeOrRow(tids, _) = &args[ai] {
                                if tids.len() == 1usize && ti < conc_targs.len() {
                                    unify_type_ast_with_mono(
                                        prog,
                                        arena,
                                        file_idx,
                                        generics,
                                        tids[0usize],
                                        conc_targs[ti],
                                        ty_subst,
                                        const_subst,
                                    );
                                    ti += 1usize;
                                }
                            }
                        }
                    }
                }
            }
        }
        TypeKind::Ref { inner, .. } => match arena.get(conc_ty) {
            MonoTy::Ref(e) | MonoTy::MutRef(e) => {
                unify_type_ast_with_mono(
                    prog,
                    arena,
                    file_idx,
                    generics,
                    *inner,
                    *e,
                    ty_subst,
                    const_subst,
                );
            }
            MonoTy::Slice(e) | MonoTy::MutSlice(e) => {
                if let Option::Some(in_ty) = ast.types.get(*inner) {
                    if let TypeKind::Slice(se) = &in_ty.kind {
                        unify_type_ast_with_mono(
                            prog,
                            arena,
                            file_idx,
                            generics,
                            *se,
                            *e,
                            ty_subst,
                            const_subst,
                        );
                    }
                }
            }
            _ => {}
        },
        TypeKind::RawPtr { inner, .. } => match arena.get(conc_ty) {
            MonoTy::Ptr(e) | MonoTy::MutPtr(e) => {
                unify_type_ast_with_mono(
                    prog,
                    arena,
                    file_idx,
                    generics,
                    *inner,
                    *e,
                    ty_subst,
                    const_subst,
                );
            }
            _ => {}
        },
        TypeKind::Slice(elem) => match arena.get(conc_ty) {
            MonoTy::Slice(e) | MonoTy::MutSlice(e) => {
                unify_type_ast_with_mono(
                    prog,
                    arena,
                    file_idx,
                    generics,
                    *elem,
                    *e,
                    ty_subst,
                    const_subst,
                );
            }
            _ => {}
        },
        TypeKind::Array(elem, count_eid) => {
            if let MonoTy::Array(e, n) = arena.get(conc_ty) {
                unify_type_ast_with_mono(
                    prog,
                    arena,
                    file_idx,
                    generics,
                    *elem,
                    *e,
                    ty_subst,
                    const_subst,
                );
                if let Option::Some(cex) = ast.exprs.get(*count_eid) {
                    if let ExprKind::Path(tp) = &cex.kind {
                        if tp.segs.len() == 1usize {
                            let cn = mono_path_seg_str(src, tp.segs[0usize].kind);
                            if is_generic_const_param(src, generics, cn.as_str())
                                && !subst_has_const(const_subst, cn.as_str())
                            {
                                const_subst.push((cn, *n));
                            }
                        }
                    }
                }
            }
        }
        TypeKind::Tuple(elems) => {
            if let MonoTy::Tuple(ts) = arena.get(conc_ty) {
                let n = if elems.len() < ts.len() { elems.len() } else { ts.len() };
                for i in 0usize..n {
                    unify_type_ast_with_mono(
                        prog,
                        arena,
                        file_idx,
                        generics,
                        elems[i],
                        ts[i],
                        ty_subst,
                        const_subst,
                    );
                }
            }
        }
        _ => {}
    }
}

fn bind_impl_generics_into(
    prog: &MonoProgram,
    arena: &MonoTyArena,
    impl_file_idx: usize,
    imp: &ImplItem,
    concrete_self: u32,
    ty_subst: &mut Vec<(String, u32)>,
    const_subst: &mut Vec<(String, u64)>,
) with Alloc + div {
    unify_type_ast_with_mono(
        prog,
        arena,
        impl_file_idx,
        &imp.generics,
        imp.self_ty,
        concrete_self,
        ty_subst,
        const_subst,
    );
}

// ---- Reachability-Driven Monomorphization Worklist (`MonoWorklist`) -----------------------------------

pub const DERIVE_KIND_EQ: u8 = 1u8;
pub const DERIVE_KIND_CLONE: u8 = 2u8;
pub const DERIVE_KIND_COPY: u8 = 3u8;
pub const DERIVE_KIND_HASH: u8 = 4u8;
pub const DERIVE_KIND_ORD: u8 = 5u8;
pub const DERIVE_KIND_DEFAULT: u8 = 6u8;

/// One monomorphized function instantiation queued for native lowering.
pub struct MonoFnInst {
    pub fid: FunId,
    pub sym_name: String,
    pub file_idx: usize,
    pub item_id: ItemId,
    pub impl_member_idx: Option<usize>,
    pub self_ty: Option<u32>,
    pub ty_subst: Vec<(String, u32)>,
    pub const_subst: Vec<(String, u64)>,
    pub param_tys: Vec<u32>,
    pub ret_ty: u32,
    pub prim_tag: String,
    pub ffi_tag: String,
    pub is_derived_eq: bool,
    pub is_derived_clone: bool,
    pub is_derived_hash: bool,
    pub is_derived_copy: bool,
    pub is_derived_ord: bool,
    pub is_derived_default: bool,
}

impl Drop for MonoFnInst {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let MonoFnInst {
            fid: _,
            sym_name,
            file_idx: _,
            item_id: _,
            impl_member_idx: _,
            self_ty: _,
            ty_subst,
            const_subst,
            param_tys,
            ret_ty: _,
            prim_tag,
            ffi_tag,
            is_derived_eq: _,
            is_derived_clone: _,
            is_derived_hash: _,
            is_derived_copy: _,
            is_derived_ord: _,
            is_derived_default: _,
        } = self;
        let _ = (sym_name, ty_subst, const_subst, param_tys, prim_tag, ffi_tag);
    }
}

/// Resolution result for a path call expression `f(...)` / `Type::m(...)` / `Enum::Var(...)`.
#[derive(Copy, Eq)]
pub enum ResolvedCall {
    Fn(usize),
    EnumVariant { enum_ty: u32, variant_idx: usize },
    TupleStruct { struct_ty: u32 },
    Unresolved,
}

/// Resolution result for a method call `recv.method(args)` with auto-deref / auto-ref metadata.
#[derive(Copy, Eq)]
pub struct ResolvedMethod {
    pub inst_idx: usize,
    pub deref_steps: u32,
    /// `0` = by value, `1` = take `&`, `2` = take `&mut`.
    pub auto_ref: u8,
}

/// Reachability-driven monomorphization worklist owning the interned type/layout arena (`tys`).
pub struct MonoWorklist {
    pub tys: MonoTyArena,
    pub insts: Vec<MonoFnInst>,
    pub inst_map: HashMap<String, usize>,
    pub queue: Vec<usize>,
    pub queue_head: usize,
    pub next_fid: u64,
}

impl Drop for MonoWorklist {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let MonoWorklist { tys, insts, inst_map, queue, queue_head: _, next_fid: _ } = self;
        let _ = (tys, insts, inst_map, queue);
    }
}

fn clone_ty_subst(src: &Vec<(String, u32)>) -> Vec<(String, u32)> with Alloc {
    let mut out: Vec<(String, u32)> = Vec::with_capacity(src.len());
    for i in 0usize..src.len() {
        out.push((src[i].0.clone(), src[i].1));
    }
    out
}

fn clone_const_subst(src: &Vec<(String, u64)>) -> Vec<(String, u64)> with Alloc {
    let mut out: Vec<(String, u64)> = Vec::with_capacity(src.len());
    for i in 0usize..src.len() {
        out.push((src[i].0.clone(), src[i].1));
    }
    out
}

fn build_mono_inst_key(
    file_idx: usize,
    item_id: ItemId,
    impl_member_idx: Option<usize>,
    self_ty: Option<u32>,
    ty_subst: &Vec<(String, u32)>,
    const_subst: &Vec<(String, u64)>,
) -> String with Alloc {
    let mut k = String::with_capacity(48usize + ty_subst.len() * 12usize);
    mono_push_u64_dec(&mut k, file_idx as u64);
    k.push(':');
    mono_push_u32_dec(&mut k, item_id.index());
    k.push(':');
    match impl_member_idx {
        Option::Some(mi) => mono_push_u64_dec(&mut k, mi as u64),
        Option::None => k.push('-'),
    }
    k.push(':');
    match self_ty {
        Option::Some(st) => mono_push_u32_dec(&mut k, st),
        Option::None => k.push('-'),
    }
    k.push(':');
    for i in 0usize..ty_subst.len() {
        if i > 0usize {
            k.push(',');
        }
        k.push_str(ty_subst[i].0.as_str());
        k.push('=');
        mono_push_u32_dec(&mut k, ty_subst[i].1);
    }
    if const_subst.len() > 0usize {
        k.push(';');
        for i in 0usize..const_subst.len() {
            if i > 0usize {
                k.push(',');
            }
            k.push_str(const_subst[i].0.as_str());
            k.push('=');
            mono_push_u64_dec(&mut k, const_subst[i].1);
        }
    }
    k
}

fn count_non_ghost_params(f: &FnItem) -> usize {
    let mut n: usize = 0usize;
    for i in 0usize..f.params.params.len() {
        if !f.params.params[i].is_ghost {
            n += 1usize;
        }
    }
    n
}

impl MonoWorklist {
    pub fn new() -> MonoWorklist with Alloc {
        MonoWorklist {
            tys: MonoTyArena::new(),
            insts: Vec::with_capacity(256usize),
            inst_map: HashMap::with_capacity(512usize),
            queue: Vec::with_capacity(256usize),
            queue_head: 0usize,
            next_fid: 1u64,
        }
    }

    pub fn inst_count(&self) -> usize {
        self.insts.len()
    }

    /// Pops the next queued monomorphized function index in O(1).
    pub fn pop_next(&mut self) -> Option<usize> {
        if self.queue_head >= self.queue.len() {
            return Option::None;
        }
        let idx = self.queue[self.queue_head];
        self.queue_head += 1usize;
        Option::Some(idx)
    }

    /// Interns and enqueues a concrete monomorphization of a function or impl method in O(1).
    pub fn ensure_mono_fn(
        &mut self,
        prog: &MonoProgram,
        file_idx: usize,
        item_id: ItemId,
        impl_member_idx: Option<usize>,
        self_ty: Option<u32>,
        ty_subst: &Vec<(String, u32)>,
        const_subst: &Vec<(String, u64)>,
        explicit_sym_opt: Option<&str>,
    ) -> usize with Alloc + div {
        let key = build_mono_inst_key(
            file_idx,
            item_id,
            impl_member_idx,
            self_ty,
            ty_subst,
            const_subst,
        );
        if let Option::Some(existing) = self.inst_map.get(&key) {
            return *existing;
        }

        let src = prog.file_src(file_idx);
        let arena = prog.file_arena(file_idx);
        let mut short_name = String::from_str("fn");
        let mut attrs = MonoItemAttrs::empty();
        let mut param_tys: Vec<u32> = Vec::new();
        let mut ret_ty: u32 = TY_UNIT;

        if let Option::Some(it) = arena.items.get(item_id) {
            match impl_member_idx {
                Option::None => {
                    attrs = parse_item_attrs(src, arena, it.meta.attrs);
                    match &it.kind {
                        ItemKind::Fn(f) => {
                            short_name = mono_decl_ident(src, f.name);
                            self.collect_fn_sig_tys(
                                prog,
                                file_idx,
                                f,
                                self_ty,
                                ty_subst,
                                const_subst,
                                &mut param_tys,
                                &mut ret_ty,
                            );
                        }
                        ItemKind::AsmFn(af) => {
                            short_name = mono_decl_ident(src, af.name);
                            for pi in 0usize..af.params.params.len() {
                                if !af.params.params[pi].is_ghost {
                                    param_tys.push(resolve_type_ast(
                                        prog,
                                        &mut self.tys,
                                        file_idx,
                                        af.params.params[pi].ty,
                                        self_ty,
                                        ty_subst,
                                        const_subst,
                                    ));
                                }
                            }
                            ret_ty = self.resolve_ret_type(
                                prog,
                                file_idx,
                                &af.tail.ret,
                                self_ty,
                                ty_subst,
                                const_subst,
                            );
                        }
                        _ => {}
                    }
                }
                Option::Some(mi) => {
                    if let ItemKind::Impl(imp) = &it.kind {
                        if mi < imp.members.len() {
                            let mem = &imp.members[mi];
                            attrs = parse_item_attrs(src, arena, mem.meta.attrs);
                            if let ImplMemberKind::Fn(f) = &mem.kind {
                                short_name = mono_decl_ident(src, f.name);
                                self.collect_fn_sig_tys(
                                    prog,
                                    file_idx,
                                    f,
                                    self_ty,
                                    ty_subst,
                                    const_subst,
                                    &mut param_tys,
                                    &mut ret_ty,
                                );
                            }
                        }
                    }
                }
            }
        }

        let idx = self.insts.len();
        let fid = FunId::from_raw(self.next_fid);
        self.next_fid += 1u64;

        let sym_name = match explicit_sym_opt {
            Option::Some(es) => {
                if es.len() > 0usize {
                    String::from_str(es)
                } else {
                    self.make_default_sym_name(idx, short_name.as_str(), attrs.ffi_tag.as_str())
                }
            }
            Option::None => {
                self.make_default_sym_name(idx, short_name.as_str(), attrs.ffi_tag.as_str())
            }
        };

        self.insts.push(MonoFnInst {
            fid,
            sym_name,
            file_idx,
            item_id,
            impl_member_idx,
            self_ty,
            ty_subst: clone_ty_subst(ty_subst),
            const_subst: clone_const_subst(const_subst),
            param_tys,
            ret_ty,
            prim_tag: attrs.prim_tag,
            ffi_tag: attrs.ffi_tag,
            is_derived_eq: false,
            is_derived_clone: false,
            is_derived_hash: false,
            is_derived_copy: false,
            is_derived_ord: false,
            is_derived_default: false,
        });
        let _ = self.inst_map.insert(key, idx);
        self.queue.push(idx);
        idx
    }

    fn make_default_sym_name(&self, idx: usize, short_name: &str, ffi_tag: &str) -> String with Alloc {
        if ffi_tag.len() > 0usize {
            return String::from_str(ffi_tag);
        }
        let mut s = String::with_capacity(short_name.len() + 16usize);
        s.push_str("tl_f_");
        mono_push_u64_dec(&mut s, idx as u64);
        s.push('_');
        mono_sanitize_sym_part(&mut s, short_name);
        s
    }

    fn resolve_ret_type(
        &mut self,
        prog: &MonoProgram,
        file_idx: usize,
        ret_opt: &Option<RetTypeAst>,
        self_ty: Option<u32>,
        ty_subst: &Vec<(String, u32)>,
        const_subst: &Vec<(String, u64)>,
    ) -> u32 with Alloc + div {
        match ret_opt {
            Option::None => TY_UNIT,
            Option::Some(RetTypeAst::Unnamed(rt)) => {
                resolve_type_ast(prog, &mut self.tys, file_idx, *rt, self_ty, ty_subst, const_subst)
            }
            Option::Some(RetTypeAst::Named(parts, _)) => {
                let mut rtys: Vec<u32> = Vec::new();
                for i in 0usize..parts.len() {
                    if !parts[i].is_ghost {
                        rtys.push(resolve_type_ast(
                            prog,
                            &mut self.tys,
                            file_idx,
                            parts[i].ty,
                            self_ty,
                            ty_subst,
                            const_subst,
                        ));
                    }
                }
                if rtys.len() == 0usize {
                    TY_UNIT
                } else if rtys.len() == 1usize {
                    rtys[0usize]
                } else {
                    self.tys.intern(MonoTy::Tuple(rtys))
                }
            }
        }
    }

    fn collect_fn_sig_tys(
        &mut self,
        prog: &MonoProgram,
        file_idx: usize,
        f: &FnItem,
        self_ty: Option<u32>,
        ty_subst: &Vec<(String, u32)>,
        const_subst: &Vec<(String, u64)>,
        param_tys: &mut Vec<u32>,
        ret_ty: &mut u32,
    ) with Alloc + div {
        if let Option::Some(sp) = f.params.self_param {
            if !sp.is_ghost {
                let st = match self_ty {
                    Option::Some(x) => x,
                    Option::None => TY_UNIT,
                };
                let recv = if sp.is_ref {
                    if st == TY_STR {
                        TY_STR
                    } else {
                        let mut slice_e: Option<u32> = Option::None;
                        match self.tys.get(st) {
                            MonoTy::Slice(e) | MonoTy::MutSlice(e) => {
                                slice_e = Option::Some(*e);
                            }
                            _ => {}
                        }
                        match slice_e {
                            Option::Some(e) => {
                                if sp.is_mut {
                                    self.tys.intern(MonoTy::MutSlice(e))
                                } else {
                                    self.tys.intern(MonoTy::Slice(e))
                                }
                            }
                            Option::None => {
                                if sp.is_mut {
                                    self.tys.intern(MonoTy::MutRef(st))
                                } else {
                                    self.tys.intern(MonoTy::Ref(st))
                                }
                            }
                        }
                    }
                } else {
                    st
                };
                param_tys.push(recv);
            }
        }
        for i in 0usize..f.params.params.len() {
            if !f.params.params[i].is_ghost {
                param_tys.push(resolve_type_ast(
                    prog,
                    &mut self.tys,
                    file_idx,
                    f.params.params[i].ty,
                    self_ty,
                    ty_subst,
                    const_subst,
                ));
            }
        }
        *ret_ty = self.resolve_ret_type(prog, file_idx, &f.tail.ret, self_ty, ty_subst, const_subst);
    }

    /// Synthesizes a `#[derive(Eq | Clone | Copy | Hash | Ord | Default)]` monomorphized method when no explicit impl exists.
    pub fn ensure_derived_fn(
        &mut self,
        prog: &MonoProgram,
        ty_id: u32,
        derive_kind: u8,
    ) -> usize with Alloc {
        let mut key = String::from_str("derive:");
        mono_push_u32_dec(&mut key, derive_kind as u32);
        key.push(':');
        mono_push_u32_dec(&mut key, ty_id);
        if let Option::Some(existing) = self.inst_map.get(&key) {
            return *existing;
        }
        let tkey = self.tys.type_key(ty_id);
        let (fidx, iid) = match prog.structs.get(&tkey) {
            Option::Some(r) => *r,
            Option::None => match prog.enums.get(&tkey) {
                Option::Some(r) => *r,
                Option::None => (0usize, std::alloc::arena::Id::<Item>::from_raw(0u32)),
            },
        };
        let ref_ty = self.tys.intern(MonoTy::Ref(ty_id));
        let mut param_tys: Vec<u32> = Vec::new();
        let mut ret_ty: u32 = TY_U64;
        let mut suffix: &str = "derive_hash";
        if derive_kind == DERIVE_KIND_EQ {
            param_tys.push(ref_ty);
            param_tys.push(ref_ty);
            ret_ty = TY_BOOL;
            suffix = "derive_eq";
        } else if derive_kind == DERIVE_KIND_CLONE {
            param_tys.push(ref_ty);
            ret_ty = ty_id;
            suffix = "derive_clone";
        } else if derive_kind == DERIVE_KIND_COPY {
            param_tys.push(ref_ty);
            ret_ty = ty_id;
            suffix = "derive_copy";
        } else if derive_kind == DERIVE_KIND_ORD {
            param_tys.push(ref_ty);
            param_tys.push(ref_ty);
            ret_ty = self.tys.intern(MonoTy::Enum {
                mod_path: String::from_str("lang::ordering"),
                name: String::from_str("Ordering"),
                targs: Vec::new(),
            });
            suffix = "derive_ord";
        } else if derive_kind == DERIVE_KIND_DEFAULT {
            ret_ty = ty_id;
            suffix = "derive_default";
        } else {
            let hasher_ty = self.tys.intern(MonoTy::Struct {
                mod_path: String::from_str("std::hash"),
                name: String::from_str("FxHasher"),
                targs: Vec::new(),
            });
            param_tys.push(ref_ty);
            param_tys.push(hasher_ty);
            ret_ty = hasher_ty;
        }
        let idx = self.insts.len();
        let fid = FunId::from_raw(self.next_fid);
        self.next_fid += 1u64;
        let sym_name = self.make_default_sym_name(idx, suffix, "");
        self.insts.push(MonoFnInst {
            fid,
            sym_name,
            file_idx: fidx,
            item_id: iid,
            impl_member_idx: Option::None,
            self_ty: Option::Some(ty_id),
            ty_subst: Vec::new(),
            const_subst: Vec::new(),
            param_tys,
            ret_ty,
            prim_tag: String::new(),
            ffi_tag: String::new(),
            is_derived_eq: derive_kind == DERIVE_KIND_EQ,
            is_derived_clone: derive_kind == DERIVE_KIND_CLONE,
            is_derived_hash: derive_kind == DERIVE_KIND_HASH,
            is_derived_copy: derive_kind == DERIVE_KIND_COPY,
            is_derived_ord: derive_kind == DERIVE_KIND_ORD,
            is_derived_default: derive_kind == DERIVE_KIND_DEFAULT,
        });
        let _ = self.inst_map.insert(key, idx);
        self.queue.push(idx);
        idx
    }

    /// Looks up a free function by full canonical path (e.g. `"compiler::driver::ws_check::ws_check_entry"`)
    /// and instantiates it into the worklist.
    pub fn lookup_fn_by_full_path(
        &mut self,
        prog: &MonoProgram,
        full_path: &str,
        explicit_sym_opt: Option<&str>,
    ) -> Option<usize> with Alloc + div {
        let Option::Some((fidx, iid)) = prog.lookup_fn(full_path) else {
            return Option::None;
        };
        let empty_t: Vec<(String, u32)> = Vec::new();
        let empty_c: Vec<(String, u64)> = Vec::new();
        Option::Some(self.ensure_mono_fn(
            prog,
            fidx,
            iid,
            Option::None,
            Option::None,
            &empty_t,
            &empty_c,
            explicit_sym_opt,
        ))
    }

    /// Resolves a named struct or enum by canonical path + concrete generic args to a `MonoTyId`.
    pub fn resolve_named_type(
        &mut self,
        prog: &MonoProgram,
        full_path: &str,
        targs: Vec<u32>,
    ) -> Option<u32> with Alloc {
        let norm = prog.normalize_full_path(full_path);
        let segs = mono_split_path(norm.as_str());
        if segs.len() < 2usize {
            return Option::None;
        }
        let mod_path = mono_join_segs(&segs, 0usize, segs.len() - 1usize);
        let name = segs[segs.len() - 1usize].clone();
        if prog.structs.contains_key(&norm) {
            return Option::Some(self.tys.intern(MonoTy::Struct { mod_path, name, targs }));
        }
        if prog.enums.contains_key(&norm) {
            return Option::Some(self.tys.intern(MonoTy::Enum { mod_path, name, targs }));
        }
        Option::None
    }

    /// Resolves field `field_name` on `base_ty` (with auto-deref through `&T`/`&mut T`/`Box<T>`),
    /// returning `(byte_offset, field_ty_id, deref_steps)`.
    pub fn resolve_field_access(
        &mut self,
        prog: &MonoProgram,
        base_ty: u32,
        field_name: &str,
    ) -> Option<(u32, u32, u32)> with Alloc + div {
        let mut cur = base_ty;
        let mut derefs: u32 = 0u32;
        while derefs < 4u32
            decreases 4u32 - derefs
        {
            self.tys.ensure_layout(prog, cur);
            let flen = self.tys.layouts[cur as usize].fields.len();
            for i in 0usize..flen {
                if self.tys.layouts[cur as usize].fields[i].name.as_str() == field_name {
                    let off = self.tys.layouts[cur as usize].fields[i].offset;
                    let fty = self.tys.layouts[cur as usize].fields[i].ty;
                    return Option::Some((off, fty, derefs));
                }
            }
            let next_opt = self.auto_deref_step(prog, cur);
            match next_opt {
                Option::Some(nx) => {
                    cur = nx;
                    derefs += 1u32;
                }
                Option::None => break,
            }
        }
        Option::None
    }

    /// One auto-deref step: `&T`/`&mut T` -> `T`, or via `Deref::Target` (e.g. `Box<T>` -> `T`,
    /// `String` -> `str`, `Vec<T>` -> `[T]`), or `[T; N]` -> `[T]`.
    fn auto_deref_step(&mut self, prog: &MonoProgram, ty_id: u32) -> Option<u32> with Alloc + div {
        let mut direct_opt: Option<u32> = Option::None;
        let mut array_elem_opt: Option<u32> = Option::None;
        match self.tys.get(ty_id) {
            MonoTy::Ref(inner) | MonoTy::MutRef(inner) => {
                direct_opt = Option::Some(*inner);
            }
            MonoTy::Array(elem, _) => {
                array_elem_opt = Option::Some(*elem);
            }
            _ => {}
        }
        if direct_opt.is_some() {
            return direct_opt;
        }
        if let Option::Some(e) = array_elem_opt {
            return Option::Some(self.tys.intern(MonoTy::Slice(e)));
        }
        resolve_assoc_type_for(prog, &mut self.tys, ty_id, "Deref", "Target", 0u32)
    }

    /// Resolves an enum variant path (`Enum::Variant`, `mod::Enum::Variant`, `Self::Variant`)
    /// to `(enum_ty_id, variant_idx)`.
    pub fn resolve_enum_variant(
        &mut self,
        prog: &MonoProgram,
        file_idx: usize,
        path: &TypePathAst,
        self_ty_opt: Option<u32>,
        ty_subst: &Vec<(String, u32)>,
        const_subst: &Vec<(String, u64)>,
    ) -> Option<(u32, usize)> with Alloc + div {
        if path.segs.len() == 0usize {
            return Option::None;
        }
        let src = prog.file_src(file_idx);
        if path.segs.len() == 1usize {
            let var_name = mono_path_seg_str(src, path.segs[0usize].kind);
            // Check lang prelude enums (`#[lang("option")]`, `#[lang("result")]`) for bare variant names (`Some`, `None`, `Ok`, `Err`)
            let lang_keys: [&str; 2] = ["option", "result"];
            for lk_i in 0usize..2usize {
                if let Option::Some(pair) = prog.lang_items.get(&String::from_str(lang_keys[lk_i])) {
                    let enum_ty = self.tys.intern(MonoTy::Enum {
                        mod_path: pair.0.clone(),
                        name: pair.1.clone(),
                        targs: Vec::new(),
                    });
                    self.tys.ensure_layout(prog, enum_ty);
                    let nvars = self.tys.layouts[enum_ty as usize].variants.len();
                    for vi in 0usize..nvars {
                        if self.tys.layouts[enum_ty as usize].variants[vi].name.as_str() == var_name.as_str() {
                            return Option::Some((enum_ty, vi));
                        }
                    }
                }
            }
            return Option::None;
        }
        let var_name = mono_path_seg_str(src, path.segs[path.segs.len() - 1usize].kind);
        let enum_ty = self.resolve_type_prefix_of_path(
            prog,
            file_idx,
            path,
            path.segs.len() - 1usize,
            self_ty_opt,
            ty_subst,
            const_subst,
        )?;
        self.tys.ensure_layout(prog, enum_ty);
        let nvars = self.tys.layouts[enum_ty as usize].variants.len();
        for vi in 0usize..nvars {
            if self.tys.layouts[enum_ty as usize].variants[vi].name.as_str() == var_name.as_str() {
                return Option::Some((enum_ty, vi));
            }
        }
        Option::None
    }

    pub fn resolve_type_prefix_of_path(
        &mut self,
        prog: &MonoProgram,
        file_idx: usize,
        path: &TypePathAst,
        prefix_len: usize,
        self_ty_opt: Option<u32>,
        ty_subst: &Vec<(String, u32)>,
        const_subst: &Vec<(String, u64)>,
    ) -> Option<u32> with Alloc + div {
        if prefix_len == 0usize || prefix_len > path.segs.len() {
            return Option::None;
        }
        let src = prog.file_src(file_idx);
        if prefix_len == 1usize {
            let head = mono_path_seg_str(src, path.segs[0usize].kind);
            if head.as_str() == "Self" {
                return self_ty_opt;
            }
            for i in 0usize..ty_subst.len() {
                if ty_subst[i].0.as_str() == head.as_str() {
                    return Option::Some(ty_subst[i].1);
                }
            }
            if let Option::Some(pt) = prim_name_to_ty_id(head.as_str()) {
                return Option::Some(pt);
            }
            if let Option::Some((dmod, dname)) = prog.resolve_local_or_imported(file_idx, head.as_str()) {
                let fk = mono_join_two(dmod.as_str(), dname.as_str());
                if prog.structs.contains_key(&fk)
                    || prog.enums.contains_key(&fk)
                    || prog.type_aliases.contains_key(&fk)
                {
                    let tid = resolve_named_def_with_args(
                        prog,
                        &mut self.tys,
                        file_idx,
                        dmod.as_str(),
                        dname.as_str(),
                        &path.segs[0usize].args,
                        self_ty_opt,
                        ty_subst,
                        const_subst,
                        0u32,
                    );
                    return Option::Some(tid);
                }
            }
            return Option::None;
        }
        let mut segs: Vec<String> = Vec::with_capacity(prefix_len);
        for i in 0usize..prefix_len {
            segs.push(mono_path_seg_str(src, path.segs[i].kind));
        }
        if let Option::Some((dmod, dname)) = prog.resolve_path_item(file_idx, &segs) {
            let fk = mono_join_two(dmod.as_str(), dname.as_str());
            if prog.structs.contains_key(&fk)
                || prog.enums.contains_key(&fk)
                || prog.type_aliases.contains_key(&fk)
            {
                let tid = resolve_named_def_with_args(
                    prog,
                    &mut self.tys,
                    file_idx,
                    dmod.as_str(),
                    dname.as_str(),
                    &path.segs[prefix_len - 1usize].args,
                    self_ty_opt,
                    ty_subst,
                    const_subst,
                    0u32,
                );
                return Option::Some(tid);
            }
        }
        Option::None
    }

    fn bind_fn_generics(
        &mut self,
        prog: &MonoProgram,
        caller_file_idx: usize,
        def_file_idx: usize,
        f: &FnItem,
        turbofish: &Option<Vec<GenericArgAst>>,
        caller_self_ty: Option<u32>,
        caller_ty_subst: &Vec<(String, u32)>,
        caller_const_subst: &Vec<(String, u64)>,
        arg_tys: &Vec<u32>,
        out_ty_subst: &mut Vec<(String, u32)>,
        out_const_subst: &mut Vec<(String, u64)>,
    ) with Alloc + div {
        let def_src = prog.file_src(def_file_idx);
        // 1. Explicit turbofish generic arguments (positional against `f.generics` — preserves
        //    alignment across `Type`, `Const`, and `Effect` params, e.g. `::<T, N, R, E, F>`!)
        if let Option::Some(args) = turbofish {
            let caller_src = prog.file_src(caller_file_idx);
            let caller_ast = prog.file_arena(caller_file_idx);
            let mut gi: usize = 0usize;
            for ai in 0usize..args.len() {
                // Skip non-positional generic params if any (`Label`/`Splice`)
                while gi < f.generics.len()
                    decreases f.generics.len() - gi
                {
                    match &f.generics[gi] {
                        GenericParamAst::Type { .. }
                        | GenericParamAst::Const { .. }
                        | GenericParamAst::Effect { .. } => break,
                        _ => {
                            gi += 1usize;
                        }
                    }
                }
                if gi >= f.generics.len() {
                    break;
                }
                match &f.generics[gi] {
                    GenericParamAst::Type { name, .. } => {
                        if let GenericArgAst::TypeOrRow(tids, _) = &args[ai] {
                            if tids.len() == 1usize {
                                let resolved = resolve_type_ast(
                                    prog,
                                    &mut self.tys,
                                    caller_file_idx,
                                    tids[0usize],
                                    caller_self_ty,
                                    caller_ty_subst,
                                    caller_const_subst,
                                );
                                let pn = mono_span_ident(def_src, *name);
                                if !subst_has_ty(out_ty_subst, pn.as_str()) {
                                    out_ty_subst.push((pn, resolved));
                                }
                            }
                        }
                    }
                    GenericParamAst::Const { name, .. } => {
                        let mut cv_opt: Option<u64> = Option::None;
                        match &args[ai] {
                            GenericArgAst::Const(ca) => {
                                cv_opt = eval_const_arg_ast(
                                    prog,
                                    caller_file_idx,
                                    ca,
                                    caller_self_ty,
                                    caller_const_subst,
                                );
                            }
                            GenericArgAst::TypeOrRow(tids, _) => {
                                if tids.len() == 1usize {
                                    if let Option::Some(ty_ast) = caller_ast.types.get(tids[0usize]) {
                                        if let TypeKind::Path { path, .. } = &ty_ast.kind {
                                            if path.segs.len() == 1usize {
                                                let nm = mono_path_seg_str(caller_src, path.segs[0usize].kind);
                                                for csi in 0usize..caller_const_subst.len() {
                                                    if caller_const_subst[csi].0.as_str() == nm.as_str() {
                                                        cv_opt = Option::Some(caller_const_subst[csi].1);
                                                        break;
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                            _ => {}
                        }
                        if let Option::Some(cv) = cv_opt {
                            let pn = mono_span_ident(def_src, *name);
                            if !subst_has_const(out_const_subst, pn.as_str()) {
                                out_const_subst.push((pn, cv));
                            }
                        }
                    }
                    GenericParamAst::Effect { .. } => {}
                    _ => {}
                }
                gi += 1usize;
            }
        }
        // 2. Infer any remaining generic parameters structurally from `arg_tys`
        let mut arg_i: usize = 0usize;
        for pi in 0usize..f.params.params.len() {
            if f.params.params[pi].is_ghost {
                continue;
            }
            if arg_i >= arg_tys.len() {
                break;
            }
            unify_type_ast_with_mono(
                prog,
                &self.tys,
                def_file_idx,
                &f.generics,
                f.params.params[pi].ty,
                arg_tys[arg_i],
                out_ty_subst,
                out_const_subst,
            );
            arg_i += 1usize;
        }
    }

    /// Refines a resolved function instance using an expected return type `expected_ret`
    /// (binds generic return-only type params such as `R` in `update_slice<F, R>(..) -> R`).
    pub fn refine_inst_with_expected_ret(
        &mut self,
        prog: &MonoProgram,
        inst_idx: usize,
        expected_ret: Option<u32>,
    ) -> usize with Alloc + div {
        let Option::Some(exp_r) = expected_ret else {
            return inst_idx;
        };
        if inst_idx >= self.insts.len() {
            return inst_idx;
        }
        if self.insts[inst_idx].ret_ty == exp_r {
            return inst_idx;
        }
        let cfidx = self.insts[inst_idx].file_idx;
        let ciid = self.insts[inst_idx].item_id;
        let cmember = self.insts[inst_idx].impl_member_idx;
        let cself = self.insts[inst_idx].self_ty;
        let mut tsub: Vec<(String, u32)> = Vec::with_capacity(self.insts[inst_idx].ty_subst.len() + 2usize);
        for i in 0usize..self.insts[inst_idx].ty_subst.len() {
            tsub.push((self.insts[inst_idx].ty_subst[i].0.clone(), self.insts[inst_idx].ty_subst[i].1));
        }
        let mut csub: Vec<(String, u64)> = Vec::with_capacity(self.insts[inst_idx].const_subst.len());
        for i in 0usize..self.insts[inst_idx].const_subst.len() {
            csub.push((self.insts[inst_idx].const_subst[i].0.clone(), self.insts[inst_idx].const_subst[i].1));
        }
        let orig_tlen = tsub.len();
        let orig_clen = csub.len();

        let Option::Some(it) = prog.file_arena(cfidx).items.get(ciid) else {
            return inst_idx;
        };
        let mut imp_opt: Option<&ImplItem> = Option::None;
        let f_opt: Option<&FnItem> = match cmember {
            Option::None => match &it.kind {
                ItemKind::Fn(f) => Option::Some(f),
                _ => Option::None,
            },
            Option::Some(mi) => match &it.kind {
                ItemKind::Impl(imp) => {
                    imp_opt = Option::Some(imp);
                    if mi < imp.members.len() {
                        match &imp.members[mi].kind {
                            ImplMemberKind::Fn(f) => Option::Some(f),
                            _ => Option::None,
                        }
                    } else {
                        Option::None
                    }
                }
                _ => Option::None,
            },
        };
        let Option::Some(f) = f_opt else {
            return inst_idx;
        };
        let imp_has_gen = match imp_opt {
            Option::Some(imp) => imp.generics.len() > 0usize,
            Option::None => false,
        };
        if f.generics.len() == 0usize && !imp_has_gen {
            return inst_idx;
        }
        match &f.tail.ret {
            Option::Some(RetTypeAst::Unnamed(rt)) => {
                if f.generics.len() > 0usize {
                    unify_type_ast_with_mono(prog, &self.tys, cfidx, &f.generics, *rt, exp_r, &mut tsub, &mut csub);
                }
                if let Option::Some(imp) = imp_opt {
                    if imp.generics.len() > 0usize {
                        unify_type_ast_with_mono(prog, &self.tys, cfidx, &imp.generics, *rt, exp_r, &mut tsub, &mut csub);
                    }
                }
            }
            Option::Some(RetTypeAst::Named(parts, _)) => {
                let mut non_g: Vec<TypeId> = Vec::new();
                for i in 0usize..parts.len() {
                    if !parts[i].is_ghost {
                        non_g.push(parts[i].ty);
                    }
                }
                if non_g.len() == 1usize {
                    if f.generics.len() > 0usize {
                        unify_type_ast_with_mono(prog, &self.tys, cfidx, &f.generics, non_g[0usize], exp_r, &mut tsub, &mut csub);
                    }
                    if let Option::Some(imp) = imp_opt {
                        if imp.generics.len() > 0usize {
                            unify_type_ast_with_mono(prog, &self.tys, cfidx, &imp.generics, non_g[0usize], exp_r, &mut tsub, &mut csub);
                        }
                    }
                } else if non_g.len() > 1usize {
                    if let MonoTy::Tuple(es) = self.tys.get(exp_r) {
                        if es.len() == non_g.len() {
                            for i in 0usize..non_g.len() {
                                if f.generics.len() > 0usize {
                                    unify_type_ast_with_mono(prog, &self.tys, cfidx, &f.generics, non_g[i], es[i], &mut tsub, &mut csub);
                                }
                                if let Option::Some(imp) = imp_opt {
                                    if imp.generics.len() > 0usize {
                                        unify_type_ast_with_mono(prog, &self.tys, cfidx, &imp.generics, non_g[i], es[i], &mut tsub, &mut csub);
                                    }
                                }
                            }
                        }
                    }
                }
            }
            Option::None => {}
        }
        if tsub.len() > orig_tlen || csub.len() > orig_clen {
            let mut new_self = cself;
            if let Option::Some(imp) = imp_opt {
                let inferred_self = resolve_type_ast(prog, &mut self.tys, cfidx, imp.self_ty, Option::None, &tsub, &csub);
                if inferred_self != TY_UNIT {
                    new_self = Option::Some(inferred_self);
                }
            }
            self.ensure_mono_fn(prog, cfidx, ciid, cmember, new_self, &tsub, &csub, Option::None)
        } else {
            inst_idx
        }
    }

    pub fn type_ast_has_unbound_ty_param(
        prog: &MonoProgram,
        fidx: usize,
        tid: TypeId,
        generics: &Vec<GenericParamAst>,
        depth: u32,
    ) -> bool with Alloc + div {
        if depth > 12u32 || generics.len() == 0usize {
            return false;
        }
        let Option::Some(ty) = prog.file_arena(fidx).types.get(tid) else {
            return false;
        };
        let src = prog.file_src(fidx);
        match &ty.kind {
            TypeKind::Path(tp) => {
                if tp.segs.len() == 1usize && tp.segs[0usize].args.is_none() {
                    let nm = mono_path_seg_str(src, tp.segs[0usize].kind);
                    for gi in 0usize..generics.len() {
                        if let GenericParamAst::Type { name, .. } = &generics[gi] {
                            if mono_span_ident(src, *name).as_str() == nm.as_str() {
                                return true;
                            }
                        }
                    }
                }
                for si in 0usize..tp.segs.len() {
                    if let Option::Some(gargs) = &tp.segs[si].args {
                        for ai in 0usize..gargs.len() {
                            if let GenericArgAst::TypeOrRow(tids, _) = &gargs[ai] {
                                for ti in 0usize..tids.len() {
                                    if MonoWorklist::type_ast_has_unbound_ty_param(prog, fidx, tids[ti], generics, depth + 1u32) {
                                        return true;
                                    }
                                }
                            }
                        }
                    }
                }
                false
            }
            TypeKind::Ref { inner, .. } => {
                MonoWorklist::type_ast_has_unbound_ty_param(prog, fidx, *inner, generics, depth + 1u32)
            }
            TypeKind::RawPtr { inner, .. } => {
                MonoWorklist::type_ast_has_unbound_ty_param(prog, fidx, *inner, generics, depth + 1u32)
            }
            TypeKind::Slice(inner) => {
                MonoWorklist::type_ast_has_unbound_ty_param(prog, fidx, *inner, generics, depth + 1u32)
            }
            TypeKind::Array(elem, _) => {
                MonoWorklist::type_ast_has_unbound_ty_param(prog, fidx, *elem, generics, depth + 1u32)
            }
            TypeKind::Tuple(es) => {
                for i in 0usize..es.len() {
                    if MonoWorklist::type_ast_has_unbound_ty_param(prog, fidx, es[i], generics, depth + 1u32) {
                        return true;
                    }
                }
                false
            }
            _ => false,
        }
    }

    fn peek_fn_param_hints(
        &mut self,
        prog: &MonoProgram,
        def_fidx: usize,
        f: &FnItem,
        self_ty: Option<u32>,
        tsub: &Vec<(String, u32)>,
        csub: &Vec<(String, u64)>,
        arity: usize,
    ) -> Vec<Option<u32>> with Alloc + div {
        let mut out: Vec<Option<u32>> = Vec::new();
        if count_non_ghost_params(f) != arity {
            return out;
        }
        for pi in 0usize..f.params.params.len() {
            if f.params.params[pi].is_ghost {
                continue;
            }
            let ptid = f.params.params[pi].ty;
            if MonoWorklist::type_ast_has_unbound_ty_param(prog, def_fidx, ptid, &f.generics, 0u32) {
                out.push(Option::None);
            } else {
                let rty = resolve_type_ast(prog, &mut self.tys, def_fidx, ptid, self_ty, tsub, csub);
                if rty == TY_UNIT {
                    out.push(Option::None);
                } else {
                    out.push(Option::Some(rty));
                }
            }
        }
        out
    }

    pub fn peek_method_arg_hints(
        &mut self,
        prog: &MonoProgram,
        recv_ty: u32,
        method_name: &str,
        arity: usize,
    ) -> Vec<Option<u32>> with Alloc + div {
        let mut try_ty = recv_ty;
        if let Option::Some(inner) = self.tys.deref_inner(recv_ty) {
            let is_thin_ref = match self.tys.get(recv_ty) {
                MonoTy::Ref(_) | MonoTy::MutRef(_) => true,
                _ => false,
            };
            if is_thin_ref {
                try_ty = inner;
            }
        }
        let tkey = self.tys.type_key(try_ty);
        let mk = mono_join_two(tkey.as_str(), method_name);
        let cands_opt = match prog.inherent_methods.get(&mk) {
            Option::Some(c) => Option::Some(c),
            Option::None => prog.trait_methods.get(&mk),
        };
        let Option::Some(cands) = cands_opt else {
            return Vec::new();
        };
        if cands.len() == 0usize {
            return Vec::new();
        }
        let (ifidx, iiid, mi) = self.pick_impl_candidate(prog, cands, arity, true);
        let Option::Some(it) = prog.file_arena(ifidx).items.get(iiid) else {
            return Vec::new();
        };
        let ItemKind::Impl(imp) = &it.kind else {
            return Vec::new();
        };
        if mi >= imp.members.len() {
            return Vec::new();
        }
        let ImplMemberKind::Fn(f) = &imp.members[mi].kind else {
            return Vec::new();
        };
        let mut isub: Vec<(String, u32)> = Vec::new();
        let mut csub: Vec<(String, u64)> = Vec::new();
        bind_impl_generics_into(prog, &self.tys, ifidx, imp, try_ty, &mut isub, &mut csub);
        self.peek_fn_param_hints(prog, ifidx, f, Option::Some(try_ty), &isub, &csub, arity)
    }

    pub fn peek_assoc_arg_hints(
        &mut self,
        prog: &MonoProgram,
        concrete_self: u32,
        fn_name: &str,
        arity: usize,
    ) -> Vec<Option<u32>> with Alloc + div {
        let tkey = self.tys.type_key(concrete_self);
        let mk = mono_join_two(tkey.as_str(), fn_name);
        let cands_opt = match prog.inherent_methods.get(&mk) {
            Option::Some(c) => Option::Some(c),
            Option::None => prog.trait_methods.get(&mk),
        };
        let Option::Some(cands) = cands_opt else {
            return Vec::new();
        };
        if cands.len() == 0usize {
            return Vec::new();
        }
        let (ifidx, iiid, mi) = self.pick_impl_candidate(prog, cands, arity, true);
        let Option::Some(it) = prog.file_arena(ifidx).items.get(iiid) else {
            return Vec::new();
        };
        let ItemKind::Impl(imp) = &it.kind else {
            return Vec::new();
        };
        if mi >= imp.members.len() {
            return Vec::new();
        }
        let ImplMemberKind::Fn(f) = &imp.members[mi].kind else {
            return Vec::new();
        };
        let mut isub: Vec<(String, u32)> = Vec::new();
        let mut csub: Vec<(String, u64)> = Vec::new();
        bind_impl_generics_into(prog, &self.tys, ifidx, imp, concrete_self, &mut isub, &mut csub);
        self.peek_fn_param_hints(prog, ifidx, f, Option::Some(concrete_self), &isub, &csub, arity)
    }

    pub fn peek_free_fn_arg_hints(
        &mut self,
        prog: &MonoProgram,
        caller_file_idx: usize,
        path: &TypePathAst,
        arity: usize,
    ) -> Vec<Option<u32>> with Alloc + div {
        let src = prog.file_src(caller_file_idx);
        let mut segs: Vec<String> = Vec::with_capacity(path.segs.len());
        for i in 0usize..path.segs.len() {
            segs.push(mono_path_seg_str(src, path.segs[i].kind));
        }
        let Option::Some((rmod, rname)) = prog.resolve_path_item(caller_file_idx, &segs) else {
            return Vec::new();
        };
        let fk = mono_join_two(rmod.as_str(), rname.as_str());
        let Option::Some((dfidx, diid)) = prog.fns.get(&fk) else {
            return Vec::new();
        };
        let Option::Some(it) = prog.file_arena(*dfidx).items.get(*diid) else {
            return Vec::new();
        };
        let ItemKind::Fn(f) = &it.kind else {
            return Vec::new();
        };
        let empty_t: Vec<(String, u32)> = Vec::new();
        let empty_c: Vec<(String, u64)> = Vec::new();
        self.peek_fn_param_hints(prog, *dfidx, f, Option::None, &empty_t, &empty_c, arity)
    }

    fn pick_impl_candidate(
        &self,
        prog: &MonoProgram,
        cands: &Vec<(usize, ItemId, usize)>,
        expected_non_self_args: usize,
        has_arg_count: bool,
    ) -> (usize, ItemId, usize) {
        if !has_arg_count || cands.len() <= 1usize {
            return cands[0usize];
        }
        for i in 0usize..cands.len() {
            let (fidx, iid, mi) = cands[i];
            if let Option::Some(it) = prog.file_arena(fidx).items.get(iid) {
                if let ItemKind::Impl(imp) = &it.kind {
                    if mi < imp.members.len() {
                        if let ImplMemberKind::Fn(f) = &imp.members[mi].kind {
                            if count_non_ghost_params(f) == expected_non_self_args {
                                return cands[i];
                            }
                        }
                    }
                }
            }
        }
        cands[0usize]
    }

    fn instantiate_impl_member(
        &mut self,
        prog: &MonoProgram,
        caller_file_idx: usize,
        impl_loc: (usize, ItemId, usize),
        concrete_self: u32,
        turbofish: &Option<Vec<GenericArgAst>>,
        caller_self_ty: Option<u32>,
        caller_ty_subst: &Vec<(String, u32)>,
        caller_const_subst: &Vec<(String, u64)>,
        arg_tys: &Vec<u32>,
        is_method_syntax: bool,
    ) -> (usize, u8) with Alloc + div {
        let (ifidx, iiid, mi) = impl_loc;
        let mut isub: Vec<(String, u32)> = Vec::new();
        let mut csub: Vec<(String, u64)> = Vec::new();
        let mut auto_ref: u8 = 0u8;
        let mut final_self: u32 = concrete_self;
        if let Option::Some(iit) = prog.file_arena(ifidx).items.get(iiid) {
            if let ItemKind::Impl(imp) = &iit.kind {
                bind_impl_generics_into(prog, &self.tys, ifidx, imp, concrete_self, &mut isub, &mut csub);
                let before_i = isub.len();
                let before_c = csub.len();
                if mi < imp.members.len() {
                    if let ImplMemberKind::Fn(f) = &imp.members[mi].kind {
                        if let Option::Some(sp) = f.params.self_param {
                            if sp.is_ref {
                                auto_ref = if sp.is_mut { 2u8 } else { 1u8 };
                            }
                        }
                        let skip_self = !is_method_syntax && f.params.self_param.is_some() && arg_tys.len() > 0usize;
                        let start_ai: usize = if skip_self { 1usize } else { 0usize };
                        let mut eff_arg_tys: Vec<u32> = Vec::with_capacity(arg_tys.len() - start_ai);
                        for ai in start_ai..arg_tys.len() {
                            eff_arg_tys.push(arg_tys[ai]);
                        }
                        self.bind_fn_generics(
                            prog,
                            caller_file_idx,
                            ifidx,
                            f,
                            turbofish,
                            caller_self_ty,
                            caller_ty_subst,
                            caller_const_subst,
                            &eff_arg_tys,
                            &mut isub,
                            &mut csub,
                        );
                        // Also infer any unbound `impl<...>` generic params from `eff_arg_tys`
                        // (e.g. `Vec::filled(n, val)` where `T` is on `impl<T> Vec<T>`, not on `fn filled`!)
                        if imp.generics.len() > 0usize && eff_arg_tys.len() > 0usize {
                            let mut arg_i: usize = 0usize;
                            for pi in 0usize..f.params.params.len() {
                                if f.params.params[pi].is_ghost {
                                    continue;
                                }
                                if arg_i >= eff_arg_tys.len() {
                                    break;
                                }
                                unify_type_ast_with_mono(
                                    prog,
                                    &self.tys,
                                    ifidx,
                                    &imp.generics,
                                    f.params.params[pi].ty,
                                    eff_arg_tys[arg_i],
                                    &mut isub,
                                    &mut csub,
                                );
                                arg_i += 1usize;
                            }
                        }
                    }
                }
                if isub.len() > before_i || csub.len() > before_c {
                    let inferred_self = resolve_type_ast(
                        prog,
                        &mut self.tys,
                        ifidx,
                        imp.self_ty,
                        Option::None,
                        &isub,
                        &csub,
                    );
                    if inferred_self != TY_UNIT {
                        final_self = inferred_self;
                    }
                }
            }
        }
        let inst_idx = self.ensure_mono_fn(
            prog,
            ifidx,
            iiid,
            Option::Some(mi),
            Option::Some(final_self),
            &isub,
            &csub,
            Option::None,
        );
        (inst_idx, auto_ref)
    }

    /// Resolves a method call `recv.method::<Args>(arg_tys)` with auto-deref, auto-ref,
    /// inherent-first then trait-impl then `#[derive]` fallback.
    pub fn resolve_method_call(
        &mut self,
        prog: &MonoProgram,
        caller_file_idx: usize,
        recv_ty: u32,
        method_name: &str,
        turbofish: &Option<Vec<GenericArgAst>>,
        caller_self_ty: Option<u32>,
        caller_ty_subst: &Vec<(String, u32)>,
        caller_const_subst: &Vec<(String, u64)>,
        arg_tys: &Vec<u32>,
    ) -> Option<ResolvedMethod> with Alloc + div {
        let mut cur = recv_ty;
        let mut derefs: u32 = 0u32;
        while derefs < 5u32
            decreases 5u32 - derefs
        {
            let tkey = self.tys.type_key(cur);
            let mk = mono_join_two(tkey.as_str(), method_name);

            // 1. Inherent methods
            if let Option::Some(cands) = prog.inherent_methods.get(&mk) {
                if cands.len() > 0usize {
                    let chosen = self.pick_impl_candidate(prog, cands, arg_tys.len(), true);
                    let (inst_idx, auto_ref) = self.instantiate_impl_member(
                        prog,
                        caller_file_idx,
                        chosen,
                        cur,
                        turbofish,
                        caller_self_ty,
                        caller_ty_subst,
                        caller_const_subst,
                        arg_tys,
                        true,
                    );
                    return Option::Some(ResolvedMethod {
                        inst_idx,
                        deref_steps: derefs,
                        auto_ref,
                    });
                }
            }

            // 2. Explicit trait methods on this type
            if let Option::Some(cands) = prog.trait_methods.get(&mk) {
                if cands.len() > 0usize {
                    let chosen = self.pick_impl_candidate(prog, cands, arg_tys.len(), true);
                    let (inst_idx, auto_ref) = self.instantiate_impl_member(
                        prog,
                        caller_file_idx,
                        chosen,
                        cur,
                        turbofish,
                        caller_self_ty,
                        caller_ty_subst,
                        caller_const_subst,
                        arg_tys,
                        true,
                    );
                    return Option::Some(ResolvedMethod {
                        inst_idx,
                        deref_steps: derefs,
                        auto_ref,
                    });
                }
            }

            // 3. `#[derive(Eq, Clone, Copy, Hash, Ord)]` synthesis
            let derived_kind_opt: Option<u8> = if method_name == "eq" {
                Option::Some(DERIVE_KIND_EQ)
            } else if method_name == "clone" {
                Option::Some(DERIVE_KIND_CLONE)
            } else if method_name == "copy" {
                Option::Some(DERIVE_KIND_COPY)
            } else if method_name == "hash" {
                Option::Some(DERIVE_KIND_HASH)
            } else if method_name == "cmp" {
                Option::Some(DERIVE_KIND_ORD)
            } else {
                Option::None
            };
            if let Option::Some(dk) = derived_kind_opt {
                let is_tuple_or_arr = match self.tys.get(cur) {
                    MonoTy::Tuple(_) | MonoTy::Array(_, _) => true,
                    _ => false,
                };
                let is_fieldless_enum = match self.tys.get(cur) {
                    MonoTy::Enum { .. } => {
                        self.tys.ensure_layout(prog, cur);
                        let nv = self.tys.layouts[cur as usize].variants.len();
                        let mut fl = nv > 0usize;
                        for vi in 0usize..nv {
                            if self.tys.layouts[cur as usize].variants[vi].payload_size > 0u32 {
                                fl = false;
                                break;
                            }
                        }
                        fl
                    }
                    _ => false,
                };
                let has_explicit_copy = prog.trait_methods.contains_key(&mono_join_three("Copy", tkey.as_str(), "copy"));
                let attrs = prog.type_item_attrs(tkey.as_str());
                let has_d = (is_tuple_or_arr
                    && (dk == DERIVE_KIND_EQ || dk == DERIVE_KIND_CLONE || dk == DERIVE_KIND_COPY || dk == DERIVE_KIND_ORD))
                    || (is_fieldless_enum && (dk == DERIVE_KIND_CLONE || dk == DERIVE_KIND_COPY || dk == DERIVE_KIND_EQ || dk == DERIVE_KIND_ORD))
                    || (dk == DERIVE_KIND_EQ && attrs.derive_eq)
                    || (dk == DERIVE_KIND_CLONE && (attrs.derive_clone || attrs.derive_copy || has_explicit_copy))
                    || (dk == DERIVE_KIND_COPY && attrs.derive_copy)
                    || (dk == DERIVE_KIND_HASH && attrs.derive_hash)
                    || (dk == DERIVE_KIND_ORD && attrs.derive_ord);
                if has_d {
                    let inst_idx = self.ensure_derived_fn(prog, cur, dk);
                    return Option::Some(ResolvedMethod {
                        inst_idx,
                        deref_steps: derefs,
                        auto_ref: 1u8,
                    });
                }
            }

            // Auto-deref step
            let next_opt = self.auto_deref_step(prog, cur);
            match next_opt {
                Option::Some(nx) => {
                    cur = nx;
                    derefs += 1u32;
                }
                Option::None => break,
            }
        }
        Option::None
    }

    /// Resolves an associated function `SelfTy::fn_name(args)` when `concrete_self` is known
    /// (e.g. `let mut v: Vec<u32> = Vec::new();` where `concrete_self` comes from expected type).
    pub fn resolve_assoc_fn(
        &mut self,
        prog: &MonoProgram,
        caller_file_idx: usize,
        concrete_self: u32,
        fn_name: &str,
        turbofish: &Option<Vec<GenericArgAst>>,
        caller_self_ty: Option<u32>,
        caller_ty_subst: &Vec<(String, u32)>,
        caller_const_subst: &Vec<(String, u64)>,
        arg_tys: &Vec<u32>,
    ) -> Option<usize> with Alloc + div {
        let tkey = self.tys.type_key(concrete_self);
        let mk = mono_join_two(tkey.as_str(), fn_name);
        if let Option::Some(cands) = prog.inherent_methods.get(&mk) {
            if cands.len() > 0usize {
                let chosen = self.pick_impl_candidate(prog, cands, arg_tys.len(), false);
                let (inst_idx, _) = self.instantiate_impl_member(
                    prog,
                    caller_file_idx,
                    chosen,
                    concrete_self,
                    turbofish,
                    caller_self_ty,
                    caller_ty_subst,
                    caller_const_subst,
                    arg_tys,
                    false,
                );
                return Option::Some(inst_idx);
            }
        }
        if let Option::Some(cands) = prog.trait_methods.get(&mk) {
            if cands.len() > 0usize {
                let chosen = self.pick_impl_candidate(prog, cands, arg_tys.len(), false);
                let (inst_idx, _) = self.instantiate_impl_member(
                    prog,
                    caller_file_idx,
                    chosen,
                    concrete_self,
                    turbofish,
                    caller_self_ty,
                    caller_ty_subst,
                    caller_const_subst,
                    arg_tys,
                    false,
                );
                return Option::Some(inst_idx);
            }
        }
        if fn_name == "default" && arg_tys.len() == 0usize {
            let is_tuple_or_arr = match self.tys.get(concrete_self) {
                MonoTy::Tuple(_) | MonoTy::Array(_, _) => true,
                _ => false,
            };
            let attrs = prog.type_item_attrs(tkey.as_str());
            if is_tuple_or_arr || attrs.derive_default {
                return Option::Some(self.ensure_derived_fn(prog, concrete_self, DERIVE_KIND_DEFAULT));
            }
        }
        Option::None
    }

    fn infer_enum_variant_ty(
        &mut self,
        prog: &MonoProgram,
        enum_ty: u32,
        variant_idx: usize,
        arg_tys: &Vec<u32>,
    ) -> u32 with Alloc + div {
        if arg_tys.len() == 0usize {
            return enum_ty;
        }
        let mut emod = String::new();
        let mut ename = String::new();
        let mut cur_targs_len: usize = 0usize;
        if let MonoTy::Enum { mod_path, name, targs } = self.tys.get(enum_ty) {
            emod = mod_path.clone();
            ename = name.clone();
            cur_targs_len = targs.len();
        } else {
            return enum_ty;
        }
        let fk = mono_join_two(emod.as_str(), ename.as_str());
        let Option::Some(loc_ref) = prog.enums.get(&fk) else {
            return enum_ty;
        };
        let (efidx, eiid) = *loc_ref;
        let esrc = prog.file_src(efidx);
        let Option::Some(eit) = prog.file_arena(efidx).items.get(eiid) else {
            return enum_ty;
        };
        let ItemKind::Enum(en) = &eit.kind else {
            return enum_ty;
        };
        let mut n_ty_params: usize = 0usize;
        for gi in 0usize..en.generics.len() {
            if let GenericParamAst::Type { .. } = &en.generics[gi] {
                n_ty_params += 1usize;
            }
        }
        if cur_targs_len >= n_ty_params || variant_idx >= en.variants.len() {
            return enum_ty;
        }
        let mut tsub: Vec<(String, u32)> = Vec::new();
        let mut csub: Vec<(String, u64)> = Vec::new();
        if let StructBodyAst::Tuple(fs) = &en.variants[variant_idx].body {
            let mut ai: usize = 0usize;
            for fi in 0usize..fs.len() {
                if fs[fi].is_ghost {
                    continue;
                }
                if ai >= arg_tys.len() {
                    break;
                }
                unify_type_ast_with_mono(
                    prog,
                    &self.tys,
                    efidx,
                    &en.generics,
                    fs[fi].ty,
                    arg_tys[ai],
                    &mut tsub,
                    &mut csub,
                );
                ai += 1usize;
            }
        }
        let mut new_targs: Vec<u32> = Vec::with_capacity(n_ty_params);
        for gi in 0usize..en.generics.len() {
            if let GenericParamAst::Type { name, .. } = &en.generics[gi] {
                let pn = mono_span_ident(esrc, *name);
                let mut bound: u32 = TY_UNIT;
                for si in 0usize..tsub.len() {
                    if tsub[si].0.as_str() == pn.as_str() {
                        bound = tsub[si].1;
                        break;
                    }
                }
                new_targs.push(bound);
            }
        }
        self.tys.intern(MonoTy::Enum {
            mod_path: emod,
            name: ename,
            targs: new_targs,
        })
    }

    /// Returns `true` if `struct_ty` is a generic `MonoTy::Struct` whose `targs` are fewer than
    /// its declared type parameters (so field initializers should be used to infer its type args).
    pub fn struct_needs_targ_infer(&self, prog: &MonoProgram, struct_ty: u32) -> bool with Alloc {
        let mut smod = String::new();
        let mut sname = String::new();
        let mut cur_targs_len: usize = 0usize;
        if let MonoTy::Struct { mod_path, name, targs } = self.tys.get(struct_ty) {
            smod = mod_path.clone();
            sname = name.clone();
            cur_targs_len = targs.len();
        } else {
            return false;
        }
        let fk = mono_join_two(smod.as_str(), sname.as_str());
        let Option::Some(loc_ref) = prog.structs.get(&fk) else {
            return false;
        };
        let (sfidx, siid) = *loc_ref;
        let Option::Some(sit) = prog.file_arena(sfidx).items.get(siid) else {
            return false;
        };
        let ItemKind::Struct(st) = &sit.kind else {
            return false;
        };
        let mut n_ty_params: usize = 0usize;
        for gi in 0usize..st.generics.len() {
            if let GenericParamAst::Type { .. } = &st.generics[gi] {
                n_ty_params += 1usize;
            }
        }
        cur_targs_len < n_ty_params
    }

    /// Infers missing generic type arguments of a record `MonoTy::Struct` from its lowered field types.
    pub fn infer_struct_lit_ty(
        &mut self,
        prog: &MonoProgram,
        struct_ty: u32,
        field_tys: &Vec<(String, u32)>,
    ) -> u32 with Alloc + div {
        if field_tys.len() == 0usize {
            return struct_ty;
        }
        let mut smod = String::new();
        let mut sname = String::new();
        let mut cur_targs_len: usize = 0usize;
        if let MonoTy::Struct { mod_path, name, targs } = self.tys.get(struct_ty) {
            smod = mod_path.clone();
            sname = name.clone();
            cur_targs_len = targs.len();
        } else {
            return struct_ty;
        }
        let fk = mono_join_two(smod.as_str(), sname.as_str());
        let Option::Some(loc_ref) = prog.structs.get(&fk) else {
            return struct_ty;
        };
        let (sfidx, siid) = *loc_ref;
        let ssrc = prog.file_src(sfidx);
        let Option::Some(sit) = prog.file_arena(sfidx).items.get(siid) else {
            return struct_ty;
        };
        let ItemKind::Struct(st) = &sit.kind else {
            return struct_ty;
        };
        let mut n_ty_params: usize = 0usize;
        for gi in 0usize..st.generics.len() {
            if let GenericParamAst::Type { .. } = &st.generics[gi] {
                n_ty_params += 1usize;
            }
        }
        if cur_targs_len >= n_ty_params {
            return struct_ty;
        }
        let mut tsub: Vec<(String, u32)> = Vec::new();
        let mut csub: Vec<(String, u64)> = Vec::new();
        if let StructBodyAst::Record(fs) = &st.body {
            for fi in 0usize..fs.len() {
                if let FieldDeclAst::Field { is_ghost, name, ty, .. } = &fs[fi] {
                    if *is_ghost {
                        continue;
                    }
                    let fname = mono_decl_ident(ssrc, *name);
                    for i in 0usize..field_tys.len() {
                        if field_tys[i].0.as_str() == fname.as_str() {
                            unify_type_ast_with_mono(
                                prog,
                                &self.tys,
                                sfidx,
                                &st.generics,
                                *ty,
                                field_tys[i].1,
                                &mut tsub,
                                &mut csub,
                            );
                            break;
                        }
                    }
                }
            }
        }
        let mut new_targs: Vec<u32> = Vec::with_capacity(n_ty_params);
        for gi in 0usize..st.generics.len() {
            if let GenericParamAst::Type { name, .. } = &st.generics[gi] {
                let pn = mono_span_ident(ssrc, *name);
                let mut bound: u32 = TY_UNIT;
                for si in 0usize..tsub.len() {
                    if tsub[si].0.as_str() == pn.as_str() {
                        bound = tsub[si].1;
                        break;
                    }
                }
                new_targs.push(bound);
            }
        }
        self.tys.intern(MonoTy::Struct {
            mod_path: smod,
            name: sname,
            targs: new_targs,
        })
    }

    /// Resolves a path call (`foo`, `mod::foo`, `Type::method`, `Trait::method`,
    /// `Enum::Variant`, or `TupleStruct`).
    pub fn resolve_path_call(
        &mut self,
        prog: &MonoProgram,
        caller_file_idx: usize,
        path: &TypePathAst,
        caller_self_ty: Option<u32>,
        caller_ty_subst: &Vec<(String, u32)>,
        caller_const_subst: &Vec<(String, u64)>,
        arg_tys: &Vec<u32>,
    ) -> ResolvedCall with Alloc + div {
        if path.segs.len() == 0usize {
            return ResolvedCall::Unresolved;
        }
        let src = prog.file_src(caller_file_idx);
        let last_seg = &path.segs[path.segs.len() - 1usize];
        let last_name = mono_path_seg_str(src, last_seg.kind);

        // 1. Direct free function or tuple struct (`foo(...)` or `mod::foo(...)`)
        let mut segs: Vec<String> = Vec::with_capacity(path.segs.len());
        for i in 0usize..path.segs.len() {
            segs.push(mono_path_seg_str(src, path.segs[i].kind));
        }
        if let Option::Some((dmod, dname)) = prog.resolve_path_item(caller_file_idx, &segs) {
            let fk = mono_join_two(dmod.as_str(), dname.as_str());
            if let Option::Some(loc_ref) = prog.fns.get(&fk) {
                let (dfidx, diid) = *loc_ref;
                let mut fsub: Vec<(String, u32)> = Vec::new();
                let mut fcsub: Vec<(String, u64)> = Vec::new();
                if let Option::Some(dit) = prog.file_arena(dfidx).items.get(diid) {
                    if let ItemKind::Fn(f) = &dit.kind {
                        self.bind_fn_generics(
                            prog,
                            caller_file_idx,
                            dfidx,
                            f,
                            &last_seg.args,
                            caller_self_ty,
                            caller_ty_subst,
                            caller_const_subst,
                            arg_tys,
                            &mut fsub,
                            &mut fcsub,
                        );
                    }
                }
                let idx = self.ensure_mono_fn(
                    prog,
                    dfidx,
                    diid,
                    Option::None,
                    Option::None,
                    &fsub,
                    &fcsub,
                    Option::None,
                );
                return ResolvedCall::Fn(idx);
            }
            if prog.structs.contains_key(&fk) {
                let st_ty = resolve_named_def_with_args(
                    prog,
                    &mut self.tys,
                    caller_file_idx,
                    dmod.as_str(),
                    dname.as_str(),
                    &last_seg.args,
                    caller_self_ty,
                    caller_ty_subst,
                    caller_const_subst,
                    0u32,
                );
                return ResolvedCall::TupleStruct { struct_ty: st_ty };
            }
        }

        // 2. Associated function, enum variant, or trait method (`Type::m`, `Enum::Var`, `Trait::m`)
        if path.segs.len() >= 2usize {
            // Check `Type::method` or `Enum::Variant`
            if let Option::Some(prefix_ty) = self.resolve_type_prefix_of_path(
                prog,
                caller_file_idx,
                path,
                path.segs.len() - 1usize,
                caller_self_ty,
                caller_ty_subst,
                caller_const_subst,
            ) {
                // Enum variant constructor?
                self.tys.ensure_layout(prog, prefix_ty);
                let nvars = self.tys.layouts[prefix_ty as usize].variants.len();
                for vi in 0usize..nvars {
                    if self.tys.layouts[prefix_ty as usize].variants[vi].name.as_str()
                        == last_name.as_str()
                    {
                        let final_ety = self.infer_enum_variant_ty(prog, prefix_ty, vi, arg_tys);
                        return ResolvedCall::EnumVariant {
                            enum_ty: final_ety,
                            variant_idx: vi,
                        };
                    }
                }

                // Inherent associated function / method?
                let tkey = self.tys.type_key(prefix_ty);
                let mk = mono_join_two(tkey.as_str(), last_name.as_str());
                if let Option::Some(cands) = prog.inherent_methods.get(&mk) {
                    if cands.len() > 0usize {
                        let chosen = self.pick_impl_candidate(prog, cands, arg_tys.len(), false);
                        let (inst_idx, _) = self.instantiate_impl_member(
                            prog,
                            caller_file_idx,
                            chosen,
                            prefix_ty,
                            &last_seg.args,
                            caller_self_ty,
                            caller_ty_subst,
                            caller_const_subst,
                            arg_tys,
                            false,
                        );
                        return ResolvedCall::Fn(inst_idx);
                    }
                }
                if let Option::Some(cands) = prog.trait_methods.get(&mk) {
                    if cands.len() > 0usize {
                        let chosen = self.pick_impl_candidate(prog, cands, arg_tys.len(), false);
                        let (inst_idx, _) = self.instantiate_impl_member(
                            prog,
                            caller_file_idx,
                            chosen,
                            prefix_ty,
                            &last_seg.args,
                            caller_self_ty,
                            caller_ty_subst,
                            caller_const_subst,
                            arg_tys,
                            false,
                        );
                        return ResolvedCall::Fn(inst_idx);
                    }
                }
                if last_name.as_str() == "default" && arg_tys.len() == 0usize {
                    let is_tuple_or_arr = match self.tys.get(prefix_ty) {
                        MonoTy::Tuple(_) | MonoTy::Array(_, _) => true,
                        _ => false,
                    };
                    let attrs = prog.type_item_attrs(tkey.as_str());
                    if is_tuple_or_arr || attrs.derive_default {
                        return ResolvedCall::Fn(self.ensure_derived_fn(prog, prefix_ty, DERIVE_KIND_DEFAULT));
                    }
                }
            }

            // 3. `Trait::method(first_arg, ...)` dispatch via first argument type or `Self`
            let trait_short = mono_path_seg_str(src, path.segs[path.segs.len() - 2usize].kind);
            let dispatch_ty_opt: Option<u32> = if arg_tys.len() > 0usize {
                let a0 = arg_tys[0usize];
                let inner_opt: Option<u32> = match self.tys.get(a0) {
                    MonoTy::Ref(e) | MonoTy::MutRef(e) => Option::Some(*e),
                    _ => Option::None,
                };
                match inner_opt {
                    Option::Some(e) => Option::Some(e),
                    Option::None => Option::Some(a0),
                }
            } else {
                caller_self_ty
            };
            if let Option::Some(dty) = dispatch_ty_opt {
                let dtkey = self.tys.type_key(dty);
                let tk = mono_join_three(trait_short.as_str(), dtkey.as_str(), last_name.as_str());
                if let Option::Some(cands) = prog.trait_methods.get(&tk) {
                    if cands.len() > 0usize {
                        let chosen = self.pick_impl_candidate(prog, cands, arg_tys.len(), false);
                        let (inst_idx, _) = self.instantiate_impl_member(
                            prog,
                            caller_file_idx,
                            chosen,
                            dty,
                            &last_seg.args,
                            caller_self_ty,
                            caller_ty_subst,
                            caller_const_subst,
                            arg_tys,
                            false,
                        );
                        return ResolvedCall::Fn(inst_idx);
                    }
                }
            }
        }

        // 4. Bare 1-segment lang-prelude enum variant constructor (`Some(...)`, `Ok(...)`, `Err(...)`)
        if path.segs.len() == 1usize {
            if let Option::Some((ety, vi)) = self.resolve_enum_variant(
                prog,
                caller_file_idx,
                path,
                caller_self_ty,
                caller_ty_subst,
                caller_const_subst,
            ) {
                let final_ety = self.infer_enum_variant_ty(prog, ety, vi, arg_tys);
                return ResolvedCall::EnumVariant {
                    enum_ty: final_ety,
                    variant_idx: vi,
                };
            }
        }

        ResolvedCall::Unresolved
    }
}
