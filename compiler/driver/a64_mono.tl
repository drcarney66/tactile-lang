//! multi-crate O(1) symbol/import/method/trait/const/prim/ffi resolver, exact C-aligned
//! concrete type layout engine (`MonoTyArena`), and reachability-driven monomorphization worklist
//! (`MonoWorklist`) (`compiler/driver/a64_mono.tl`).
//!
//! Zero `'a` lifetimes, zero hardcoded compiler/test names, zero quadratic scans, and zero double
//! parsing of workspace files (reuses `LoadedWorkspace`'s parsed `AstArena`s directly).

use crate::workspace::{
    LoadedWorkspace, is_manifest_path, load_workspace, path_basename, path_dirname, path_join,
    path_normalize, note_syntax_error, workspace_syntax_error,
};
use crate::mono_text::{
    checked_key, mono_join_segs, mono_join_three, mono_join_two, mono_now_ns, mono_sanitize_sym_part,
    mono_slice_string, mono_split_path, mono_unquote_str_lit,
};
use compiler::front::const_int::{int_binop, int_canon, int_fits, int_method, int_method_takes_arg, int_neg, int_not};
use compiler::front::lex::{FileId, IntSuffix, LexErr, LexOutput, Span, lex};
use compiler::front::parse::{
    AstArena, AstFile, AttrArgAst, AttrAst, BinOp, ConstArgAst, ConstItem, DeclIdent, ExprId, ExprKind,
    FieldDeclAst, FnItem, GenericArgAst, GenericParamAst, ImplItem, ImplMemberKind, Item, ItemId,
    ItemKind, LitAst, ParseErr, Parser, PathSegKind, QuotePayload, RetTypeAst, StmtKind, StructBodyAst,
    TraitMemberKind, TypeId, TypeKind,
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
use std::tools::blake3::hash as blake3_hash;

// ---- String, Span, Path, & Alignment Helpers --------------------------------------------------------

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

/// A loaded workspace and the checker's answer for each path written in it (`checker_names`).
pub struct Checked {
    pub ws: LoadedWorkspace,
    pub names: HashMap<String, (String, String)>,
}

impl Drop for Checked {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let Checked { ws, names } = self;
        let _ = (ws, names);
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
    /// `type::method` for each default method of a trait the type implements.
    pub default_methods: HashMap<String, bool>,
    /// The name of every module-level `const`.
    pub const_names: HashMap<String, bool>,
    /// `module::name` for each `use` that was not followed and may bring in a constant, and
    /// `module::*` for each such glob.
    pub unresolved_uses: HashMap<String, bool>,
    /// The checker's answer for each written path (`checker_names`); `None` in the seed compiler.
    pub checked: Option<HashMap<String, (String, String)>>,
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
            default_methods,
            const_names,
            unresolved_uses,
            checked,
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
            default_methods,
            const_names,
            unresolved_uses,
            checked,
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

    /// True when `method` of the type `type_key` names two functions: an inherent one, which method
    /// syntax takes, and a trait's or a derived one, which a call on a type parameter means.
    pub fn method_is_shadowed(&self, type_key: &str, method: &str) -> bool with Alloc {
        let k = mono_join_two(type_key, method);
        if !self.inherent_methods.contains_key(&k) {
            return false;
        }
        // A trait impl's method or default, also through a blanket impl (keyed `_`).
        let blanket = mono_join_two("_", method);
        if self.trait_methods.contains_key(&k) || self.trait_methods.contains_key(&blanket)
            || self.default_methods.contains_key(&k) || self.default_methods.contains_key(&blanket)
        {
            return true;
        }
        let attrs = self.type_item_attrs(type_key);
        let cloned = attrs.derive_clone || attrs.derive_copy;
        (method == "eq" && attrs.derive_eq)
            || (method == "cmp" && attrs.derive_ord)
            || ((method == "clone" || method == "clone_from") && cloned)
            || ((method == "hash" || method == "hash_slice") && attrs.derive_hash)
    }

    /// Whether a `use` that was not followed may make `name` a constant in `file_idx`.
    pub fn may_import_const(&self, file_idx: usize, name: &str) -> bool with Alloc {
        if file_idx >= self.files.len() {
            return false;
        }
        let mod_path = self.files[file_idx].mod_path.as_str();
        self.unresolved_uses.contains_key(&mono_join_two(mod_path, name))
            || (self.const_names.contains_key(&String::from_str(name))
                && self.unresolved_uses.contains_key(&mono_join_two(mod_path, "*")))
    }

    pub fn has_drop_impl(&self, type_key: &str) -> bool with Alloc {
        let k = mono_join_three("Drop", type_key, "drop");
        self.trait_methods.contains_key(&k)
    }

    /// Whether the type `type_key` has an impl of `trait_name` with `method`.
    pub fn has_trait_method(&self, trait_name: &str, type_key: &str, method: &str) -> bool with Alloc {
        self.trait_methods.contains_key(&mono_join_three(trait_name, type_key, method))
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

    /// The checker's `(module, name)` for the path `segs` written in `file_idx`, when this program
    /// has the checker's answers and checks that file.
    fn checked_target(&self, file_idx: usize, segs: &Vec<String>) -> Option<Option<(String, String)>> with Alloc {
        let Option::Some(table) = &self.checked else { return Option::None; };
        let mf = &self.files[file_idx];
        if mf.is_extra {
            return Option::None;
        }
        match table.get(&checked_key(mf.mod_path.as_str(), segs)) {
            Option::Some(t) => Option::Some(Option::Some((t.0.clone(), t.1.clone()))),
            Option::None => Option::Some(Option::None),
        }
    }

    /// The module of the law `segs` would name from `file_idx`.
    pub fn law_module(&self, file_idx: usize, segs: &Vec<String>) -> Option<String> with Alloc {
        match self.checked_target(file_idx, segs) {
            Option::Some(found) => match found {
                Option::Some(t) => Option::Some(t.0.clone()),
                Option::None => Option::None,
            },
            Option::None => self.resolve_mod_segs(file_idx, segs, segs.len() - 1usize),
        }
    }

    /// Resolves a single identifier `name` inside `file_idx` to `(canonical_mod_path, canonical_item_name)`.
    pub fn resolve_local_or_imported(&self, file_idx: usize, name: &str) -> Option<(String, String)> with Alloc {
        if file_idx >= self.files.len() {
            return Option::None;
        }
        let mf = &self.files[file_idx];
        let local_key = mono_join_two(mf.mod_path.as_str(), name);
        let mut one: Vec<String> = Vec::with_capacity(1usize);
        one.push(String::from_str(name));
        // Where `resolve.tl` leaves a name to `types.tl`'s lookup by name, the file's items and `use`s
        // below stand in for it.
        if let Option::Some(Option::Some(t)) = self.checked_target(file_idx, &one) {
            return Option::Some((t.0.clone(), t.1.clone()));
        }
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

    /// `resolve_path_item` inside an instance with type parameters `sub`: one of them shadows a
    /// module of its name, so `T::f` is never that module's `f`.
    pub fn resolve_path_item_under(&self, sub: &Vec<(String, u32)>, file_idx: usize, segs: &Vec<String>) -> Option<(String, String)>
        with Alloc
    {
        if segs.len() >= 2usize && segs[0usize].as_str() != "Self" {
            for i in 0usize..sub.len() {
                if sub[i].0.as_str() == segs[0usize].as_str() {
                    return Option::None;
                }
            }
        }
        self.resolve_path_item(file_idx, segs)
    }

    /// Resolves a multi-segment path `segs` inside `file_idx` to `(canonical_mod_path, canonical_item_name)`.
    pub fn resolve_path_item(&self, file_idx: usize, segs: &Vec<String>) -> Option<(String, String)> with Alloc {
        if segs.len() == 0usize {
            return Option::None;
        }
        if segs.len() == 1usize {
            return self.resolve_local_or_imported(file_idx, segs[0usize].as_str());
        }
        if let Option::Some(found) = self.checked_target(file_idx, segs) {
            let Option::Some(t) = found else { return Option::None; };
            if self.has_any_item(&mono_join_two(t.0.as_str(), t.1.as_str())) {
                return Option::Some((t.0.clone(), t.1.clone()));
            }
            return Option::None;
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
    let mut first_error = String::new();
    let lex_res: Result<LexOutput, LexErr> = handle {
        let out = handle {
            lex(file_id, src_digest.copy(), src_bytes)
        } with {
            Diag::report(d) => {
                if d.severity == DiagSeverity::Error {
                    note_syntax_error(&mut first_error, abs_path, src_bytes, &d);
                }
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
                    parser.parse_source_file(&mut arena, src_bytes)
                } with {
                    Diag::report(d) => {
                        if d.severity == DiagSeverity::Error {
                            note_syntax_error(&mut first_error, abs_path, src_bytes, &d);
                        }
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
    if !first_error.is_empty() {
        let mut msg = String::from_str("syntax error: ");
        msg.push_str(first_error.as_str());
        return Result::Err(msg);
    }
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
            let _ = prog.const_names.insert(item_name.clone(), true);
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

/// The items a `comptime` expander returns, when reading them off needs no evaluation: its body is
/// `Result::Ok(quote { .. })` after nothing but `Steps::tick` calls.
fn comptime_quoted_items(src: &str, arena: &AstArena, fn_id: ItemId) -> Option<IdRange<Item>> with Alloc + div {
    let Option::Some(it) = arena.items.get(fn_id) else { return Option::None; };
    let ItemKind::Fn(f) = &it.kind else { return Option::None; };
    let Option::Some(bid) = f.body else { return Option::None; };
    let Option::Some(blk) = arena.blocks.get(bid) else { return Option::None; };
    for si in 0u32..blk.stmts.len() {
        let Option::Some(st) = arena.stmts.get(blk.stmts.at(si)) else { return Option::None; };
        let StmtKind::Expr { expr, .. } = &st.kind else { return Option::None; };
        let Option::Some(e) = arena.exprs.get(*expr) else { return Option::None; };
        let ExprKind::Call { callee, .. } = &e.kind else { return Option::None; };
        let Option::Some(ce) = arena.exprs.get(*callee) else { return Option::None; };
        let ExprKind::Path(tp) = &ce.kind else { return Option::None; };
        if tp.segs.len() != 2usize { return Option::None; }
        if mono_path_seg_str(src, tp.segs[0usize].kind).as_str() != "Steps" { return Option::None; }
        if mono_path_seg_str(src, tp.segs[1usize].kind).as_str() != "tick" { return Option::None; }
    }
    let Option::Some(tail) = blk.tail else { return Option::None; };
    let Option::Some(e) = arena.exprs.get(tail) else { return Option::None; };
    let ExprKind::Call { callee, args } = &e.kind else { return Option::None; };
    let Option::Some(ce) = arena.exprs.get(*callee) else { return Option::None; };
    let ExprKind::Path(tp) = &ce.kind else { return Option::None; };
    if args.len() != 1usize || tp.segs.len() == 0usize { return Option::None; }
    if mono_path_seg_str(src, tp.segs[tp.segs.len() - 1usize].kind).as_str() != "Ok" { return Option::None; }
    let Option::Some(q) = arena.exprs.get(args[0usize].expr) else { return Option::None; };
    let ExprKind::Quote { payload, .. } = &q.kind else { return Option::None; };
    let QuotePayload::Items(items) = payload else { return Option::None; };
    Option::Some(*items)
}

/// `comptime f(..);` items. This back end runs no expander: of what `f` quotes it takes the `const`s with
/// a literal value, and every other stamped name stays unresolved and is refused where it is used.
fn index_comptime_consts(prog: &mut MonoProgram) with Alloc + div {
    let mut found: Vec<(String, usize, ItemId)> = Vec::new();
    for fidx in 0usize..prog.files.len() {
        let items = prog.files[fidx].items;
        for i in 0u32..items.len() {
            let Option::Some(it) = prog.file_arena(fidx).items.get(items.at(i)) else { continue; };
            let ItemKind::Comptime(ct) = &it.kind else { continue; };
            let mut segs: Vec<String> = Vec::with_capacity(ct.callee.segs.len());
            for si in 0usize..ct.callee.segs.len() {
                segs.push(mono_path_seg_str(prog.file_src(fidx), ct.callee.segs[si].kind));
            }
            let Option::Some((m, n)) = prog.resolve_path_item(fidx, &segs) else { continue; };
            let Option::Some((cf, ci)) = prog.fns.get(&mono_join_two(m.as_str(), n.as_str())) else { continue; };
            let src = prog.file_src(*cf);
            let arena = prog.file_arena(*cf);
            let Option::Some(quoted) = comptime_quoted_items(src, arena, *ci) else { continue; };
            for qi in 0u32..quoted.len() {
                let qid = quoted.at(qi);
                let Option::Some(q) = arena.items.get(qid) else { continue; };
                let ItemKind::Const(c) = &q.kind else { continue; };
                let Option::Some(v) = arena.exprs.get(c.value) else { continue; };
                let ExprKind::Lit(_) = &v.kind else { continue; };
                let name = mono_decl_ident(src, c.name);
                if !name.is_empty() {
                    let key = mono_join_two(prog.files[fidx].mod_path.as_str(), name.as_str());
                    found.push((key, *cf, qid));
                }
            }
        }
    }
    for i in 0usize..found.len() {
        if !prog.has_any_item(&found[i].0) {
            let _ = prog.consts.insert(found[i].0.clone(), (found[i].1, found[i].2));
        }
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
    record_unresolved_uses(prog, pending);
}

/// Notes the `use`s no resolution followed, which may still have brought a constant into scope.
fn record_unresolved_uses(prog: &mut MonoProgram, pending: &Vec<PendingUse>) with Alloc {
    for ui in 0usize..pending.len() {
        let pu = &pending[ui];
        if pu.segs.len() == 0usize {
            continue;
        }
        let missed = if pu.is_glob {
            let known = match prog.resolve_mod_segs(pu.file_idx, &pu.segs, pu.segs.len()) {
                Option::Some(target) => prog.mod_to_file.contains_key(&target),
                Option::None => false,
            };
            !known
        } else {
            !prog.files[pu.file_idx].imports.contains_key(&pu.bound_name)
                && prog.const_names.contains_key(&pu.segs[pu.segs.len() - 1usize])
        };
        if missed {
            let name = if pu.is_glob { "*" } else { pu.bound_name.as_str() };
            let key = mono_join_two(prog.files[pu.file_idx].mod_path.as_str(), name);
            let _ = prog.unresolved_uses.insert(key, true);
        }
    }
}


/// Computes canonical `type_key` for an `impl`'s `Self` `TypeAst` (used for O(1) method tables).
pub fn impl_self_type_key(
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

/// `(trait, method)` for every method a trait declares with a body.
fn trait_default_methods(prog: &MonoProgram) -> Vec<(String, String)> with Alloc {
    let mut out: Vec<(String, String)> = Vec::new();
    for file_idx in 0usize..prog.files.len() {
        let items = prog.files[file_idx].items;
        let src = prog.file_src(file_idx);
        let arena = prog.file_arena(file_idx);
        for ii in 0u32..items.len() {
            if let Option::Some(it) = arena.items.get(items.at(ii)) {
                if let ItemKind::Trait(tr) = &it.kind {
                    for mi in 0usize..tr.members.len() {
                        if let TraitMemberKind::Fn(f) = &tr.members[mi].kind {
                            if f.body.is_some() {
                                out.push((mono_decl_ident(src, tr.name), mono_decl_ident(src, f.name)));
                            }
                        }
                    }
                }
            }
        }
    }
    out
}

/// The trait an `impl` item implements, as `module::Name`.
fn impl_trait_id(prog: &MonoProgram, file_idx: usize, iid: ItemId) -> String with Alloc {
    let Option::Some(it) = prog.file_arena(file_idx).items.get(iid) else { return String::new(); };
    let ItemKind::Impl(imp) = &it.kind else { return String::new(); };
    let Option::Some(tid) = imp.trait_ty else { return String::new(); };
    impl_self_type_key(prog, file_idx, tid, &imp.generics)
}

/// A trait's constant under `key`, which an inherent one takes over; two traits' make it name
/// no member.
fn put_trait_const(prog: &mut MonoProgram, key: String, trait_id: &str, at: (usize, ItemId, usize)) with Alloc {
    let held = match prog.assoc_consts.get(&key) {
        Option::Some(p) => Option::Some((p.0, p.1)),
        Option::None => Option::None,
    };
    let at = match held {
        Option::Some((f, i)) => {
            let other = impl_trait_id(prog, f, i);
            if other.is_empty() || other.as_str() == trait_id {
                return;
            }
            (at.0, at.1, usize::MAX)
        }
        Option::None => at,
    };
    let _ = prog.assoc_consts.insert(key, at);
}

/// Pass 2: Indexes all inherent & trait `impl` methods, associated consts, and associated types.
fn index_all_impls(prog: &mut MonoProgram) -> Option<String> with Alloc {
    let mut clash: Option<String> = Option::None;
    let n_files = prog.files.len();
    let defaults = trait_default_methods(prog);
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
            for d in 0usize..defaults.len() {
                if is_trait_impl && defaults[d].0 == trait_name {
                    let dk = mono_join_two(type_key.as_str(), defaults[d].1.as_str());
                    let _ = prog.default_methods.insert(dk, true);
                }
            }
            for k in 0usize..method_entries.len() {
                let mname = method_entries[k].0.as_str();
                let mi = method_entries[k].1;
                if is_trait_impl {
                    if !trait_name.is_empty() {
                        let tk = mono_join_three(trait_name.as_str(), type_key.as_str(), mname);
                        // The tables are keyed by the trait's name alone: two traits of one name would be mixed.
                        if let Option::Some(prev) = prog.trait_methods.get(&tk) {
                            if prev.len() > 0usize
                                && impl_trait_id(prog, prev[0usize].0, prev[0usize].1).as_str() != impl_trait_id(prog, file_idx, iid).as_str()
                            {
                                clash = Option::Some(tk.clone());
                            }
                        }
                        push_impl_method_entry(&mut prog.trait_methods, tk, (file_idx, iid, mi));
                    }
                    let fb = mono_join_two(type_key.as_str(), mname);
                    push_impl_method_entry(&mut prog.trait_methods, fb, (file_idx, iid, mi));
                } else {
                    let ik = mono_join_two(type_key.as_str(), mname);
                    push_impl_method_entry(&mut prog.inherent_methods, ik, (file_idx, iid, mi));
                }
            }
            let trait_id = if is_trait_impl { impl_trait_id(prog, file_idx, iid) } else { String::new() };
            for k in 0usize..const_entries.len() {
                let cname = const_entries[k].0.as_str();
                let mi = const_entries[k].1;
                let ck = mono_join_two(type_key.as_str(), cname);
                if !is_trait_impl {
                    // `T::C` names the inherent constant over any trait's.
                    let _ = prog.assoc_consts.insert(ck, (file_idx, iid, mi));
                    continue;
                }
                put_trait_const(prog, ck, trait_id.as_str(), (file_idx, iid, mi));
                // What `T::C` names for a generic `T`.
                let gk = mono_join_three("#trait", type_key.as_str(), cname);
                put_trait_const(prog, gk, trait_id.as_str(), (file_idx, iid, mi));
                if !trait_name.is_empty() {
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
    clash
}

/// Builds a `MonoProgram` from `manifest_path` plus an optional standalone `.tl` file.
pub fn load_mono_program_with_extra(
    manifest_path: &str,
    extra_mod_path: &str,
    extra_file_path: &str,
    checked: Option<Checked>,
) -> Result<MonoProgram, String> with World + Alloc + div {
    let (ws, checked) = match checked {
        Option::Some(c) => {
            let Checked { ws, names } = c;
            (ws, Option::Some(names))
        }
        Option::None => (load_workspace(manifest_path)?, Option::None),
    };
    if let Option::Some(msg) = workspace_syntax_error(&ws) {
        return Result::Err(msg);
    }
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
        default_methods: HashMap::with_capacity(256usize),
        const_names: HashMap::with_capacity(512usize),
        unresolved_uses: HashMap::with_capacity(64usize),
        index_us: 0u64,
        checked: Option::None,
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
    prog.checked = checked;
    index_comptime_consts(&mut prog);

    // Pass 2: Index inherent methods, trait methods, associated consts, and associated types
    if let Option::Some(key) = index_all_impls(&mut prog) {
        let mut msg = String::from_str("a64_mono: two traits of one name implement a method for one type, which this back end cannot tell apart: ");
        msg.push_str(key.as_str());
        return Result::Err(msg);
    }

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
pub fn load_mono_program(entry_manifest_or_file: &str, checked: Option<Checked>) -> Result<MonoProgram, String> with World + Alloc + div {
    if is_manifest_path(entry_manifest_or_file) {
        return load_mono_program_with_extra(entry_manifest_or_file, "", "", checked);
    }
    match discover_enclosing_manifest(entry_manifest_or_file) {
        Option::Some(manifest) => {
            load_mono_program_with_extra(manifest.as_str(), "__entry__::main", entry_manifest_or_file, checked)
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

/// The count of an array type whose length could not be evaluated.
pub const MONO_UNKNOWN_LEN: u64 = 18446744073709551615u64;

/// O(1)-interned concrete type arena + cached exact C-aligned layout engine.
pub struct MonoTyArena {
    pub ty_arena: Vec<MonoTy>,
    pub ty_intern: HashMap<String, u32>,
    pub layouts: Vec<MonoLayout>,
    /// `0` = uncomputed, `1` = in-progress (cycle guard), `2` = cached.
    pub layout_state: Vec<u8>,
    /// Set when a type is 2 GiB or more. The layouts use `u32` sizes and offsets, so they are then
    /// wrong, and both back ends refuse the program.
    pub oversized: bool,
    /// Set when a type with an array length of `MONO_UNKNOWN_LEN` is laid out.
    pub unknown_len: bool,
}

impl Drop for MonoTyArena {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let MonoTyArena { ty_arena, ty_intern, layouts, layout_state, oversized: _, unknown_len: _ } = self;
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
            oversized: false,
            unknown_len: false,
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

    /// `n` as a layout size. One past `i32::MAX` marks the arena `oversized` and reads as 0, which no
    /// later offset arithmetic can overflow.
    fn fit_bytes(&mut self, n: u64) -> u32 {
        if n > 2147483647u64 {
            self.oversized = true;
            return 0u32;
        }
        u32::truncate(n)
    }

    /// `mono_align_up` under the same bound.
    fn fit_align_up(&mut self, off: u32, align: u32) -> u32 {
        // `off` came from `fit_bytes`, so this cannot wrap for any alignment a type can have.
        self.fit_bytes(mono_align_up(off, align) as u64)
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
            if arr_count == MONO_UNKNOWN_LEN {
                self.unknown_len = true;
                return MonoLayout::empty();
            }
            self.ensure_layout(prog, elem_ty);
            let esz = self.layouts[elem_ty as usize].size;
            let eal = self.layouts[elem_ty as usize].align;
            let edrop = self.layouts[elem_ty as usize].has_drop;
            let stride = self.fit_align_up(esz, eal);
            let total = self.fit_bytes((stride as u64).saturating_mul(arr_count));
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
                    let a = self.fit_align_up(off, fal);
                    if fal > max_align {
                        max_align = fal;
                    }
                    off = self.fit_bytes((a as u64).wrapping_add(fsz as u64));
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
            let total = self.fit_align_up(off, max_align);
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
            // The checker evaluates a discriminant as an `i64`.
            let discr = match v.discr {
                Option::Some(eid) => match eval_const_expr_at(
                    prog,
                    fidx,
                    eid,
                    TY_I64,
                    Option::Some(ty_id),
                    &const_subst,
                ) {
                    Option::Some(val) => val,
                    // Refused by the C back end, which would otherwise number the variant itself.
                    Option::None => 18446744073709551615u64,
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
        let end = self.fit_bytes((payload_off as u64).wrapping_add(max_payload_size as u64));
        let total_size = self.fit_align_up(end, payload_align);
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
                            let a = self.fit_align_up(off, fal);
                            if fal > max_align {
                                max_align = fal;
                            }
                            off = self.fit_bytes((a as u64).wrapping_add(fsz as u64));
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
                        let a = self.fit_align_up(off, fal);
                        if fal > max_align {
                            max_align = fal;
                        }
                        off = self.fit_bytes((a as u64).wrapping_add(fsz as u64));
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
        let total = self.fit_align_up(off, max_align);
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

/// A folded constant: its pattern extended to 64 bits by its signedness, and the `TY_*` primitive
/// typing it, `TY_UNIT` when nothing does. An untyped word folds as a wrapping `u64`.
struct ConstWord {
    v: u64,
    ty: u32,
}

fn const_prim_shape(ty: u32) -> (u32, bool) {
    if ty == TY_U8 {
        (8u32, false)
    } else if ty == TY_U16 {
        (16u32, false)
    } else if ty == TY_U32 || ty == TY_CHAR {
        (32u32, false)
    } else if ty == TY_I8 {
        (8u32, true)
    } else if ty == TY_I16 {
        (16u32, true)
    } else if ty == TY_I32 {
        (32u32, true)
    } else if ty == TY_I64 || ty == TY_ISIZE {
        (64u32, true)
    } else {
        (64u32, false)
    }
}

fn const_is_int(ty: u32) -> bool {
    ty >= TY_U8 && ty <= TY_ISIZE
}

/// The primitive a literal's suffix names, else `want`.
fn const_suffix_prim(s: IntSuffix, want: u32) -> u32 {
    match s {
        IntSuffix::None => want,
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
    }
}

fn const_word_at(v: u64, ty: u32) -> ConstWord {
    let (w, signed) = const_prim_shape(ty);
    ConstWord { v: int_canon(v, w, signed), ty }
}

/// The primitive the type path `segs` written in `file_idx` names itself, through `use` renames
/// and module paths but no alias; `TY_UNIT` for any other type.
pub fn named_prim(prog: &MonoProgram, file_idx: usize, segs: &Vec<String>) -> u32 with Alloc {
    if segs.len() == 0usize || file_idx >= prog.files.len() {
        return TY_UNIT;
    }
    let mut name = segs[segs.len() - 1usize].clone();
    if let Option::Some((m, n)) = prog.resolve_path_item(file_idx, segs) {
        let key = mono_join_two(m.as_str(), n.as_str());
        if let Option::Some(loc_ref) = prog.type_aliases.get(&key) {
            let (afidx, aiid) = *loc_ref;
            let Option::Some(it) = prog.file_arena(afidx).items.get(aiid) else { return TY_UNIT; };
            let ItemKind::TypeAlias(ta) = &it.kind else { return TY_UNIT; };
            if ta.aliased.is_some() {
                return TY_UNIT;
            }
            let attrs = parse_item_attrs(prog.file_src(afidx), prog.file_arena(afidx), it.meta.attrs);
            return match prim_name_to_ty_id(attrs.prim_tag.as_str()) {
                Option::Some(id) => id,
                Option::None => TY_UNIT,
            };
        }
        // A `use` of a `lang` primitive where `lang` is not loaded.
        if prog.has_any_item(&key) || !m.as_str().starts_with("lang") {
            return TY_UNIT;
        }
        name = n.clone();
    } else if !(segs.len() == 1usize || segs[0usize].as_str() == "lang") {
        return TY_UNIT;
    }
    match prim_name_to_ty_id(name.as_str()) {
        Option::Some(id) => id,
        Option::None => TY_UNIT,
    }
}

/// `named_prim`, also reading through type aliases.
fn const_path_prim(prog: &MonoProgram, file_idx: usize, segs: &Vec<String>, depth: u32) -> u32 with Alloc + div {
    let direct = named_prim(prog, file_idx, segs);
    if direct != TY_UNIT || depth >= 16u32 {
        return direct;
    }
    let Option::Some((m, n)) = prog.resolve_path_item(file_idx, segs) else {
        return TY_UNIT;
    };
    let key = mono_join_two(m.as_str(), n.as_str());
    let Option::Some(loc_ref) = prog.type_aliases.get(&key) else {
        return TY_UNIT;
    };
    let (afidx, aiid) = *loc_ref;
    let Option::Some(it) = prog.file_arena(afidx).items.get(aiid) else {
        return TY_UNIT;
    };
    let ItemKind::TypeAlias(ta) = &it.kind else {
        return TY_UNIT;
    };
    // An alias with parameters may name one of them.
    if ta.generics.len() > 0usize {
        return TY_UNIT;
    }
    let Option::Some(tid) = ta.aliased else {
        return TY_UNIT;
    };
    const_decl_prim(prog, afidx, tid, depth + 1u32)
}

/// `const_path_prim` of one name.
fn const_name_prim(prog: &MonoProgram, file_idx: usize, name: &str) -> u32 with Alloc + div {
    let mut segs: Vec<String> = Vec::with_capacity(1usize);
    segs.push(String::from_str(name));
    const_path_prim(prog, file_idx, &segs, 0u32)
}

/// The primitive a constant declared `tid`, or each element of it, has.
fn const_decl_prim(prog: &MonoProgram, file_idx: usize, tid: TypeId, depth: u32) -> u32 with Alloc + div {
    if depth >= 16u32 || file_idx >= prog.files.len() {
        return TY_UNIT;
    }
    let Option::Some(t) = prog.file_arena(file_idx).types.get(tid) else {
        return TY_UNIT;
    };
    match &t.kind {
        TypeKind::Array(elem, _) => const_decl_prim(prog, file_idx, *elem, depth + 1u32),
        TypeKind::Path { path, .. } => {
            let mut segs: Vec<String> = Vec::with_capacity(path.segs.len());
            for i in 0usize..path.segs.len() {
                segs.push(mono_path_seg_str(prog.file_src(file_idx), path.segs[i].kind));
            }
            const_path_prim(prog, file_idx, &segs, depth)
        }
        _ => TY_UNIT,
    }
}

/// The value of the constant `value` declared `ty` in file `file_idx`. `None` for one whose
/// declared type is no primitive: folded untyped, it would wrap at another width.
fn const_decl_word(
    prog: &MonoProgram,
    file_idx: usize,
    ty: TypeId,
    value: ExprId,
    self_ty_opt: Option<u32>,
    depth: u32,
) -> Option<ConstWord> with Alloc + div {
    let want = const_decl_prim(prog, file_idx, ty, 0u32);
    if want == TY_UNIT {
        return Option::None;
    }
    let empty_c: Vec<(String, u64)> = Vec::new();
    let Option::Some(w) = eval_const_word(prog, file_idx, value, want, self_ty_opt, &empty_c, depth + 1u32) else {
        return Option::None;
    };
    Option::Some(const_word_at(w.v, want))
}

/// `head::name` for the `MIN`, `MAX` and `BITS` of the integer `ty`.
fn prim_assoc_word(ty: u32, cname: &str) -> Option<ConstWord> {
    if !const_is_int(ty) {
        return Option::None;
    }
    let (w, signed) = const_prim_shape(ty);
    if cname == "BITS" {
        Option::Some(ConstWord { v: w as u64, ty: TY_U32 })
    } else if cname == "MAX" {
        let v = if signed { u64::MAX >> (65u32 - w) } else { u64::MAX >> (64u32 - w) };
        Option::Some(ConstWord { v, ty })
    } else if cname == "MIN" {
        let v = if signed { int_canon(1u64 << (w - 1u32), w, true) } else { 0u64 };
        Option::Some(ConstWord { v, ty })
    } else {
        Option::None
    }
}

fn const_path_word(
    prog: &MonoProgram,
    file_idx: usize,
    tp: &TypePathAst,
    want: u32,
    self_ty_opt: Option<u32>,
    const_subst: &Vec<(String, u64)>,
    depth: u32,
) -> Option<ConstWord> with Alloc + div {
    let src = prog.file_src(file_idx);
    if tp.segs.len() == 0usize {
        return Option::None;
    }
    if tp.segs.len() == 1usize {
        let nm = mono_path_seg_str(src, tp.segs[0usize].kind);
        for ci in 0usize..const_subst.len() {
            if const_subst[ci].0.as_str() == nm.as_str() {
                return Option::Some(ConstWord { v: const_subst[ci].1, ty: want });
            }
        }
        if let Option::Some((cmod, cname)) = prog.resolve_local_or_imported(file_idx, nm.as_str()) {
            let ck = mono_join_two(cmod.as_str(), cname.as_str());
            if let Option::Some(loc_ref) = prog.consts.get(&ck) {
                let (cfidx, ciid) = *loc_ref;
                if let Option::Some(cit) = prog.file_arena(cfidx).items.get(ciid) {
                    if let ItemKind::Const(citem) = &cit.kind {
                        return const_decl_word(prog, cfidx, citem.ty, citem.value, Option::None, depth);
                    }
                }
            }
        }
        return Option::None;
    }
    if tp.segs.len() == 2usize {
        let head = mono_path_seg_str(src, tp.segs[0usize].kind);
        let tail = mono_path_seg_str(src, tp.segs[1usize].kind);
        if let Option::Some(pv) = prim_assoc_word(const_name_prim(prog, file_idx, head.as_str()), tail.as_str()) {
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
                            if let ImplMemberKind::AssocConstDef { ty, value, .. } = &imp.members[mi].kind {
                                return const_decl_word(prog, ifidx, *ty, *value, self_ty_opt, depth);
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
                    return const_decl_word(prog, cfidx, citem.ty, citem.value, Option::None, depth);
                }
            }
        }
    }
    Option::None
}

/// `op` on two words of one type; `None` where the machine traps.
fn const_binary_word(op: BinOp, a: u64, b: u64, ty: u32) -> Option<ConstWord> {
    let compares = match op {
        BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => true,
        _ => false,
    };
    let (w, signed) = const_prim_shape(ty);
    // Untyped arithmetic wraps in `u64`.
    let wraps = ty == TY_UNIT;
    let r = match op {
        BinOp::Add if wraps => Option::Some(a.wrapping_add(b)),
        BinOp::Sub if wraps => Option::Some(a.wrapping_sub(b)),
        BinOp::Mul if wraps => Option::Some(a.wrapping_mul(b)),
        _ => int_binop(op, a, b, w, signed),
    };
    match r {
        Option::Some(v) => Option::Some(ConstWord { v, ty: if compares { TY_BOOL } else { ty } }),
        Option::None => Option::None,
    }
}

fn eval_const_word(
    prog: &MonoProgram,
    file_idx: usize,
    eid: ExprId,
    want: u32,
    self_ty_opt: Option<u32>,
    const_subst: &Vec<(String, u64)>,
    depth: u32,
) -> Option<ConstWord> with Alloc + div {
    if depth >= 48u32 || file_idx >= prog.files.len() {
        return Option::None;
    }
    let src = prog.file_src(file_idx);
    let arena = prog.file_arena(file_idx);
    let Option::Some(ex) = arena.exprs.get(eid) else {
        return Option::None;
    };
    let next = depth + 1u32;
    match &ex.kind {
        ExprKind::Lit(lit) => match lit {
            LitAst::Int { neg, data } => {
                let Option::Some(raw) = data.value_u64 else {
                    return Option::None;
                };
                let ty = const_suffix_prim(data.suffix, want);
                Option::Some(const_word_at(if *neg { 0u64.wrapping_sub(raw) } else { raw }, ty))
            }
            LitAst::Bool(b) => Option::Some(ConstWord { v: if *b { 1u64 } else { 0u64 }, ty: TY_BOOL }),
            LitAst::Char(c) => Option::Some(ConstWord { v: (*c as u32) as u64, ty: TY_CHAR }),
            LitAst::Byte(b) => Option::Some(ConstWord { v: *b as u64, ty: TY_U8 }),
            _ => Option::None,
        },
        ExprKind::Path(tp) => const_path_word(prog, file_idx, tp, want, self_ty_opt, const_subst, depth),
        ExprKind::Unary { op, operand } => {
            // `-128i8` is one value: `128i8` alone does not fit.
            if let UnOp::Neg = op {
                if let Option::Some(x) = arena.exprs.get(*operand) {
                    if let ExprKind::Lit(LitAst::Int { neg: false, data }) = &x.kind {
                        let Option::Some(raw) = data.value_u64 else {
                            return Option::None;
                        };
                        let ty = const_suffix_prim(data.suffix, want);
                        return Option::Some(const_word_at(0u64.wrapping_sub(raw), ty));
                    }
                }
            }
            let Option::Some(x) = eval_const_word(prog, file_idx, *operand, want, self_ty_opt, const_subst, next) else {
                return Option::None;
            };
            let (w, signed) = const_prim_shape(x.ty);
            match op {
                UnOp::Neg => if x.ty == TY_UNIT {
                    Option::Some(ConstWord { v: 0u64.wrapping_sub(x.v), ty: x.ty })
                } else {
                    match int_neg(x.v, w, signed) {
                        Option::Some(v) => Option::Some(ConstWord { v, ty: x.ty }),
                        Option::None => Option::None,
                    }
                },
                UnOp::Not => if x.ty == TY_BOOL {
                    Option::Some(ConstWord { v: 1u64 - (x.v & 1u64), ty: TY_BOOL })
                } else {
                    Option::Some(ConstWord { v: int_not(x.v, w, signed), ty: x.ty })
                },
                _ => Option::None,
            }
        }
        ExprKind::Binary { op, lhs, rhs } => {
            let outer = match op {
                BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::And | BinOp::Or => TY_UNIT,
                _ => want,
            };
            let mut a = eval_const_word(prog, file_idx, *lhs, outer, self_ty_opt, const_subst, next);
            if let BinOp::And | BinOp::Or = op {
                let Option::Some(x) = a else {
                    return Option::None;
                };
                let decides = match op { BinOp::Or => 1u64, _ => 0u64 };
                if x.v == decides {
                    return Option::Some(x);
                }
                return eval_const_word(prog, file_idx, *rhs, TY_UNIT, self_ty_opt, const_subst, next);
            }
            if let BinOp::Shl | BinOp::Shr = op {
                let Option::Some(x) = a else {
                    return Option::None;
                };
                let Option::Some(n) = eval_const_word(prog, file_idx, *rhs, TY_U32, self_ty_opt, const_subst, next) else {
                    return Option::None;
                };
                return const_binary_word(*op, x.v, n.v, x.ty);
            }
            let mut b = eval_const_word(prog, file_idx, *rhs, outer, self_ty_opt, const_subst, next);
            // An untyped operand takes its partner's type.
            let aty = match &a { Option::Some(x) => x.ty, Option::None => TY_UNIT };
            let bty = match &b { Option::Some(x) => x.ty, Option::None => TY_UNIT };
            if aty == TY_UNIT && bty != TY_UNIT {
                a = eval_const_word(prog, file_idx, *lhs, bty, self_ty_opt, const_subst, next);
            } else if bty == TY_UNIT && aty != TY_UNIT {
                b = eval_const_word(prog, file_idx, *rhs, aty, self_ty_opt, const_subst, next);
            }
            let Option::Some(x) = a else {
                return Option::None;
            };
            let Option::Some(y) = b else {
                return Option::None;
            };
            const_binary_word(*op, x.v, y.v, if x.ty != TY_UNIT { x.ty } else { y.ty })
        }
        ExprKind::Cast { expr, target } => {
            let Option::Some(x) = eval_const_word(prog, file_idx, *expr, TY_UNIT, self_ty_opt, const_subst, next) else {
                return Option::None;
            };
            if target.segs.len() == 0usize {
                return Option::Some(x);
            }
            let mut segs: Vec<String> = Vec::with_capacity(target.segs.len());
            for i in 0usize..target.segs.len() {
                segs.push(mono_path_seg_str(src, target.segs[i]));
            }
            let to = const_path_prim(prog, file_idx, &segs, 0u32);
            if const_is_int(to) {
                Option::Some(const_word_at(x.v, to))
            } else if to == TY_CHAR && x.ty == TY_U8 {
                Option::Some(ConstWord { v: x.v, ty: TY_CHAR })
            } else {
                // A cast to another type is left to the code, which refuses what it cannot do.
                Option::None
            }
        }
        ExprKind::Call { callee, args } => {
            if args.len() != 1usize {
                return Option::None;
            }
            let Option::Some(f) = arena.exprs.get(*callee) else {
                return Option::None;
            };
            let ExprKind::Path(tp) = &f.kind else {
                return Option::None;
            };
            if tp.segs.len() != 2usize {
                return Option::None;
            }
            let head = mono_path_seg_str(src, tp.segs[0usize].kind);
            let name = mono_path_seg_str(src, tp.segs[1usize].kind);
            let to = const_name_prim(prog, file_idx, head.as_str());
            let truncates = name.as_str() == "truncate";
            if !const_is_int(to) || !(truncates || name.as_str() == "narrow" || name.as_str() == "widen") {
                return Option::None;
            }
            let Option::Some(x) = eval_const_word(prog, file_idx, args[0usize].expr, TY_UNIT, self_ty_opt, const_subst, next) else {
                return Option::None;
            };
            let (_, from_signed) = const_prim_shape(x.ty);
            let (w, signed) = const_prim_shape(to);
            if truncates || int_fits(x.v, from_signed, w, signed) {
                Option::Some(const_word_at(x.v, to))
            } else {
                Option::None
            }
        }
        ExprKind::MethodCall { receiver, method, args, .. } => {
            let name = mono_span_ident(src, *method);
            let Option::Some(takes) = int_method_takes_arg(name.as_str()) else {
                return Option::None;
            };
            if args.len() != (if takes { 1usize } else { 0usize }) {
                return Option::None;
            }
            let sign_cast = name.as_str() == "cast_signed" || name.as_str() == "cast_unsigned";
            let outer = if sign_cast { TY_UNIT } else { want };
            let Option::Some(x) = eval_const_word(prog, file_idx, *receiver, outer, self_ty_opt, const_subst, next) else {
                return Option::None;
            };
            if !const_is_int(x.ty) {
                return Option::None;
            }
            let mut b = 0u64;
            if takes {
                let at = if name.as_str() == "wrapping_shl" || name.as_str() == "wrapping_shr" { TY_U32 } else { x.ty };
                let Option::Some(y) = eval_const_word(prog, file_idx, args[0usize].expr, at, self_ty_opt, const_subst, next) else {
                    return Option::None;
                };
                b = y.v;
            }
            let (w, signed) = const_prim_shape(x.ty);
            let Option::Some((v, _)) = int_method(name.as_str(), x.v, b, w, signed) else {
                return Option::None;
            };
            // `u8..usize` and `i8..isize` are numbered in the same order.
            let ty = if !sign_cast {
                x.ty
            } else if signed {
                x.ty - (TY_I8 - TY_U8)
            } else {
                x.ty + (TY_I8 - TY_U8)
            };
            Option::Some(ConstWord { v, ty })
        }
        ExprKind::Block(bid) => {
            let Option::Some(blk) = arena.blocks.get(*bid) else {
                return Option::None;
            };
            let Option::Some(tail_eid) = blk.tail else {
                return Option::None;
            };
            if blk.stmts.len() != 0u32 {
                return Option::None;
            }
            eval_const_word(prog, file_idx, tail_eid, want, self_ty_opt, const_subst, next)
        }
        ExprKind::Labeled { body, .. } => eval_const_word(prog, file_idx, *body, want, self_ty_opt, const_subst, next),
        _ => Option::None,
    }
}

/// Evaluates a compile-time constant expression to its word, as the machine computes it.
pub fn eval_const_expr(
    prog: &MonoProgram,
    file_idx: usize,
    eid: ExprId,
    self_ty_opt: Option<u32>,
    const_subst: &Vec<(String, u64)>,
) -> Option<u64> with Alloc + div {
    eval_const_expr_at(prog, file_idx, eid, TY_UNIT, self_ty_opt, const_subst)
}

/// `eval_const_expr` for an expression the context types as the primitive `want`.
pub fn eval_const_expr_at(
    prog: &MonoProgram,
    file_idx: usize,
    eid: ExprId,
    want: u32,
    self_ty_opt: Option<u32>,
    const_subst: &Vec<(String, u64)>,
) -> Option<u64> with Alloc + div {
    match eval_const_word(prog, file_idx, eid, want, self_ty_opt, const_subst, 0u32) {
        Option::Some(w) => Option::Some(w.v),
        Option::None => Option::None,
    }
}

/// The value of the const item `c` of file `file_idx`, at its declared type.
pub fn eval_const_item_value(prog: &MonoProgram, file_idx: usize, c: &ConstItem) -> Option<u64> with Alloc + div {
    match const_decl_word(prog, file_idx, c.ty, c.value, Option::None, 0u32) {
        Option::Some(w) => Option::Some(w.v),
        Option::None => Option::None,
    }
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
            // A length with no value here (an unbound const parameter in a hint, or a form the
            // evaluator lacks) is refused if such a type is ever laid out.
            let n = match eval_const_expr_at(prog, file_idx, *count_eid, TY_USIZE, self_ty_opt, const_subst) {
                Option::Some(v) => v,
                Option::None => MONO_UNKNOWN_LEN,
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
            if let Option::Some((dmod, dname)) = prog.resolve_path_item_under(ty_subst, file_idx, &segs) {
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
    /// The first method use that could mean more than one `impl` member; a back end that finds it
    /// set refuses the program.
    pub ambiguous: String,
}

impl Drop for MonoWorklist {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let MonoWorklist { tys, insts, inst_map, queue, queue_head: _, next_fid: _, ambiguous } = self;
        let _ = (tys, insts, inst_map, queue, ambiguous);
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
            ambiguous: String::new(),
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
        if let Option::Some((dmod, dname)) = prog.resolve_path_item_under(ty_subst, file_idx, &segs) {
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
            TypeKind::Path { path: tp, .. } => {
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
        caller_ty_subst: &Vec<(String, u32)>,
    ) -> Vec<Option<u32>> with Alloc + div {
        let src = prog.file_src(caller_file_idx);
        let mut segs: Vec<String> = Vec::with_capacity(path.segs.len());
        for i in 0usize..path.segs.len() {
            segs.push(mono_path_seg_str(src, path.segs[i].kind));
        }
        let Option::Some((rmod, rname)) = prog.resolve_path_item_under(caller_ty_subst, caller_file_idx, &segs) else {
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

    /// Whether the `impl` of candidate `c` is for `self_ty` itself, not for another instance of the
    /// same type constructor.
    fn impl_is_for(&mut self, prog: &MonoProgram, c: (usize, ItemId, usize), self_ty: u32) -> bool
        with Alloc + div
    {
        let (fidx, iid, _) = c;
        let Option::Some(it) = prog.file_arena(fidx).items.get(iid) else {
            return false;
        };
        let ItemKind::Impl(imp) = &it.kind else {
            return false;
        };
        let mut isub: Vec<(String, u32)> = Vec::new();
        let mut csub: Vec<(String, u64)> = Vec::new();
        bind_impl_generics_into(prog, &self.tys, fidx, imp, self_ty, &mut isub, &mut csub);
        resolve_type_ast(prog, &mut self.tys, fidx, imp.self_ty, Option::None, &isub, &csub) == self_ty
    }

    fn impl_takes(&self, prog: &MonoProgram, c: (usize, ItemId, usize), arity: usize) -> bool {
        let (fidx, iid, mi) = c;
        if let Option::Some(it) = prog.file_arena(fidx).items.get(iid) {
            if let ItemKind::Impl(imp) = &it.kind {
                if mi < imp.members.len() {
                    if let ImplMemberKind::Fn(f) = &imp.members[mi].kind {
                        return count_non_ghost_params(f) == arity;
                    }
                }
            }
        }
        false
    }

    fn note_ambiguous(&mut self, key: &str) with Alloc {
        if self.ambiguous.is_empty() {
            let mut msg = String::from_str("a method name that several `impl`s share cannot be resolved here: `");
            msg.push_str(key);
            msg.push_str("`; rename one");
            self.ambiguous = msg;
        }
    }

    /// Whether candidate `c`'s parameters have exactly the types `arg_tys` when it is for `self_ty`.
    fn impl_params_are(
        &mut self,
        prog: &MonoProgram,
        c: (usize, ItemId, usize),
        self_ty: u32,
        arg_tys: &Vec<u32>,
    ) -> bool with Alloc + div {
        let (fidx, iid, mi) = c;
        let Option::Some(it) = prog.file_arena(fidx).items.get(iid) else {
            return false;
        };
        let ItemKind::Impl(imp) = &it.kind else {
            return false;
        };
        if mi >= imp.members.len() {
            return false;
        }
        let ImplMemberKind::Fn(f) = &imp.members[mi].kind else {
            return false;
        };
        let mut isub: Vec<(String, u32)> = Vec::new();
        let mut csub: Vec<(String, u64)> = Vec::new();
        bind_impl_generics_into(prog, &self.tys, fidx, imp, self_ty, &mut isub, &mut csub);
        let mut n = 0usize;
        for i in 0usize..f.params.params.len() {
            if f.params.params[i].is_ghost {
                continue;
            }
            if n >= arg_tys.len() {
                return false;
            }
            let pt = f.params.params[i].ty;
            if resolve_type_ast(prog, &mut self.tys, fidx, pt, Option::Some(self_ty), &isub, &csub) != arg_tys[n] {
                return false;
            }
            n += 1usize;
        }
        n == arg_tys.len()
    }

    /// The member `self_ty.method(..)` or `SelfTy::method(..)` means. The tables are keyed by the
    /// type's constructor alone, so when several `impl` members share a name, inherent ones shadow
    /// trait ones and the `impl` must be for `self_ty` itself. Several left (two traits, two
    /// instances of one trait) are told apart by the argument types; when those do not, or none is
    /// left, it is recorded in `ambiguous`.
    fn choose_impl(
        &mut self,
        prog: &MonoProgram,
        self_ty: u32,
        method: &str,
        arg_tys: &Vec<u32>,
        by_arity: bool,
    ) -> Option<(usize, ItemId, usize)> with Alloc + div {
        let mk = mono_join_two(self.tys.type_key(self_ty).as_str(), method);
        let mut cands: Vec<(usize, ItemId, usize)> = Vec::new();
        let mut inherent = 0usize;
        if let Option::Some(c) = prog.inherent_methods.get(&mk) {
            for i in 0usize..c.len() {
                cands.push(c[i]);
            }
            inherent = c.len();
        }
        if let Option::Some(c) = prog.trait_methods.get(&mk) {
            for i in 0usize..c.len() {
                cands.push(c[i]);
            }
        }
        if cands.len() == 0usize {
            return Option::None;
        }
        if cands.len() == 1usize {
            return Option::Some(cands[0usize]);
        }
        let mut left: Vec<(usize, ItemId, usize)> = Vec::new();
        let mut own = false;
        for i in 0usize..cands.len() {
            if by_arity && !self.impl_takes(prog, cands[i], arg_tys.len()) {
                continue;
            }
            if !self.impl_is_for(prog, cands[i], self_ty) {
                continue;
            }
            if i < inherent {
                own = true;
                left.push(cands[i]);
            } else if !own {
                left.push(cands[i]);
            }
        }
        if left.len() == 1usize {
            return Option::Some(left[0usize]);
        }
        let mut typed: Vec<(usize, ItemId, usize)> = Vec::new();
        for i in 0usize..left.len() {
            if self.impl_params_are(prog, left[i], self_ty, arg_tys) {
                typed.push(left[i]);
            }
        }
        if typed.len() == 1usize {
            return Option::Some(typed[0usize]);
        }
        self.note_ambiguous(mk.as_str());
        Option::Some(if left.len() > 0usize { left[0usize] } else { cands[0usize] })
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

            // 1. Inherent methods, then 2. explicit trait methods on this type
            if let Option::Some(chosen) = self.choose_impl(prog, cur, method_name, arg_tys, true) {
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
                // The derived `hash` is written against `FxHasher`'s one-word state.
                let other_hasher = arg_tys.len() > 0usize
                    && match self.tys.get(arg_tys[0usize]) {
                        MonoTy::Struct { name, .. } => name.as_str() != "FxHasher",
                        _ => false,
                    };
                let has_d = (is_tuple_or_arr
                    && (dk == DERIVE_KIND_EQ || dk == DERIVE_KIND_CLONE || dk == DERIVE_KIND_COPY || dk == DERIVE_KIND_ORD))
                    || (is_fieldless_enum && (dk == DERIVE_KIND_CLONE || dk == DERIVE_KIND_COPY || dk == DERIVE_KIND_EQ || dk == DERIVE_KIND_ORD))
                    || (dk == DERIVE_KIND_EQ && attrs.derive_eq)
                    || (dk == DERIVE_KIND_CLONE && (attrs.derive_clone || attrs.derive_copy || has_explicit_copy))
                    || (dk == DERIVE_KIND_COPY && attrs.derive_copy)
                    || (dk == DERIVE_KIND_HASH && attrs.derive_hash && !other_hasher)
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

    /// `method` of an `impl {trait_name} for` the type itself: what operators and derives bind, so,
    /// unlike method syntax, an inherent method of the same name does not shadow it.
    pub fn resolve_trait_impl(
        &mut self,
        prog: &MonoProgram,
        self_ty: u32,
        trait_name: &str,
        method: &str,
        arg_tys: &Vec<u32>,
    ) -> Option<usize> with Alloc + div {
        let k = mono_join_three(trait_name, self.tys.type_key(self_ty).as_str(), method);
        let Option::Some(cands) = prog.trait_methods.get(&k) else {
            return Option::None;
        };
        let mut chosen = self.pick_impl_candidate(prog, cands, arg_tys.len(), true);
        if cands.len() > 1usize {
            let mut own = 0usize;
            for i in 0usize..cands.len() {
                if self.impl_takes(prog, cands[i], arg_tys.len()) && self.impl_is_for(prog, cands[i], self_ty) {
                    own += 1usize;
                    chosen = cands[i];
                }
            }
            if own != 1usize {
                self.note_ambiguous(k.as_str());
            }
        }
        let empty_t: Vec<(String, u32)> = Vec::new();
        let empty_c: Vec<(String, u64)> = Vec::new();
        let (inst_idx, _) = self.instantiate_impl_member(
            prog, 0usize, chosen, self_ty, &Option::None, Option::None, &empty_t, &empty_c, arg_tys, true,
        );
        Option::Some(inst_idx)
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
        if let Option::Some(chosen) = self.choose_impl(prog, concrete_self, fn_name, arg_tys, false) {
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
        if let Option::Some((dmod, dname)) = prog.resolve_path_item_under(caller_ty_subst, caller_file_idx, &segs) {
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
