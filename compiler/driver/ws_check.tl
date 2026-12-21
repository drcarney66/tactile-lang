//! Lightweight workspace & standalone `.tl` diagnostic-histogram `--check` driver
//! (`compiler/driver/ws_check.tl`).
//!
//! Imports ONLY `workspace`, `front/*`, `std`, `lang`, `door::types`, and `ir::pass` (zero
//! backend, tactic, export, or certificate-accelerator dependencies) for fast rebuilds and clean
//! reuse by `pcc_cli.tl`.
//!
//! Runs `load_workspace` + `validate_workspace_cross_refs` + `resolve` -> `types` -> `loans` ->
//! `borrow` -> `lower_hir` -> `check8`, accumulating an exact `(phase, code)` diagnostic histogram
//! (`HashMap<String, usize>`) and filtered per-crate `SAMPLE` records with `file:line` locations.

use crate::workspace::{
    ExportKind, ExportVis, ExportedItem, LoadedCrate, LoadedWorkspace, is_manifest_path, load_standalone_workspace,
    load_workspace, workspace_syntax_error, path_basename, validate_workspace_cross_refs,
};
use compiler::front::borrow::{mut_param_masks, once_param_masks, BorrowChecker};
use compiler::front::check8::{Check8Config, run_check8};
use compiler::front::hir::OpenScope as HirOpenScope;
use compiler::front::lex::{FileId, LexErr, LexOutput, Span, lex};
use compiler::front::loans::{
    ExternOwnershipMap, FnLoanSig, LoanMode, LoanSolver, LoanTable, ParamPassing, impl_self_fixes_args,
};
use compiler::front::lower_hir::{
    ExternOpenEntry, ExternOpenMap, lower_crate_to_hir, lower_crate_to_hir_with_extern,
};
use compiler::front::parse::{
    AstArena, AstFile, AttrArgAst, BlockId, BoundAst, ConstArgAst, DeclIdent, EffectRefAst, ExprId, ExprKind,
    GenericArgAst,
    GenericParamAst, ImplMemberKind, Item, ItemKind, LitAst, OpenAst, ParseErr, Parser,
    PathSegKind, TraitMemberKind, TypeId, TypeKind, UseTree, UseTreeKind, VisAst, WherePredAst,
};
use compiler::front::resolve::{
    BindingOrigin, CrateId, DefId, DefKind, ModId, Namespace, OpenScope as ResOpenScope,
    PreludeTable, Resolution, ResolveMap, Resolver, ScopeEntry, TacticScope, VisScope,
};
use compiler::front::types::{
    ConstVal, EffectAtom, EffectRow, FnSigTy, GenericArgTy, IntTy, PrimTy, TraitRef, TyArena,
    NameIndex, PendingBind, PendingSuper, TyId, TyKind, TypeAliasSig, TypeChecker, TypeTable, WorkspaceTypeEnv,
};
use door::types::{DiagSeverity, Diagnostic, Digest, SourceSpan};
use ir::pass::Diag;
use lang::bool::bool;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use lang::str::str;
use lang::world::World;
use std::alloc::alloc::Alloc;
use std::alloc::arena::{Id, IdRange};
use std::alloc::hashmap::HashMap;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::effect::{Fail, Steps};
use std::os::fs::read as fs_read;
use std::os::time::monotonic_ns;
use std::tools::blake3::hash as blake3_hash;

// ---- Prelude, Lang-Item Seeding, & Reusable Workspace Helpers ---------------------------------------

const WS_EXPORT_DEF_BASE: u32 = 0x4000_0000u32;
const WS_SYNTH_DEF_BASE: u32 = 0x2000_0000u32;
const WS_SELF_MOD_DEF_BASE: u32 = 0x5800_0000u32;

pub fn ws_export_def(d: DefId) -> DefId {
    DefId::new(d.krate, d.index | WS_EXPORT_DEF_BASE)
}

const WS_LANG_COPY: u32 = 0x6000_0001u32;
const WS_LANG_EQ: u32 = 0x6000_0002u32;
const WS_LANG_CLONE: u32 = 0x6000_0003u32;
const WS_LANG_DROP: u32 = 0x6000_0004u32;
const WS_LANG_OPTION: u32 = 0x6000_0005u32;
const WS_LANG_RESULT: u32 = 0x6000_0006u32;
const WS_LANG_SEQ: u32 = 0x6000_0007u32;
const WS_LANG_VIEW: u32 = 0x6000_0008u32;
const WS_LANG_ITER: u32 = 0x6000_0009u32;
const WS_LANG_DERIVE: u32 = 0x6000_000au32;
/// The prelude's attributes and their fallback ids: `derive`, then `repr`, `allow`, `warn`, `deny`.
const WS_PRELUDE_ATTRS: [&str; 5usize] = ["derive", "repr", "allow", "warn", "deny"];

fn ws_lang_or_fallback(ws_langs: &HashMap<String, DefId>, key: &str, fallback: u32) -> DefId with Alloc {
    match ws_langs.get(&String::from_str(key)) {
        Option::Some(d) => *d,
        Option::None => DefId::new(CrateId::LANG, fallback),
    }
}

/// Builds the standard Tactile `PreludeTable` and default `TacticScope`, binding prelude items
/// to real workspace `#[lang(..)]` `DefId`s when present in `ws_langs`.
fn ws_build_prelude_with_lang(ws_langs: &HashMap<String, DefId>) -> (PreludeTable, TacticScope) with Alloc {
    let mut types = HashMap::<String, ScopeEntry>::new();
    let values = HashMap::<String, ScopeEntry>::new();
    let mut attrs = HashMap::<String, ScopeEntry>::new();

    let sp = Span { file: FileId::from_raw(0u32), lo: 0u32, hi: 0u32 };
    let _ = types.insert(String::from_str("Copy"), ScopeEntry { res: Resolution::Def(DefKind::Trait, ws_lang_or_fallback(ws_langs, "copy", WS_LANG_COPY)), vis: VisScope::Pub, origin: BindingOrigin::Prelude, span: sp });
    let _ = types.insert(String::from_str("Eq"), ScopeEntry { res: Resolution::Def(DefKind::Trait, ws_lang_or_fallback(ws_langs, "eq", WS_LANG_EQ)), vis: VisScope::Pub, origin: BindingOrigin::Prelude, span: sp });
    let _ = types.insert(String::from_str("Clone"), ScopeEntry { res: Resolution::Def(DefKind::Trait, ws_lang_or_fallback(ws_langs, "clone", WS_LANG_CLONE)), vis: VisScope::Pub, origin: BindingOrigin::Prelude, span: sp });
    let _ = types.insert(String::from_str("Drop"), ScopeEntry { res: Resolution::Def(DefKind::Trait, ws_lang_or_fallback(ws_langs, "drop", WS_LANG_DROP)), vis: VisScope::Pub, origin: BindingOrigin::Prelude, span: sp });
    let _ = types.insert(String::from_str("Option"), ScopeEntry { res: Resolution::Def(DefKind::Enum, ws_lang_or_fallback(ws_langs, "option", WS_LANG_OPTION)), vis: VisScope::Pub, origin: BindingOrigin::Prelude, span: sp });
    let _ = types.insert(String::from_str("Result"), ScopeEntry { res: Resolution::Def(DefKind::Enum, ws_lang_or_fallback(ws_langs, "result", WS_LANG_RESULT)), vis: VisScope::Pub, origin: BindingOrigin::Prelude, span: sp });
    let _ = types.insert(String::from_str("Seq"), ScopeEntry { res: Resolution::Def(DefKind::Struct, ws_lang_or_fallback(ws_langs, "seq", WS_LANG_SEQ)), vis: VisScope::Pub, origin: BindingOrigin::Prelude, span: sp });
    let _ = types.insert(String::from_str("View"), ScopeEntry { res: Resolution::Def(DefKind::Trait, ws_lang_or_fallback(ws_langs, "view", WS_LANG_VIEW)), vis: VisScope::Pub, origin: BindingOrigin::Prelude, span: sp });
    let _ = types.insert(String::from_str("Iterator"), ScopeEntry { res: Resolution::Def(DefKind::Trait, ws_lang_or_fallback(ws_langs, "iter", WS_LANG_ITER)), vis: VisScope::Pub, origin: BindingOrigin::Prelude, span: sp });
    for i in 0usize..WS_PRELUDE_ATTRS.len() {
        let name = WS_PRELUDE_ATTRS[i];
        let def = ws_lang_or_fallback(ws_langs, name, WS_LANG_DERIVE + u32::truncate(i));
        let _ = attrs.insert(String::from_str(name), ScopeEntry { res: Resolution::Def(DefKind::LibraryAttr, def), vis: VisScope::Pub, origin: BindingOrigin::Prelude, span: sp });
    }

    let mut pub_tactics = HashMap::<String, DefId>::new();
    let tac_names: [&str; 12usize] = [
        "crush", "lia", "bv", "ring", "cc", "simp", "decide", "eval", "calc", "induction", "split", "cases",
    ];
    for i in 0usize..tac_names.len() {
        let _ = pub_tactics.insert(
            String::from_str(tac_names[i]),
            DefId::new(CrateId::DOOR, u32::truncate(i) + 1u32),
        );
    }

    (
        PreludeTable { types, values, attrs },
        TacticScope {
            default_tactic: Option::Some(DefId::new(CrateId::DOOR, 1u32)),
            public_tactics: pub_tactics,
        },
    )
}

/// Builds the standard Tactile `PreludeTable` and default `TacticScope`.
pub fn ws_build_prelude() -> (PreludeTable, TacticScope) with Alloc {
    let empty: HashMap<String, DefId> = HashMap::new();
    ws_build_prelude_with_lang(&empty)
}

/// Seeds core `#[lang(..)]` entries into `res_map`.
pub fn ws_seed_lang_items(res_map: &mut ResolveMap) with Alloc {
    let _ = res_map.lang_items.insert(String::from_str("copy"), DefId::new(CrateId::LANG, WS_LANG_COPY));
    let _ = res_map.lang_items.insert(String::from_str("drop"), DefId::new(CrateId::LANG, WS_LANG_DROP));
    let _ = res_map.lang_items.insert(String::from_str("option"), DefId::new(CrateId::LANG, WS_LANG_OPTION));
    let _ = res_map.lang_items.insert(String::from_str("result"), DefId::new(CrateId::LANG, WS_LANG_RESULT));
    let _ = res_map.lang_items.insert(String::from_str("seq"), DefId::new(CrateId::LANG, WS_LANG_SEQ));
}

/// Seeds all discovered workspace `#[lang(..)]` entries into `res_map` without overwriting
/// any `#[lang(..)]` item defined locally in the current file group.
pub fn ws_seed_lang_items_with_ws(res_map: &mut ResolveMap, lang_pairs: &Vec<(String, DefId)>) with Alloc {
    for i in 0usize..lang_pairs.len() {
        if !res_map.lang_items.contains_key(&lang_pairs[i].0) {
            let _ = res_map.lang_items.insert(lang_pairs[i].0.clone(), lang_pairs[i].1);
        }
    }
}

/// Appends decimal representation of `n` to `out`.
pub fn ws_push_u64_dec(out: &mut String, mut n: u64) with Alloc {
    if n == 0u64 {
        out.push('0');
        return;
    }
    let mut digits: [u8; 20usize] = [0u8; 20usize];
    let mut len: usize = 0usize;
    while n > 0u64 && len < 20usize
        decreases n
    {
        digits[len] = b'0' + u8::truncate(n % 10u64);
        n /= 10u64;
        len += 1usize;
    }
    let mut i = len;
    while i > 0usize
        decreases i
    {
        i -= 1usize;
        out.push(digits[i] as char);
    }
}

pub fn ws_now_ns() -> u64 with World {
    match monotonic_ns() {
        Result::Ok(t) => t,
        Result::Err(_) => 0u64,
    }
}

pub fn ws_count_lines(bs: &[u8]) -> usize {
    let mut n: usize = 0usize;
    for i in 0usize..bs.len() {
        if bs[i] == 10u8 {
            n += 1usize;
        }
    }
    n
}

fn ws_str_lt(a: &str, b: &str) -> bool {
    let ab = a.as_bytes();
    let bb = b.as_bytes();
    let n = if ab.len() < bb.len() { ab.len() } else { bb.len() };
    for i in 0usize..n {
        if ab[i] != bb[i] {
            return ab[i] < bb[i];
        }
    }
    ab.len() < bb.len()
}

pub fn ws_slice_string(bs: &[u8], lo: usize, hi: usize) -> String with Alloc {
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

pub fn ws_span_ident(src: &str, sp: Span) -> String with Alloc {
    let bs = src.as_bytes();
    let lo = sp.lo as usize;
    let hi = sp.hi as usize;
    if lo >= hi || hi > bs.len() {
        return String::new();
    }
    if hi - lo >= 2usize && bs[lo] == b'r' && bs[lo + 1usize] == b'#' {
        ws_slice_string(bs, lo + 2usize, hi)
    } else {
        ws_slice_string(bs, lo, hi)
    }
}

pub fn ws_path_seg_str(src: &str, seg: PathSegKind) -> String with Alloc {
    match seg {
        PathSegKind::Ident(sp) => ws_span_ident(src, sp),
        PathSegKind::SelfLower(_) => String::from_str("self"),
        PathSegKind::SelfUpper(_) => String::from_str("Self"),
        PathSegKind::Super(_) => String::from_str("super"),
        PathSegKind::Crate(_) => String::from_str("crate"),
        PathSegKind::Label(sp) => ws_span_ident(src, sp),
    }
}

/// Flattens a `UseTree` into concrete path segment lists.
pub fn ws_flatten_use_tree(
    src: &str,
    tree: &UseTree,
    prefix: &Vec<String>,
    out: &mut Vec<Vec<String>>,
) with Alloc + div {
    let mut cur: Vec<String> = Vec::with_capacity(prefix.len() + tree.prefix.segs.len());
    for i in 0usize..prefix.len() {
        cur.push(prefix[i].clone());
    }
    for i in 0usize..tree.prefix.segs.len() {
        cur.push(ws_path_seg_str(src, tree.prefix.segs[i]));
    }
    match &tree.kind {
        UseTreeKind::Simple | UseTreeKind::Alias { .. } => {
            if cur.len() > 0usize {
                let last_self = cur.len() >= 2usize && cur[cur.len() - 1usize].as_str() == "self";
                if last_self {
                    let _ = cur.pop();
                }
                out.push(cur);
            }
        }
        UseTreeKind::Glob => {
            if cur.len() > 0usize {
                out.push(cur);
            }
        }
        UseTreeKind::Group(children) => {
            for ci in 0usize..children.len() {
                ws_flatten_use_tree(src, &children[ci], &cur, out);
            }
        }
    }
}

/// Shallow-clones an `AstFile` header for slice views into an `AstArena`.
pub fn ws_clone_ast_file(f: &AstFile) -> AstFile with Alloc {
    let mut docs: Vec<u32> = Vec::with_capacity(f.inner_docs.len());
    for i in 0usize..f.inner_docs.len() {
        docs.push(f.inner_docs[i]);
    }
    AstFile {
        file: f.file,
        inner_docs: docs,
        inner_attrs: f.inner_attrs,
        items: f.items,
    }
}

/// Counts leading files in `krate.files` belonging to `files[0]`'s explicit `mod foo;` tree.
pub fn ws_count_explicit_root_files(krate: &LoadedCrate) -> usize {
    if krate.files.len() == 0usize {
        return 0usize;
    }
    let mut count: usize = 1usize;
    let mut i: usize = 0usize;
    while i < count && count < krate.files.len()
        decreases krate.files.len() - i
    {
        let add = krate.files[i].mod_decls.len();
        count += add;
        if count > krate.files.len() {
            count = krate.files.len();
        }
        i += 1usize;
    }
    count
}

/// Builds per-crate index lists into `ws.exports.items` in one O(items) pass,
/// mapping each item's `CrateId` to its vector index in `ws.crates`.
pub fn ws_build_crate_item_index(ws: &LoadedWorkspace) -> Vec<Vec<usize>> with Alloc {
    let nc = ws.crates.len();
    let mut per_crate: Vec<Vec<usize>> = Vec::with_capacity(nc);
    let mut cid_to_idx: HashMap<u32, usize> = HashMap::with_capacity(nc * 2usize + 4usize);
    for ci in 0usize..nc {
        per_crate.push(Vec::new());
        let _ = cid_to_idx.insert(ws.crates[ci].crate_id.0, ci);
    }
    for idx in 0usize..ws.exports.items.len() {
        let cid_raw = ws.exports.items[idx].def_id.krate.0;
        if let Option::Some(cidx_ref) = cid_to_idx.get(&cid_raw) {
            let cidx = *cidx_ref;
            if cidx < nc {
                per_crate.update(cidx, |v| {
                    v.push(idx);
                });
            }
        }
    }
    per_crate
}

/// Populates `resolver` with O(1)-indexed cross-crate exports from `ws.exports` for every crate
/// referenced by `ws.crates[cur_cidx]` (declared deps, `use` heads, `[proof] tactics`, and
/// self-crate aliases), plus all `[proof] tactics` and `[proof] default` entries.
pub fn ws_populate_resolver_from_ws(
    resolver: &mut Resolver,
    ws: &LoadedWorkspace,
    crate_items: &Vec<Vec<usize>>,
    cur_cidx: usize,
) with Alloc + div {
    let nc = ws.crates.len();
    if cur_cidx >= nc {
        return;
    }
    let mut needed: Vec<bool> = Vec::with_capacity(nc);
    for _ in 0usize..nc {
        needed.push(false);
    }
    needed.update(cur_cidx, |b| { *b = true; });

    let cur_crate = &ws.crates[cur_cidx];
    for di in 0usize..cur_crate.dep_names.len() {
        if let Option::Some(cidx_ref) = ws.exports.crate_by_name.get(&cur_crate.dep_names[di]) {
            let idx = *cidx_ref;
            if idx < nc {
                needed.update(idx, |b| { *b = true; });
            }
        }
    }
    for di in 0usize..cur_crate.dep_crate_ids.len() {
        let target_cid = cur_crate.dep_crate_ids[di];
        for ci in 0usize..nc {
            if ws.crates[ci].crate_id == target_cid {
                needed.update(ci, |b| { *b = true; });
                break;
            }
        }
    }
    for ti in 0usize..ws.root_manifest.proof.tactics.len() {
        if let Option::Some(cidx_ref) = ws.exports.crate_by_name.get(&ws.root_manifest.proof.tactics[ti]) {
            let idx = *cidx_ref;
            if idx < nc {
                needed.update(idx, |b| { *b = true; });
            }
        }
    }

    let empty_prefix: Vec<String> = Vec::new();
    for fi in 0usize..cur_crate.files.len() {
        let lf = &cur_crate.files[fi];
        for ii in 0u32..lf.ast.items.len() {
            let iid = lf.ast.items.at(ii);
            if let Option::Some(it) = cur_crate.arena.items.get(iid) {
                if let ItemKind::Use(ut) = &it.kind {
                    let mut paths: Vec<Vec<String>> = Vec::new();
                    ws_flatten_use_tree(lf.source.as_str(), ut, &empty_prefix, &mut paths);
                    for pi in 0usize..paths.len() {
                        if paths[pi].len() > 0usize {
                            let head = &paths[pi][0usize];
                            if let Option::Some(cidx_ref) = ws.exports.crate_by_name.get(head) {
                                let idx = *cidx_ref;
                                if idx < nc {
                                    needed.update(idx, |b| { *b = true; });
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    let sp = Span { file: FileId::from_raw(0u32), lo: 0u32, hi: 0u32 };
    // Modules that a `pub use` names, by export id, and what each re-export stands for.
    let reexports = ws_collect_reexport_aliases(ws);
    let mut mod_items: HashMap<DefId, usize> = HashMap::new();
    for i in 0usize..ws.exports.items.len() {
        if ws.exports.items[i].kind == ExportKind::Module {
            let _ = mod_items.insert(ws_export_def(ws.exports.items[i].def_id), i);
        }
    }
    for cidx in 0usize..nc {
        if !needed[cidx] {
            continue;
        }
        let mut mod_reexports: HashMap<DefId, usize> = HashMap::new();
        if cidx < reexports.len() {
            for r in 0usize..reexports[cidx].len() {
                if let Option::Some(m) = mod_items.get(&reexports[cidx][r].1) {
                    let _ = mod_reexports.insert(reexports[cidx][r].0, *m);
                }
            }
        }
        let dep_crate = &ws.crates[cidx];
        let ce = &ws.exports.crates[cidx];
        let is_self_crate = cidx == cur_cidx;
        let items = &crate_items[cidx];

        for ai in 0usize..dep_crate.aliases.len() {
            let aname = dep_crate.aliases[ai].as_str();
            resolver.register_extern_crate(aname, ce.crate_id);
            if is_self_crate {
                resolver.set_own_crate(aname);
            }
            for mi in 0usize..ce.modules.len() {
                resolver.register_extern_mod(aname, ce.modules[mi].mod_path.as_str());
            }
            for k in 0usize..items.len() {
                let item_idx = items[k];
                let item = &ws.exports.items[item_idx];
                if item.kind == ExportKind::Module {
                    continue;
                }
                let vis = match item.vis {
                    ExportVis::Pub => VisScope::Pub,
                    ExportVis::PubCrate => if is_self_crate {
                        VisScope::Pub
                    } else {
                        VisScope::Crate(ce.crate_id)
                    },
                    ExportVis::Private => VisScope::Private(ModId::ROOT),
                };
                let is_root_item = if !item.mod_path.is_empty() {
                    match ce.root_items.get(&item.name) {
                        Option::Some(ridx) => *ridx == item_idx,
                        Option::None => false,
                    }
                } else {
                    false
                };
                let mpath = item.mod_path.as_str();
                let self_parent_alias = if is_self_crate {
                    let mp_parent = ws_mod_path_parent(mpath);
                    let mp_leaf = ws_mod_path_leaf(mpath);
                    if !mp_parent.is_empty() && mp_parent == mp_leaf {
                        Option::Some(mp_parent)
                    } else {
                        Option::None
                    }
                } else {
                    Option::None
                };
                let iname = item.name.as_str();
                let edef = ws_export_def(item.def_id);
                if let Option::Some(m) = mod_reexports.get(&edef) {
                    let target = &ws.exports.items[*m];
                    let tk = target.def_id.krate;
                    let full = ws_join_mod_path(target.mod_path.as_str(), target.name.as_str());
                    for j in 0usize..nc {
                        if ws.crates[j].crate_id != tk || ws.crates[j].aliases.len() == 0usize {
                            continue;
                        }
                        let talias = ws.crates[j].aliases[0usize].as_str();
                        resolver.register_extern_mod_alias(aname, mpath, iname, talias, full.as_str());
                        if let Option::Some(pa) = &self_parent_alias {
                            resolver.register_extern_mod_alias(aname, pa.as_str(), iname, talias, full.as_str());
                        }
                        if is_root_item {
                            resolver.register_extern_mod_alias(aname, "", iname, talias, full.as_str());
                        }
                        break;
                    }
                    continue;
                }
                match item.kind {
                    ExportKind::ReExport => {
                        let e_ty = ScopeEntry {
                            res: Resolution::Def(DefKind::TypeAlias, edef),
                            vis,
                            origin: BindingOrigin::ExplicitUse,
                            span: sp,
                        };
                        let e_val = ScopeEntry {
                            res: Resolution::Def(DefKind::Fn, edef),
                            vis,
                            origin: BindingOrigin::ExplicitUse,
                            span: sp,
                        };
                        resolver.register_extern_binding_ns(aname, mpath, Namespace::Type, iname, e_ty);
                        resolver.register_extern_binding_ns(aname, mpath, Namespace::Value, iname, e_val);
                        if let Option::Some(pa) = &self_parent_alias {
                            resolver.register_extern_binding_ns(aname, pa.as_str(), Namespace::Type, iname, e_ty);
                            resolver.register_extern_binding_ns(aname, pa.as_str(), Namespace::Value, iname, e_val);
                        }
                        if is_root_item {
                            resolver.register_extern_binding_ns(aname, "", Namespace::Type, iname, e_ty);
                            resolver.register_extern_binding_ns(aname, "", Namespace::Value, iname, e_val);
                        }
                    }
                    ExportKind::Struct => {
                        let e_st = ScopeEntry {
                            res: Resolution::Def(DefKind::Struct, edef),
                            vis,
                            origin: BindingOrigin::LocalDecl,
                            span: sp,
                        };
                        resolver.register_extern_binding_ns(aname, mpath, Namespace::Type, iname, e_st);
                        resolver.register_extern_binding_ns(aname, mpath, Namespace::Value, iname, e_st);
                        if let Option::Some(pa) = &self_parent_alias {
                            resolver.register_extern_binding_ns(aname, pa.as_str(), Namespace::Type, iname, e_st);
                            resolver.register_extern_binding_ns(aname, pa.as_str(), Namespace::Value, iname, e_st);
                        }
                        if is_root_item {
                            resolver.register_extern_binding_ns(aname, "", Namespace::Type, iname, e_st);
                            resolver.register_extern_binding_ns(aname, "", Namespace::Value, iname, e_st);
                        }
                    }
                    ExportKind::Enum => {
                        let entry = ScopeEntry { res: Resolution::Def(DefKind::Enum, edef), vis, origin: BindingOrigin::LocalDecl, span: sp };
                        resolver.register_extern_binding(aname, mpath, iname, entry);
                        if let Option::Some(pa) = &self_parent_alias { resolver.register_extern_binding(aname, pa.as_str(), iname, entry); }
                        if is_root_item { resolver.register_extern_binding(aname, "", iname, entry); }
                    }
                    ExportKind::TypeAlias => {
                        let entry = ScopeEntry { res: Resolution::Def(DefKind::TypeAlias, edef), vis, origin: BindingOrigin::LocalDecl, span: sp };
                        resolver.register_extern_binding(aname, mpath, iname, entry);
                        if let Option::Some(pa) = &self_parent_alias { resolver.register_extern_binding(aname, pa.as_str(), iname, entry); }
                        if is_root_item { resolver.register_extern_binding(aname, "", iname, entry); }
                    }
                    ExportKind::Trait => {
                        let entry = ScopeEntry { res: Resolution::Def(DefKind::Trait, edef), vis, origin: BindingOrigin::LocalDecl, span: sp };
                        resolver.register_extern_binding(aname, mpath, iname, entry);
                        if let Option::Some(pa) = &self_parent_alias { resolver.register_extern_binding(aname, pa.as_str(), iname, entry); }
                        if is_root_item { resolver.register_extern_binding(aname, "", iname, entry); }
                    }
                    ExportKind::Effect => {
                        let entry = ScopeEntry { res: Resolution::Def(DefKind::Effect, edef), vis, origin: BindingOrigin::LocalDecl, span: sp };
                        resolver.register_extern_binding(aname, mpath, iname, entry);
                        if let Option::Some(pa) = &self_parent_alias { resolver.register_extern_binding(aname, pa.as_str(), iname, entry); }
                        if is_root_item { resolver.register_extern_binding(aname, "", iname, entry); }
                    }
                    ExportKind::EffectAlias => {
                        let entry = ScopeEntry { res: Resolution::Def(DefKind::EffectAlias, edef), vis, origin: BindingOrigin::LocalDecl, span: sp };
                        resolver.register_extern_binding(aname, mpath, iname, entry);
                        if let Option::Some(pa) = &self_parent_alias { resolver.register_extern_binding(aname, pa.as_str(), iname, entry); }
                        if is_root_item { resolver.register_extern_binding(aname, "", iname, entry); }
                    }
                    ExportKind::Fn => {
                        let entry = ScopeEntry { res: Resolution::Def(DefKind::Fn, edef), vis, origin: BindingOrigin::LocalDecl, span: sp };
                        resolver.register_extern_binding(aname, mpath, iname, entry);
                        if let Option::Some(pa) = &self_parent_alias { resolver.register_extern_binding(aname, pa.as_str(), iname, entry); }
                        if is_root_item { resolver.register_extern_binding(aname, "", iname, entry); }
                    }
                    ExportKind::AsmFn => {
                        let entry = ScopeEntry { res: Resolution::Def(DefKind::AsmFn, edef), vis, origin: BindingOrigin::LocalDecl, span: sp };
                        resolver.register_extern_binding(aname, mpath, iname, entry);
                        if let Option::Some(pa) = &self_parent_alias { resolver.register_extern_binding(aname, pa.as_str(), iname, entry); }
                        if is_root_item { resolver.register_extern_binding(aname, "", iname, entry); }
                    }
                    ExportKind::Law => {
                        let entry = ScopeEntry { res: Resolution::Def(DefKind::Law, edef), vis, origin: BindingOrigin::LocalDecl, span: sp };
                        resolver.register_extern_binding(aname, mpath, iname, entry);
                        if let Option::Some(pa) = &self_parent_alias { resolver.register_extern_binding(aname, pa.as_str(), iname, entry); }
                        if is_root_item { resolver.register_extern_binding(aname, "", iname, entry); }
                    }
                    ExportKind::Const => {
                        let entry = ScopeEntry { res: Resolution::Def(DefKind::Const, edef), vis, origin: BindingOrigin::LocalDecl, span: sp };
                        resolver.register_extern_binding(aname, mpath, iname, entry);
                        if let Option::Some(pa) = &self_parent_alias { resolver.register_extern_binding(aname, pa.as_str(), iname, entry); }
                        if is_root_item { resolver.register_extern_binding(aname, "", iname, entry); }
                    }
                    ExportKind::Attribute => {
                        let entry = ScopeEntry { res: Resolution::Def(DefKind::LibraryAttr, edef), vis, origin: BindingOrigin::LocalDecl, span: sp };
                        resolver.register_extern_binding_ns(aname, mpath, Namespace::Attr, iname, entry);
                        if let Option::Some(pa) = &self_parent_alias { resolver.register_extern_binding_ns(aname, pa.as_str(), Namespace::Attr, iname, entry); }
                        if is_root_item { resolver.register_extern_binding_ns(aname, "", Namespace::Attr, iname, entry); }
                    }
                    ExportKind::Module => {}
                }
            }
        }
    }

    for ti in 0usize..ws.root_manifest.proof.tactics.len() {
        if let Option::Some(tcidx_ref) = ws.exports.crate_by_name.get(&ws.root_manifest.proof.tactics[ti]) {
            let tcidx = *tcidx_ref;
            if tcidx < nc {
                let items = &crate_items[tcidx];
                for k in 0usize..items.len() {
                    let item = &ws.exports.items[items[k]];
                    if item.is_tactic {
                        resolver.register_tactic(item.name.clone(), ws_export_def(item.def_id));
                    }
                }
            }
        }
    }
    if let Option::Some(def_tac) = &ws.root_manifest.proof.default_tactic {
        if let Option::Some(it) = ws.exports.lookup_full_path(def_tac.as_str()) {
            resolver.set_default_tactic(ws_export_def(it.def_id));
        }
    }
}

// ---- O(1) Cross-Crate & Intra-Crate Ordering, Lang Discovery, & Table Bridging ---------

fn ws_decl_ident_str(src: &str, di: DeclIdent) -> String with Alloc {
    match di {
        DeclIdent::Ident(sp) => ws_span_ident(src, sp),
        DeclIdent::Splice(_) => String::new(),
    }
}

fn ws_span_str_lit(src: &str, sp: Span) -> String with Alloc {
    let bs = src.as_bytes();
    let lo = sp.lo as usize;
    let hi = sp.hi as usize;
    if hi <= lo + 1usize || hi > bs.len() {
        return String::new();
    }
    if bs[lo] == b'"' && bs[hi - 1usize] == b'"' {
        ws_slice_string(bs, lo + 1usize, hi - 1usize)
    } else {
        ws_slice_string(bs, lo, hi)
    }
}

fn ws_mod_path_first(path: &str) -> String with Alloc {
    let bs = path.as_bytes();
    let mut i: usize = 0usize;
    while i + 1usize < bs.len()
        decreases bs.len() - i
    {
        if bs[i] == b':' && bs[i + 1usize] == b':' {
            return ws_slice_string(bs, 0usize, i);
        }
        i += 1usize;
    }
    String::from_str(path)
}

fn ws_mod_path_parent(path: &str) -> String with Alloc {
    let bs = path.as_bytes();
    let mut last_sep: Option<usize> = Option::None;
    let mut i: usize = 0usize;
    while i + 1usize < bs.len()
        decreases bs.len() - i
    {
        if bs[i] == b':' && bs[i + 1usize] == b':' {
            last_sep = Option::Some(i);
            i += 2usize;
        } else {
            i += 1usize;
        }
    }
    match last_sep {
        Option::Some(pos) => ws_slice_string(bs, 0usize, pos),
        Option::None => String::new(),
    }
}

fn ws_mod_path_leaf(path: &str) -> String with Alloc {
    let bs = path.as_bytes();
    let mut last_sep: Option<usize> = Option::None;
    let mut i: usize = 0usize;
    while i + 1usize < bs.len()
        decreases bs.len() - i
    {
        if bs[i] == b':' && bs[i + 1usize] == b':' {
            last_sep = Option::Some(i);
            i += 2usize;
        } else {
            i += 1usize;
        }
    }
    match last_sep {
        Option::Some(pos) => ws_slice_string(bs, pos + 2usize, bs.len()),
        Option::None => String::from_str(path),
    }
}

fn ws_is_builtin_prim_name(s: &str) -> bool {
    s == "bool"
        || s == "char"
        || s == "str"
        || s == "u8"
        || s == "u16"
        || s == "u32"
        || s == "u64"
        || s == "u128"
        || s == "usize"
        || s == "i8"
        || s == "i16"
        || s == "i32"
        || s == "i64"
        || s == "i128"
        || s == "isize"
        || s == "Nat"
        || s == "Int"
        || s == "Prop"
        || s == "Seq"
}

/// For crates whose files are resolved in multiple groups (no single `lib.tl` `mod` tree covering
/// all files), registers the crate's own modules (top-level segments and unique leaf segments) as
/// `DefKind::Mod` entries in `prelude_tab.types` so `use crate::foo::Bar;` resolves through
/// `Resolver::extern_mod_defs` to the crate's canonical `ws.exports` items.
fn ws_register_self_crate_mod_prelude(
    ws: &LoadedWorkspace,
    cidx: usize,
    prelude_tab: &mut PreludeTable,
) -> (Vec<(String, String, DefId)>, HashMap<String, Vec<(String, DefId)>>) with Alloc {
    let mut bindings: Vec<(String, String, DefId)> = Vec::new();
    let mut dup_by_parent: HashMap<String, Vec<(String, DefId)>> = HashMap::new();
    if cidx >= ws.exports.crates.len() {
        return (bindings, dup_by_parent);
    }
    let ce = &ws.exports.crates[cidx];
    let sp = Span { file: FileId::from_raw(0u32), lo: 0u32, hi: 0u32 };
    let mut top_seen: HashMap<String, bool> = HashMap::new();
    let mut leaf_counts: HashMap<String, usize> = HashMap::new();
    let mut leaf_def_map: HashMap<String, DefId> = HashMap::new();
    let mut next_idx: u32 = 1u32;

    for mi in 0usize..ce.modules.len() {
        let mp = ce.modules[mi].mod_path.as_str();
        if mp.is_empty() {
            continue;
        }
        let first = ws_mod_path_first(mp);
        if !first.is_empty() && !top_seen.contains_key(&first) {
            let _ = top_seen.insert(first.clone(), true);
            if !ws_is_builtin_prim_name(first.as_str()) && !prelude_tab.types.contains_key(&first) {
                let md = DefId::new(ce.crate_id, WS_SELF_MOD_DEF_BASE + next_idx);
                next_idx = next_idx.wrapping_add(1u32);
                let entry = ScopeEntry {
                    res: Resolution::Def(DefKind::Mod, md),
                    vis: VisScope::Pub,
                    origin: BindingOrigin::Prelude,
                    span: sp,
                };
                let _ = prelude_tab.types.insert(first.clone(), entry);
                bindings.push((String::new(), first, md));
            }
        }
        let parent = ws_mod_path_parent(mp);
        if !parent.is_empty() {
            let leaf = ws_mod_path_leaf(mp);
            if !leaf.is_empty() {
                let prev = match leaf_counts.get(&leaf) {
                    Option::Some(c) => *c,
                    Option::None => 0usize,
                };
                let _ = leaf_counts.insert(leaf, prev + 1usize);
            }
        }
    }

    for mi in 0usize..ce.modules.len() {
        let mp = ce.modules[mi].mod_path.as_str();
        if mp.is_empty() {
            continue;
        }
        let parent = ws_mod_path_parent(mp);
        if parent.is_empty() {
            continue;
        }
        let leaf = ws_mod_path_leaf(mp);
        if leaf.is_empty()
            || ws_is_builtin_prim_name(leaf.as_str())
            || top_seen.contains_key(&leaf)
        {
            continue;
        }
        let cnt = match leaf_counts.get(&leaf) {
            Option::Some(c) => *c,
            Option::None => 0usize,
        };
        if cnt == 1usize {
            if !prelude_tab.types.contains_key(&leaf) {
                let md = DefId::new(ce.crate_id, WS_SELF_MOD_DEF_BASE + next_idx);
                next_idx = next_idx.wrapping_add(1u32);
                let entry = ScopeEntry {
                    res: Resolution::Def(DefKind::Mod, md),
                    vis: VisScope::Pub,
                    origin: BindingOrigin::Prelude,
                    span: sp,
                };
                let _ = prelude_tab.types.insert(leaf.clone(), entry);
                bindings.push((parent, leaf, md));
            }
        } else if cnt > 1usize {
            // Duplicate leaf module name (e.g. `front::hir` vs `query::hir`): allocate ONE shared
            // prelude `DefId` and record per-parent remappings so each sibling directory dynamically
            // binds `crate::<leaf>` to `<parent>::<leaf>` right before resolving its files.
            let md = match leaf_def_map.get(&leaf) {
                Option::Some(existing) => *existing,
                Option::None => {
                    if prelude_tab.types.contains_key(&leaf) {
                        continue;
                    }
                    let fresh = DefId::new(ce.crate_id, WS_SELF_MOD_DEF_BASE + next_idx);
                    next_idx = next_idx.wrapping_add(1u32);
                    let entry = ScopeEntry {
                        res: Resolution::Def(DefKind::Mod, fresh),
                        vis: VisScope::Pub,
                        origin: BindingOrigin::Prelude,
                        span: sp,
                    };
                    let _ = prelude_tab.types.insert(leaf.clone(), entry);
                    let _ = leaf_def_map.insert(leaf.clone(), fresh);
                    bindings.push((parent.clone(), leaf.clone(), fresh));
                    fresh
                }
            };
            if dup_by_parent.contains_key(&parent) {
                dup_by_parent.update(&parent, |v| {
                    v.push((leaf.clone(), md));
                });
            } else {
                let mut v: Vec<(String, DefId)> = Vec::with_capacity(2usize);
                v.push((leaf.clone(), md));
                let _ = dup_by_parent.insert(parent, v);
            }
        }
    }

    (bindings, dup_by_parent)
}

fn ws_join_mod_path(a: &str, b: &str) -> String with Alloc {
    if a.is_empty() {
        return String::from_str(b);
    }
    if b.is_empty() {
        return String::from_str(a);
    }
    let mut out = String::with_capacity(a.len() + b.len() + 2usize);
    out.push_str(a);
    out.push_str("::");
    out.push_str(b);
    out
}

fn ws_item_decl_name(src: &str, kind: &ItemKind) -> Option<String> with Alloc {
    match kind {
        ItemKind::Fn(f) => Option::Some(ws_decl_ident_str(src, f.name)),
        ItemKind::AsmFn(f) => Option::Some(ws_decl_ident_str(src, f.name)),
        ItemKind::Law(l) => Option::Some(ws_decl_ident_str(src, l.name)),
        ItemKind::Struct(s) => Option::Some(ws_decl_ident_str(src, s.name)),
        ItemKind::Enum(e) => Option::Some(ws_decl_ident_str(src, e.name)),
        ItemKind::TypeAlias(t) => Option::Some(ws_decl_ident_str(src, t.name)),
        ItemKind::Trait(t) => Option::Some(ws_decl_ident_str(src, t.name)),
        ItemKind::Effect(e) => Option::Some(ws_decl_ident_str(src, e.name)),
        ItemKind::EffectAlias(e) => Option::Some(ws_decl_ident_str(src, e.name)),
        ItemKind::Const(c) => Option::Some(ws_decl_ident_str(src, c.name)),
        _ => Option::None,
    }
}

fn ws_lookup_crate_export(
    ws: &LoadedWorkspace,
    cidx: usize,
    mod_path: &str,
    name: &str,
) -> Option<&ExportedItem> from ws with Alloc {
    if name.is_empty() || cidx >= ws.exports.crates.len() {
        return Option::None;
    }
    if let Option::Some(it) = ws.exports.lookup_item_in_crate(cidx, mod_path, name) {
        return Option::Some(it);
    }
    if mod_path.is_empty() {
        let mkey = String::new();
        if let Option::Some(midx_ref) = ws.exports.crates[cidx].mod_by_path.get(&mkey) {
            let ikey = String::from_str(name);
            if let Option::Some(idx_ref) = ws.exports.crates[cidx].modules[*midx_ref].items.get(&ikey) {
                return Option::Some(&ws.exports.items[*idx_ref]);
            }
        }
    }
    Option::None
}

fn ws_defkind_matches_export(dk: DefKind, ek: ExportKind) -> bool {
    match (dk, ek) {
        (DefKind::Fn, ExportKind::Fn)
        | (DefKind::AsmFn, ExportKind::AsmFn)
        | (DefKind::Law, ExportKind::Law)
        | (DefKind::Struct, ExportKind::Struct)
        | (DefKind::Enum, ExportKind::Enum)
        | (DefKind::TypeAlias, ExportKind::TypeAlias)
        | (DefKind::PrimType, ExportKind::TypeAlias)
        | (DefKind::Trait, ExportKind::Trait)
        | (DefKind::Effect, ExportKind::Effect)
        | (DefKind::EffectAlias, ExportKind::EffectAlias)
        | (DefKind::Const, ExportKind::Const)
        | (DefKind::LibraryAttr, ExportKind::Attribute) => true,
        _ => false,
    }
}

fn ws_prim_key_to_prim_ty(k: &str) -> Option<PrimTy> {
    match k {
        "u8" => Option::Some(PrimTy::Int(IntTy::U8)),
        "u16" => Option::Some(PrimTy::Int(IntTy::U16)),
        "u32" => Option::Some(PrimTy::Int(IntTy::U32)),
        "u64" => Option::Some(PrimTy::Int(IntTy::U64)),
        "usize" => Option::Some(PrimTy::Int(IntTy::Usize)),
        "i8" => Option::Some(PrimTy::Int(IntTy::I8)),
        "i16" => Option::Some(PrimTy::Int(IntTy::I16)),
        "i32" => Option::Some(PrimTy::Int(IntTy::I32)),
        "i64" => Option::Some(PrimTy::Int(IntTy::I64)),
        "isize" => Option::Some(PrimTy::Int(IntTy::Isize)),
        "bool" => Option::Some(PrimTy::Bool),
        "char" => Option::Some(PrimTy::Char),
        "str" => Option::Some(PrimTy::Str),
        "nat" | "Nat" => Option::Some(PrimTy::Nat),
        "int" | "Int" => Option::Some(PrimTy::GhostInt),
        "prop" | "Prop" => Option::Some(PrimTy::Prop),
        _ => Option::None,
    }
}

fn ws_record_lang_def_in_env(ext_type_env: &mut WorkspaceTypeEnv, key: String, def: DefId) with Alloc {
    let mut list: Vec<DefId> = match ext_type_env.lang_defs.get(&key) {
        Option::Some(existing) => {
            let mut out: Vec<DefId> = Vec::with_capacity(existing.len() + 1usize);
            for i in 0usize..existing.len() {
                if existing[i] == def {
                    return;
                }
                out.push(existing[i]);
            }
            out
        }
        Option::None => Vec::with_capacity(2usize),
    };
    list.push(def);
    let _ = ext_type_env.lang_defs.insert(key, list);
}

fn ws_collect_lang_items_range(
    ws: &LoadedWorkspace,
    cidx: usize,
    src: &str,
    arena: &AstArena,
    mod_path: &str,
    items: IdRange<Item>,
    lang_map: &mut HashMap<String, DefId>,
    lang_pairs: &mut Vec<(String, DefId)>,
    ext_type_env: &mut WorkspaceTypeEnv,
    ext_own_map: &mut ExternOwnershipMap,
    limit: u32,
) with Alloc
    decreases limit
{
    if limit == 0u32 {
        return;
    }
    let next = limit - 1u32;
    for ii in 0u32..items.len() {
        let iid = items.at(ii);
        let Option::Some(it) = arena.items.get(iid) else {
            continue;
        };
        if let ItemKind::Mod(m) = &it.kind {
            if let Option::Some(ib) = &m.inline_body {
                let mname = ws_decl_ident_str(src, m.name);
                if !mname.is_empty() {
                    let sub_mod = ws_join_mod_path(mod_path, mname.as_str());
                    ws_collect_lang_items_range(
                        ws,
                        cidx,
                        src,
                        arena,
                        sub_mod.as_str(),
                        ib.items,
                        lang_map,
                        lang_pairs,
                        ext_type_env,
                        ext_own_map,
                        next,
                    );
                }
            }
            continue;
        }
        let mut lang_key_opt: Option<String> = Option::None;
        let mut prim_key_opt: Option<String> = Option::None;
        for ai in 0u32..it.meta.attrs.len() {
            let aid = it.meta.attrs.at(ai);
            if let Option::Some(a) = arena.attrs.get(aid) {
                if a.path.segs.len() == 1usize {
                    let aname = ws_path_seg_str(src, a.path.segs[0usize]);
                    if aname.as_str() == "lang" || aname.as_str() == "prim" {
                        if let Option::Some(args) = &a.args {
                            if args.len() >= 1usize {
                                if let AttrArgAst::Pos(eid) = &args[0usize] {
                                    if let Option::Some(e) = arena.exprs.get(*eid) {
                                        if let ExprKind::Lit(LitAst::Str(sp)) = &e.kind {
                                            let key = ws_span_str_lit(src, *sp);
                                            if !key.is_empty() {
                                                if aname.as_str() == "lang" {
                                                    lang_key_opt = Option::Some(key);
                                                } else {
                                                    prim_key_opt = Option::Some(key);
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
        if let Option::Some(pk) = prim_key_opt {
            if let ItemKind::TypeAlias(ta) = &it.kind {
                if ta.aliased.is_none() {
                    if let Option::Some(prim) = ws_prim_key_to_prim_ty(pk.as_str()) {
                        let nm = ws_decl_ident_str(src, ta.name);
                        if let Option::Some(exp) = ws_lookup_crate_export(ws, cidx, mod_path, nm.as_str()) {
                            let def = ws_export_def(exp.def_id);
                            let pty = ext_type_env.arena.alloc(TyKind::Prim(prim));
                            let _ = ext_type_env.type_aliases.insert(
                                def,
                                TypeAliasSig { def, param_count: 0usize, aliased: pty },
                            );
                            let _ = ext_type_env.def_names.insert(def, nm);
                        }
                    }
                }
            }
        }
        if let Option::Some(lk) = lang_key_opt {
            if let Option::Some(nm) = ws_item_decl_name(src, &it.kind) {
                if let Option::Some(exp) = ws_lookup_crate_export(ws, cidx, mod_path, nm.as_str()) {
                    let def = ws_export_def(exp.def_id);
                    if !lang_map.contains_key(&lk) {
                        lang_pairs.push((lk.clone(), def));
                    }
                    let _ = lang_map.insert(lk.clone(), def);
                    ws_record_lang_def_in_env(ext_type_env, lk.clone(), def);
                    let _ = ext_type_env.def_names.insert(def, nm);
                    let ks = lk.as_str();
                    if ks == "copy" {
                        ext_own_map.copy_trait_def = Option::Some(def);
                    } else if ks == "points_to" || ks == "points_to_array" || ks == "points_to_bytes" {
                        let _ = ext_type_env.linear_defs.insert(def, true);
                        ext_own_map.register_linear(def);
                    } else if ks == "alloc" || ks == "world" {
                        ext_own_map.register_static_effect(def);
                    }
                }
            }
        }
    }
}

/// Scans all loaded crates once in O(total_items) to map every `#[lang("..")]` key
/// to its canonical `ws.exports` `DefId` (zero hardcoded crate names).
pub fn ws_collect_workspace_lang_items(
    ws: &LoadedWorkspace,
    ext_type_env: &mut WorkspaceTypeEnv,
    ext_own_map: &mut ExternOwnershipMap,
) -> (HashMap<String, DefId>, Vec<(String, DefId)>) with Alloc {
    let mut lang_map: HashMap<String, DefId> = HashMap::new();
    let mut lang_pairs: Vec<(String, DefId)> = Vec::new();
    for cidx in 0usize..ws.crates.len() {
        let krate = &ws.crates[cidx];
        for fi in 0usize..krate.files.len() {
            let lf = &krate.files[fi];
            ws_collect_lang_items_range(
                ws,
                cidx,
                lf.source.as_str(),
                &krate.arena,
                lf.mod_path_str.as_str(),
                lf.ast.items,
                &mut lang_map,
                &mut lang_pairs,
                ext_type_env,
                ext_own_map,
                16u32,
            );
        }
    }
    (lang_map, lang_pairs)
}

pub struct WsAliasedUse {
    pub segs: Vec<String>,
    pub bound_name: String,
}

impl Drop for WsAliasedUse {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let WsAliasedUse { segs, bound_name } = self;
        let _ = (segs, bound_name);
    }
}

pub fn ws_flatten_use_tree_aliased(
    src: &str,
    tree: &UseTree,
    prefix: &Vec<String>,
    out: &mut Vec<WsAliasedUse>,
) with Alloc + div {
    let mut cur: Vec<String> = Vec::with_capacity(prefix.len() + tree.prefix.segs.len());
    for i in 0usize..prefix.len() {
        cur.push(prefix[i].clone());
    }
    for i in 0usize..tree.prefix.segs.len() {
        cur.push(ws_path_seg_str(src, tree.prefix.segs[i]));
    }
    match &tree.kind {
        UseTreeKind::Simple => {
            if cur.len() >= 2usize {
                if cur[cur.len() - 1usize].as_str() == "self" {
                    let _ = cur.pop();
                }
                if cur.len() >= 2usize {
                    let bname = cur[cur.len() - 1usize].clone();
                    out.push(WsAliasedUse { segs: cur, bound_name: bname });
                }
            }
        }
        UseTreeKind::Alias { alias, is_underscore } => {
            if !*is_underscore && cur.len() >= 2usize {
                if cur[cur.len() - 1usize].as_str() == "self" {
                    let _ = cur.pop();
                }
                let bname = ws_span_ident(src, *alias);
                if cur.len() >= 2usize && !bname.is_empty() {
                    out.push(WsAliasedUse { segs: cur, bound_name: bname });
                }
            }
        }
        UseTreeKind::Glob => {}
        UseTreeKind::Group(children) => {
            for ci in 0usize..children.len() {
                ws_flatten_use_tree_aliased(src, &children[ci], &cur, out);
            }
        }
    }
}

fn ws_collect_reexports_range(
    ws: &LoadedWorkspace,
    cidx: usize,
    src: &str,
    arena: &AstArena,
    file_mod_parts: &Vec<String>,
    mod_path: &str,
    items: IdRange<Item>,
    raw_edges: &mut Vec<(usize, DefId, DefId)>,
    limit: u32,
) with Alloc + div
    decreases limit
{
    if limit == 0u32 {
        return;
    }
    let next = limit - 1u32;
    let empty_prefix: Vec<String> = Vec::new();
    for ii in 0u32..items.len() {
        let iid = items.at(ii);
        let Option::Some(it) = arena.items.get(iid) else {
            continue;
        };
        if let ItemKind::Mod(m) = &it.kind {
            if let Option::Some(ib) = &m.inline_body {
                let mname = ws_decl_ident_str(src, m.name);
                if !mname.is_empty() {
                    let sub_mod = ws_join_mod_path(mod_path, mname.as_str());
                    let mut sub_parts: Vec<String> = Vec::with_capacity(file_mod_parts.len() + 1usize);
                    for pi in 0usize..file_mod_parts.len() {
                        sub_parts.push(file_mod_parts[pi].clone());
                    }
                    sub_parts.push(mname);
                    ws_collect_reexports_range(
                        ws,
                        cidx,
                        src,
                        arena,
                        &sub_parts,
                        sub_mod.as_str(),
                        ib.items,
                        raw_edges,
                        next,
                    );
                }
            }
            continue;
        }
        let is_exported = match &it.mods.vis {
            VisAst::Pub(_) | VisAst::PubCrate(_) => true,
            _ => false,
        };
        if !is_exported {
            continue;
        }
        if let ItemKind::Use(ut) = &it.kind {
            let mut entries: Vec<WsAliasedUse> = Vec::new();
            ws_flatten_use_tree_aliased(src, ut, &empty_prefix, &mut entries);
            for ei in 0usize..entries.len() {
                let segs = &entries[ei].segs;
                let bname = entries[ei].bound_name.as_str();
                if segs.len() < 2usize {
                    continue;
                }
                let head = segs[0usize].as_str();
                let target_name = segs[segs.len() - 1usize].as_str();
                let mut target_cidx_opt: Option<usize> = Option::None;
                let mut target_mod = String::new();
                if head == "crate" {
                    target_cidx_opt = Option::Some(cidx);
                    for si in 1usize..(segs.len() - 1usize) {
                        if !target_mod.is_empty() {
                            target_mod.push_str("::");
                        }
                        target_mod.push_str(segs[si].as_str());
                    }
                } else if head == "self" {
                    target_cidx_opt = Option::Some(cidx);
                    target_mod = String::from_str(mod_path);
                    for si in 1usize..(segs.len() - 1usize) {
                        target_mod = ws_join_mod_path(target_mod.as_str(), segs[si].as_str());
                    }
                } else if head == "super" {
                    target_cidx_opt = Option::Some(cidx);
                    let mut sup_cnt: usize = 0usize;
                    while sup_cnt < segs.len() - 1usize && segs[sup_cnt].as_str() == "super" {
                        sup_cnt += 1usize;
                    }
                    let keep = if file_mod_parts.len() > sup_cnt {
                        file_mod_parts.len() - sup_cnt
                    } else {
                        0usize
                    };
                    for pi in 0usize..keep {
                        if !target_mod.is_empty() {
                            target_mod.push_str("::");
                        }
                        target_mod.push_str(file_mod_parts[pi].as_str());
                    }
                    for si in sup_cnt..(segs.len() - 1usize) {
                        target_mod = ws_join_mod_path(target_mod.as_str(), segs[si].as_str());
                    }
                } else if let Option::Some(tcidx_ref) = ws.exports.crate_by_name.get(&segs[0usize]) {
                    target_cidx_opt = Option::Some(*tcidx_ref);
                    for si in 1usize..(segs.len() - 1usize) {
                        if !target_mod.is_empty() {
                            target_mod.push_str("::");
                        }
                        target_mod.push_str(segs[si].as_str());
                    }
                }
                if let Option::Some(tcidx) = target_cidx_opt {
                    if let Option::Some(src_exp) = ws_lookup_crate_export(ws, cidx, mod_path, bname) {
                        if src_exp.kind == ExportKind::ReExport {
                            let dst_opt = match ws_lookup_crate_export(ws, tcidx, target_mod.as_str(), target_name) {
                                Option::Some(d) => Option::Some(d),
                                Option::None => {
                                    if head == "crate" && file_mod_parts.len() >= 2usize {
                                        let mut parent_mod = String::new();
                                        for pi in 0usize..(file_mod_parts.len() - 1usize) {
                                            if !parent_mod.is_empty() {
                                                parent_mod.push_str("::");
                                            }
                                            parent_mod.push_str(file_mod_parts[pi].as_str());
                                        }
                                        let sub_target = ws_join_mod_path(parent_mod.as_str(), target_mod.as_str());
                                        ws_lookup_crate_export(ws, tcidx, sub_target.as_str(), target_name)
                                    } else {
                                        Option::None
                                    }
                                }
                            };
                            if let Option::Some(dst_exp) = dst_opt {
                                let sdef = ws_export_def(src_exp.def_id);
                                let ddef = ws_export_def(dst_exp.def_id);
                                if sdef != ddef {
                                    raw_edges.push((cidx, sdef, ddef));
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

/// Collects resolved `pub use` re-export alias pairs `(reexport_def, canonical_target_def)`
/// per crate in O(reexports), chasing transitive re-export chains up to 8 hops.
pub fn ws_collect_reexport_aliases(ws: &LoadedWorkspace) -> Vec<Vec<(DefId, DefId)>> with Alloc + div {
    let nc = ws.crates.len();
    let mut raw_edges: Vec<(usize, DefId, DefId)> = Vec::new();
    for cidx in 0usize..nc {
        let krate = &ws.crates[cidx];
        for fi in 0usize..krate.files.len() {
            let lf = &krate.files[fi];
            ws_collect_reexports_range(
                ws,
                cidx,
                lf.source.as_str(),
                &krate.arena,
                &lf.mod_path,
                lf.mod_path_str.as_str(),
                lf.ast.items,
                &mut raw_edges,
                16u32,
            );
        }
    }
    let mut direct: HashMap<DefId, DefId> = HashMap::with_capacity(raw_edges.len() * 2usize + 8usize);
    for i in 0usize..raw_edges.len() {
        let _ = direct.insert(raw_edges[i].1, raw_edges[i].2);
    }
    let mut per_crate: Vec<Vec<(DefId, DefId)>> = Vec::with_capacity(nc);
    for _ in 0usize..nc {
        per_crate.push(Vec::new());
    }
    for i in 0usize..raw_edges.len() {
        let cidx = raw_edges[i].0;
        let src_def = raw_edges[i].1;
        let mut dst_def = raw_edges[i].2;
        for _hop in 0usize..8usize {
            match direct.get(&dst_def) {
                Option::Some(next_def) => {
                    if *next_def == dst_def || *next_def == src_def {
                        break;
                    }
                    dst_def = *next_def;
                }
                Option::None => break,
            }
        }
        per_crate.update(cidx, |v| {
            v.push((src_def, dst_def));
        });
    }
    per_crate
}

/// Computes a generic O(C + E) topological crate check order from declared deps and top-level
/// `use <head>::...` imports (zero hardcoded crate names; deterministic tie-breaking;
/// `ws.root_crate_idx` always checked last).
fn ws_compute_crate_topo_order(ws: &LoadedWorkspace) -> Vec<usize> with Alloc + div {
    let nc = ws.crates.len();
    let mut dependents: Vec<Vec<usize>> = Vec::with_capacity(nc);
    let mut in_deg: Vec<usize> = Vec::with_capacity(nc);
    for _ in 0usize..nc {
        dependents.push(Vec::new());
        in_deg.push(0usize);
    }

    // Map `CrateId` -> index in `ws.crates` (since reserved `CrateId::LANG` / `CrateId::DOOR`
    // need not equal their vector index in `ws.crates`).
    let mut crate_id_to_idx: HashMap<CrateId, usize> = HashMap::with_capacity(nc * 2usize + 4usize);
    for ci in 0usize..nc {
        let _ = crate_id_to_idx.insert(ws.crates[ci].crate_id, ci);
    }

    let lang_cidx_opt = match crate_id_to_idx.get(&CrateId::LANG) {
        Option::Some(idx) => Option::Some(*idx),
        Option::None => Option::None,
    };

    let empty_prefix: Vec<String> = Vec::new();
    for cidx in 0usize..nc {
        let krate = &ws.crates[cidx];
        let mut seen: Vec<bool> = Vec::with_capacity(nc);
        for _ in 0usize..nc {
            seen.push(false);
        }
        seen.update(cidx, |b| { *b = true; });
        if ws.root_crate_idx < nc {
            seen.update(ws.root_crate_idx, |b| { *b = true; });
        }
        // `CrateId::LANG` defines the language prelude (`Option`, `Copy`, `[T]`, `str`, ints), so it
        // runs first without waiting on crates that themselves use the prelude.
        if let Option::Some(lang_dep) = lang_cidx_opt {
            if cidx == lang_dep {
                continue;
            }
            if lang_dep < nc && !seen[lang_dep] {
                seen.update(lang_dep, |b| { *b = true; });
                dependents.update(lang_dep, |v| { v.push(cidx); });
                in_deg.update(cidx, |d| { *d += 1usize; });
            }
        }

        for di in 0usize..krate.dep_names.len() {
            if let Option::Some(dref) = ws.exports.crate_by_name.get(&krate.dep_names[di]) {
                let dep = *dref;
                if dep < nc && !seen[dep] {
                    seen.update(dep, |b| { *b = true; });
                    dependents.update(dep, |v| { v.push(cidx); });
                    in_deg.update(cidx, |d| { *d += 1usize; });
                }
            }
        }
        for di in 0usize..krate.dep_crate_ids.len() {
            if let Option::Some(dref) = crate_id_to_idx.get(&krate.dep_crate_ids[di]) {
                let dep = *dref;
                if dep < nc && !seen[dep] {
                    seen.update(dep, |b| { *b = true; });
                    dependents.update(dep, |v| { v.push(cidx); });
                    in_deg.update(cidx, |d| { *d += 1usize; });
                }
            }
        }
        for fi in 0usize..krate.files.len() {
            let lf = &krate.files[fi];
            for ii in 0u32..lf.ast.items.len() {
                let iid = lf.ast.items.at(ii);
                if let Option::Some(it) = krate.arena.items.get(iid) {
                    if let ItemKind::Use(ut) = &it.kind {
                        let mut paths: Vec<Vec<String>> = Vec::new();
                        ws_flatten_use_tree(lf.source.as_str(), ut, &empty_prefix, &mut paths);
                        for pi in 0usize..paths.len() {
                            if paths[pi].len() > 0usize {
                                if let Option::Some(dref) = ws.exports.crate_by_name.get(&paths[pi][0usize]) {
                                    let dep = *dref;
                                    if dep < nc && !seen[dep] {
                                        seen.update(dep, |b| { *b = true; });
                                        dependents.update(dep, |v| { v.push(cidx); });
                                        in_deg.update(cidx, |d| { *d += 1usize; });
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    let mut placed: Vec<bool> = Vec::with_capacity(nc);
    for _ in 0usize..nc {
        placed.push(false);
    }
    let mut order: Vec<usize> = Vec::with_capacity(nc);
    let mut progressed = true;
    while progressed {
        progressed = false;
        let mut pick: Option<usize> = Option::None;
        for i in 0usize..nc {
            if i == ws.root_crate_idx {
                continue;
            }
            if !placed[i] && in_deg[i] == 0usize {
                pick = Option::Some(i);
                break;
            }
        }
        if let Option::Some(u) = pick {
            progressed = true;
            placed.update(u, |b| { *b = true; });
            order.push(u);
            for k in 0usize..dependents[u].len() {
                let v = dependents[u][k];
                if in_deg[v] > 0usize {
                    in_deg.update(v, |d| { *d -= 1usize; });
                }
            }
        }
    }
    for i in 0usize..nc {
        if i != ws.root_crate_idx && !placed[i] {
            placed.update(i, |b| { *b = true; });
            order.push(i);
        }
    }
    if ws.root_crate_idx < nc && !placed[ws.root_crate_idx] {
        order.push(ws.root_crate_idx);
    }
    order
}

/// Computes an intra-crate O(F + E) topological order over file groups `(group_lo, group_hi)`
/// by scanning each group's `use crate::...` and `use <self_alias>::...` imports so defining
/// modules are checked and recorded before modules in the same crate that import them.
fn ws_compute_group_topo_order(
    krate: &LoadedCrate,
    explicit_cnt: usize,
) -> Vec<(usize, usize)> with Alloc + div {
    let nf = krate.files.len();
    let mut groups: Vec<(usize, usize)> = Vec::new();
    let mut g_lo: usize = 0usize;
    while g_lo < nf {
        let g_hi = if g_lo == 0usize { explicit_cnt } else { g_lo + 1usize };
        groups.push((g_lo, g_hi));
        g_lo = g_hi;
    }
    let ng = groups.len();
    if ng <= 1usize {
        return groups;
    }

    let mut mod_to_group: HashMap<String, usize> = HashMap::with_capacity(nf * 2usize + 8usize);
    let mut leaf_counts: HashMap<String, usize> = HashMap::with_capacity(nf * 2usize + 8usize);
    let mut leaf_to_group: HashMap<String, usize> = HashMap::with_capacity(nf * 2usize + 8usize);
    for g in 0usize..ng {
        let (lo, hi) = groups[g];
        for fi in lo..hi {
            let mstr = &krate.files[fi].mod_path_str;
            if !mstr.is_empty() {
                let _ = mod_to_group.insert(mstr.clone(), g);
                let leaf = ws_mod_path_leaf(mstr.as_str());
                if !leaf.is_empty() {
                    let prev = match leaf_counts.get(&leaf) {
                        Option::Some(c) => *c,
                        Option::None => 0usize,
                    };
                    let _ = leaf_counts.insert(leaf.clone(), prev + 1usize);
                    let _ = leaf_to_group.insert(leaf, g);
                }
            }
        }
    }

    let mut self_aliases: HashMap<String, bool> = HashMap::with_capacity(krate.aliases.len() * 2usize + 4usize);
    let _ = self_aliases.insert(krate.name.clone(), true);
    for ai in 0usize..krate.aliases.len() {
        let _ = self_aliases.insert(krate.aliases[ai].clone(), true);
    }

    let mut dependents: Vec<Vec<usize>> = Vec::with_capacity(ng);
    let mut in_deg: Vec<usize> = Vec::with_capacity(ng);
    for _ in 0usize..ng {
        dependents.push(Vec::new());
        in_deg.push(0usize);
    }

    let empty_prefix: Vec<String> = Vec::new();
    for g in 0usize..ng {
        let (lo, hi) = groups[g];
        let mut seen: HashMap<usize, bool> = HashMap::new();
        for fi in lo..hi {
            let lf = &krate.files[fi];
            let parent_mod = ws_mod_path_parent(lf.mod_path_str.as_str());
            for ii in 0u32..lf.ast.items.len() {
                let iid = lf.ast.items.at(ii);
                if let Option::Some(it) = krate.arena.items.get(iid) {
                    if let ItemKind::Use(ut) = &it.kind {
                        let mut paths: Vec<Vec<String>> = Vec::new();
                        ws_flatten_use_tree(lf.source.as_str(), ut, &empty_prefix, &mut paths);
                        for pi in 0usize..paths.len() {
                            let segs = &paths[pi];
                            if segs.len() < 2usize {
                                continue;
                            }
                            let head = segs[0usize].as_str();
                            let is_local = head == "crate" || self_aliases.contains_key(&segs[0usize]);
                            if !is_local {
                                continue;
                            }
                            // Match longest prefix `segs[1..k]` against `mod_to_group`, then parent-relative, then unique leaf.
                            let max_k = if segs.len() > 1usize { segs.len() } else { 1usize };
                            let mut found_dep: Option<usize> = Option::None;
                            let mut k = max_k;
                            while k >= 2usize {
                                let mut cand = String::new();
                                for si in 1usize..k {
                                    if si > 1usize {
                                        cand.push_str("::");
                                    }
                                    cand.push_str(segs[si].as_str());
                                }
                                if let Option::Some(dg_ref) = mod_to_group.get(&cand) {
                                    found_dep = Option::Some(*dg_ref);
                                    break;
                                }
                                if !parent_mod.is_empty() {
                                    let rel = ws_join_mod_path(parent_mod.as_str(), cand.as_str());
                                    if let Option::Some(dg_ref) = mod_to_group.get(&rel) {
                                        found_dep = Option::Some(*dg_ref);
                                        break;
                                    }
                                }
                                if k == 2usize {
                                    if let Option::Some(cnt) = leaf_counts.get(&cand) {
                                        if *cnt == 1usize {
                                            if let Option::Some(dg_ref) = leaf_to_group.get(&cand) {
                                                found_dep = Option::Some(*dg_ref);
                                                break;
                                            }
                                        }
                                    }
                                }
                                k -= 1usize;
                            }
                            if let Option::Some(dep_g) = found_dep {
                                if dep_g != g && !seen.contains_key(&dep_g) {
                                    let _ = seen.insert(dep_g, true);
                                    dependents.update(dep_g, |v| { v.push(g); });
                                    in_deg.update(g, |d| { *d += 1usize; });
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    let mut placed: Vec<bool> = Vec::with_capacity(ng);
    for _ in 0usize..ng {
        placed.push(false);
    }
    let mut order: Vec<(usize, usize)> = Vec::with_capacity(ng);
    let mut progressed = true;
    while progressed {
        progressed = false;
        let mut pick: Option<usize> = Option::None;
        for g in 0usize..ng {
            if !placed[g] && in_deg[g] == 0usize {
                pick = Option::Some(g);
                break;
            }
        }
        if let Option::Some(u) = pick {
            progressed = true;
            placed.update(u, |b| { *b = true; });
            order.push(groups[u]);
            for k in 0usize..dependents[u].len() {
                let v = dependents[u][k];
                if in_deg[v] > 0usize {
                    in_deg.update(v, |d| { *d -= 1usize; });
                }
            }
        }
    }
    for g in 0usize..ng {
        if !placed[g] {
            order.push(groups[g]);
        }
    }
    order
}

fn ws_open_ast_to_hir(open_mod: OpenAst, is_ghost: bool) -> HirOpenScope {
    match open_mod {
        OpenAst::Pub(_) => HirOpenScope::Pub,
        OpenAst::Crate(_) => HirOpenScope::Crate,
        OpenAst::Bare(_) => HirOpenScope::Module,
        OpenAst::None => if is_ghost { HirOpenScope::Module } else { HirOpenScope::Closed },
    }
}

fn ws_type_last_seg_name(src: &str, arena: &AstArena, tid: TypeId) -> String with Alloc {
    if let Option::Some(t) = arena.types.get(tid) {
        if let TypeKind::Path { path: tp, .. } = &t.kind {
            if tp.segs.len() > 0usize {
                return ws_path_seg_str(src, tp.segs[tp.segs.len() - 1usize].kind);
            }
        }
    }
    String::new()
}

struct WsCrateOpenTracked {
    defs: Vec<(DefId, HirOpenScope, bool)>,
    paths: Vec<(String, HirOpenScope, bool)>,
    local_only_paths: Vec<String>,
}

impl Drop for WsCrateOpenTracked {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let WsCrateOpenTracked { defs, paths, local_only_paths } = self;
        let _ = (defs, paths, local_only_paths);
    }
}

fn ws_insert_open_path_if_stronger(
    ext_open_map: &mut ExternOpenMap,
    path: String,
    scope: HirOpenScope,
    same_crate: bool,
    is_ghost: bool,
) with Alloc {
    let should_write = match ext_open_map.lookup_path(&path) {
        Option::Some(prev) => {
            if scope.rank() > prev.open_scope.rank() {
                true
            } else if is_ghost && !prev.is_ghost {
                true
            } else if same_crate && !prev.same_crate && scope.rank() >= prev.open_scope.rank() {
                true
            } else {
                false
            }
        }
        Option::None => true,
    };
    if should_write {
        ext_open_map.insert_path(path, scope, same_crate, is_ghost);
    }
}

fn ws_prescan_items_range(
    ws: &LoadedWorkspace,
    cidx: usize,
    krate: &LoadedCrate,
    src: &str,
    mod_path: &str,
    items: IdRange<Item>,
    ext_type_env: &mut WorkspaceTypeEnv,
    ext_own_map: &mut ExternOwnershipMap,
    ext_open_map: &mut ExternOpenMap,
    tracked: &mut WsCrateOpenTracked,
    limit: u32,
) with Alloc
    decreases limit
{
    if limit == 0u32 {
        return;
    }
    let next = limit - 1u32;
    let arena = &krate.arena;
    for ii in 0u32..items.len() {
        let iid = items.at(ii);
        let Option::Some(it) = arena.items.get(iid) else {
            continue;
        };
        let is_ghost = it.mods.ghost_span.is_some();
        let is_linear = it.mods.linear_span.is_some();
        let open_scope = ws_open_ast_to_hir(it.mods.open_mod, is_ghost);

        match &it.kind {
            ItemKind::Mod(m) => {
                if let Option::Some(ib) = &m.inline_body {
                    let mname = ws_decl_ident_str(src, m.name);
                    if !mname.is_empty() {
                        let sub_mod = ws_join_mod_path(mod_path, mname.as_str());
                        ws_prescan_items_range(
                            ws,
                            cidx,
                            krate,
                            src,
                            sub_mod.as_str(),
                            ib.items,
                            ext_type_env,
                            ext_own_map,
                            ext_open_map,
                            tracked,
                            next,
                        );
                    }
                }
            }
            ItemKind::Impl(imp) => {
                let self_name = ws_type_last_seg_name(src, arena, imp.self_ty);
                if !self_name.is_empty() {
                    for mi in 0usize..imp.members.len() {
                        let mem = &imp.members[mi];
                        if let ImplMemberKind::Fn(f) = &mem.kind {
                            let mname = ws_decl_ident_str(src, f.name);
                            if mname.is_empty() {
                                continue;
                            }
                            let mg = is_ghost || mem.mods.ghost_span.is_some();
                            let ms = ws_open_ast_to_hir(mem.mods.open_mod, mg);
                            if ms == HirOpenScope::Closed && !mg {
                                continue;
                            }
                            let ty_meth = ws_join_mod_path(self_name.as_str(), mname.as_str());
                            ws_insert_open_path_if_stronger(ext_open_map, ty_meth.clone(), ms, true, mg);
                            tracked.paths.push((ty_meth.clone(), ms, mg));
                            if !mod_path.is_empty() {
                                let mp_tm = ws_join_mod_path(mod_path, ty_meth.as_str());
                                ws_insert_open_path_if_stronger(ext_open_map, mp_tm.clone(), ms, true, mg);
                                tracked.paths.push((mp_tm.clone(), ms, mg));
                                let crate_tm = ws_join_mod_path("crate", mp_tm.as_str());
                                ext_open_map.insert_path(crate_tm.clone(), ms, true, mg);
                                tracked.local_only_paths.push(crate_tm);
                                for ai in 0usize..krate.aliases.len() {
                                    let al_tm = ws_join_mod_path(krate.aliases[ai].as_str(), mp_tm.as_str());
                                    ws_insert_open_path_if_stronger(ext_open_map, al_tm.clone(), ms, true, mg);
                                    tracked.paths.push((al_tm, ms, mg));
                                }
                            } else {
                                let crate_tm = ws_join_mod_path("crate", ty_meth.as_str());
                                ext_open_map.insert_path(crate_tm.clone(), ms, true, mg);
                                tracked.local_only_paths.push(crate_tm);
                                for ai in 0usize..krate.aliases.len() {
                                    let al_tm = ws_join_mod_path(krate.aliases[ai].as_str(), ty_meth.as_str());
                                    ws_insert_open_path_if_stronger(ext_open_map, al_tm.clone(), ms, true, mg);
                                    tracked.paths.push((al_tm, ms, mg));
                                }
                            }
                        }
                    }
                }
            }
            ItemKind::Trait(tr) => {
                let tname = ws_decl_ident_str(src, tr.name);
                if !tname.is_empty() {
                    if let Option::Some(exp) = ws_lookup_crate_export(ws, cidx, mod_path, tname.as_str()) {
                        let edef = ws_export_def(exp.def_id);
                        if is_ghost {
                            let _ = ext_type_env.ghost_defs.insert(edef, true);
                            ext_open_map.insert_def(edef, open_scope, true, true);
                            tracked.defs.push((edef, open_scope, true));
                            ws_insert_open_path_if_stronger(ext_open_map, tname.clone(), open_scope, true, true);
                            tracked.paths.push((tname.clone(), open_scope, true));
                        }
                    }
                    for mi in 0usize..tr.members.len() {
                        let mem = &tr.members[mi];
                        if let TraitMemberKind::Fn(f) = &mem.kind {
                            let mname = ws_decl_ident_str(src, f.name);
                            if !mname.is_empty() {
                                let mg = is_ghost || mem.mods.ghost_span.is_some();
                                let ms = ws_open_ast_to_hir(mem.mods.open_mod, mg);
                                if ms != HirOpenScope::Closed || mg {
                                    let tr_meth = ws_join_mod_path(tname.as_str(), mname.as_str());
                                    ws_insert_open_path_if_stronger(ext_open_map, tr_meth.clone(), ms, true, mg);
                                    tracked.paths.push((tr_meth, ms, mg));
                                }
                            }
                        }
                    }
                }
            }
            _ => {
                if let Option::Some(nm) = ws_item_decl_name(src, &it.kind) {
                    if !nm.is_empty() {
                        let is_type_item = match &it.kind {
                            ItemKind::Struct(_) | ItemKind::Enum(_) | ItemKind::TypeAlias(_) => true,
                            _ => false,
                        };
                        if let Option::Some(exp) = ws_lookup_crate_export(ws, cidx, mod_path, nm.as_str()) {
                            let edef = ws_export_def(exp.def_id);
                            if is_linear {
                                let _ = ext_type_env.linear_defs.insert(edef, true);
                                ext_own_map.register_linear(edef);
                            } else if is_ghost {
                                let _ = ext_type_env.ghost_defs.insert(edef, true);
                                ext_own_map.register_ghost(edef);
                            }
                            let is_fn_item = match &it.kind {
                                ItemKind::Fn(_) => true,
                                _ => false,
                            };
                            if open_scope != HirOpenScope::Closed || is_ghost || is_fn_item {
                                ext_open_map.insert_def(edef, open_scope, true, is_ghost);
                                tracked.defs.push((edef, open_scope, is_ghost));
                            }
                        }
                        if open_scope != HirOpenScope::Closed || (is_type_item && is_ghost) {
                            if !mod_path.is_empty() {
                                let mp_n = ws_join_mod_path(mod_path, nm.as_str());
                                ws_insert_open_path_if_stronger(ext_open_map, mp_n.clone(), open_scope, true, is_ghost);
                                tracked.paths.push((mp_n.clone(), open_scope, is_ghost));
                                let crate_n = ws_join_mod_path("crate", mp_n.as_str());
                                ext_open_map.insert_path(crate_n.clone(), open_scope, true, is_ghost);
                                tracked.local_only_paths.push(crate_n);
                                for ai in 0usize..krate.aliases.len() {
                                    let al_n = ws_join_mod_path(krate.aliases[ai].as_str(), mp_n.as_str());
                                    ws_insert_open_path_if_stronger(ext_open_map, al_n.clone(), open_scope, true, is_ghost);
                                    tracked.paths.push((al_n, open_scope, is_ghost));
                                }
                            } else {
                                let crate_n = ws_join_mod_path("crate", nm.as_str());
                                ext_open_map.insert_path(crate_n.clone(), open_scope, true, is_ghost);
                                tracked.local_only_paths.push(crate_n);
                                for ai in 0usize..krate.aliases.len() {
                                    let al_n = ws_join_mod_path(krate.aliases[ai].as_str(), nm.as_str());
                                    ws_insert_open_path_if_stronger(ext_open_map, al_n.clone(), open_scope, true, is_ghost);
                                    tracked.paths.push((al_n, open_scope, is_ghost));
                                }
                            }
                            if is_type_item && is_ghost {
                                ws_insert_open_path_if_stronger(ext_open_map, nm.clone(), open_scope, true, true);
                                tracked.paths.push((nm, open_scope, true));
                            }
                        }
                    }
                }
            }
        }
    }
}

/// Pre-scans one crate's ASTs in O(items_in_crate) to populate `ext_open_map` (with
/// `same_crate = true` for `open(crate)`/`open(pub)`/`ghost`) plus `ghost`/`linear` modifiers
/// before its file groups run, eliminating intra-crate file-order sensitivity.
fn ws_prescan_crate_open_and_mods(
    ws: &LoadedWorkspace,
    cidx: usize,
    ext_type_env: &mut WorkspaceTypeEnv,
    ext_own_map: &mut ExternOwnershipMap,
    ext_open_map: &mut ExternOpenMap,
) -> WsCrateOpenTracked with Alloc {
    let mut tracked = WsCrateOpenTracked {
        defs: Vec::new(),
        paths: Vec::new(),
        local_only_paths: Vec::new(),
    };
    let krate = &ws.crates[cidx];
    for fi in 0usize..krate.files.len() {
        let lf = &krate.files[fi];
        ws_prescan_items_range(
            ws,
            cidx,
            krate,
            lf.source.as_str(),
            lf.mod_path_str.as_str(),
            lf.ast.items,
            ext_type_env,
            ext_own_map,
            ext_open_map,
            &mut tracked,
            16u32,
        );
    }
    tracked
}

fn ws_has_type_alias_range(arena: &AstArena, items: IdRange<Item>, limit: u32) -> bool
    decreases limit
{
    if limit == 0u32 {
        return false;
    }
    let next = limit - 1u32;
    for ii in 0u32..items.len() {
        let iid = items.at(ii);
        if let Option::Some(it) = arena.items.get(iid) {
            match &it.kind {
                ItemKind::TypeAlias(ta) => {
                    if ta.aliased.is_some() {
                        return true;
                    }
                }
                ItemKind::Mod(m) => {
                    if let Option::Some(ib) = &m.inline_body {
                        if ws_has_type_alias_range(arena, ib.items, next) {
                            return true;
                        }
                    }
                }
                _ => {}
            }
        }
    }
    false
}

fn ws_resolve_use_target_mod(
    ws: &LoadedWorkspace,
    cidx: usize,
    file_mod_parts: &Vec<String>,
    mod_path: &str,
    segs: &Vec<String>,
    mod_end: usize,
) -> Option<(usize, String)> with Alloc {
    if segs.len() == 0usize || mod_end == 0usize {
        return Option::None;
    }
    let head = segs[0usize].as_str();
    let mut target_mod = String::new();
    if head == "crate" {
        for si in 1usize..mod_end {
            if !target_mod.is_empty() {
                target_mod.push_str("::");
            }
            target_mod.push_str(segs[si].as_str());
        }
        Option::Some((cidx, target_mod))
    } else if head == "self" {
        target_mod = String::from_str(mod_path);
        for si in 1usize..mod_end {
            target_mod = ws_join_mod_path(target_mod.as_str(), segs[si].as_str());
        }
        Option::Some((cidx, target_mod))
    } else if head == "super" {
        let mut sup_cnt: usize = 0usize;
        while sup_cnt < mod_end && segs[sup_cnt].as_str() == "super"
            decreases mod_end - sup_cnt
        {
            sup_cnt += 1usize;
        }
        let keep = if file_mod_parts.len() > sup_cnt {
            file_mod_parts.len() - sup_cnt
        } else {
            0usize
        };
        for pi in 0usize..keep {
            if !target_mod.is_empty() {
                target_mod.push_str("::");
            }
            target_mod.push_str(file_mod_parts[pi].as_str());
        }
        for si in sup_cnt..mod_end {
            target_mod = ws_join_mod_path(target_mod.as_str(), segs[si].as_str());
        }
        Option::Some((cidx, target_mod))
    } else if let Option::Some(tcidx_ref) = ws.exports.crate_by_name.get(&segs[0usize]) {
        for si in 1usize..mod_end {
            if !target_mod.is_empty() {
                target_mod.push_str("::");
            }
            target_mod.push_str(segs[si].as_str());
        }
        Option::Some((*tcidx_ref, target_mod))
    } else {
        Option::None
    }
}

fn ws_prescan_collect_uses(
    ws: &LoadedWorkspace,
    cidx: usize,
    src: &str,
    arena: &AstArena,
    file_mod_parts: &Vec<String>,
    mod_path: &str,
    items: IdRange<Item>,
    ws_lang_map: &HashMap<String, DefId>,
    ext_type_env: &WorkspaceTypeEnv,
) -> HashMap<String, DefId> with Alloc + div {
    let mut name_map: HashMap<String, DefId> = HashMap::new();
    // Seed prelude type names (`Option`, `Result`, `Seq`).
    if let Option::Some(d) = ws_lang_map.get(&String::from_str("option")) {
        let _ = name_map.insert(String::from_str("Option"), ext_type_env.canonical_def(*d));
    }
    if let Option::Some(d) = ws_lang_map.get(&String::from_str("result")) {
        let _ = name_map.insert(String::from_str("Result"), ext_type_env.canonical_def(*d));
    }
    if let Option::Some(d) = ws_lang_map.get(&String::from_str("seq")) {
        let _ = name_map.insert(String::from_str("Seq"), ext_type_env.canonical_def(*d));
    }
    // Seed items declared in the current module from `ws.exports`.
    if cidx < ws.exports.crates.len() {
        let mkey = String::from_str(mod_path);
        if let Option::Some(midx_ref) = ws.exports.crates[cidx].mod_by_path.get(&mkey) {
            let m = &ws.exports.crates[cidx].modules[*midx_ref];
            m.items.for_each(|nm, idx_ref: &usize| {
                let it = &ws.exports.items[*idx_ref];
                let cd = ext_type_env.canonical_def(ws_export_def(it.def_id));
                let _ = name_map.insert(nm.clone(), cd);
            });
        }
    }
    // Seed explicit `use` imports in this scope.
    let empty_prefix: Vec<String> = Vec::new();
    for ii in 0u32..items.len() {
        let iid = items.at(ii);
        if let Option::Some(it) = arena.items.get(iid) {
            if let ItemKind::Use(ut) = &it.kind {
                let mut entries: Vec<WsAliasedUse> = Vec::new();
                ws_flatten_use_tree_aliased(src, ut, &empty_prefix, &mut entries);
                for ei in 0usize..entries.len() {
                    let segs = &entries[ei].segs;
                    let bname = &entries[ei].bound_name;
                    if segs.len() >= 2usize {
                        let target_name = segs[segs.len() - 1usize].as_str();
                        if let Option::Some((tcidx, target_mod)) = ws_resolve_use_target_mod(
                            ws,
                            cidx,
                            file_mod_parts,
                            mod_path,
                            segs,
                            segs.len() - 1usize,
                        ) {
                            if let Option::Some(dst_exp) = ws_lookup_crate_export(ws, tcidx, target_mod.as_str(), target_name) {
                                let cd = ext_type_env.canonical_def(ws_export_def(dst_exp.def_id));
                                let _ = name_map.insert(bname.clone(), cd);
                            }
                        }
                    }
                }
            }
        }
    }
    name_map
}

fn ws_prescan_subst_ty(
    ty: TyId,
    args: &[GenericArgTy],
    arena: &mut TyArena,
    limit: u32,
) -> TyId with Alloc
    decreases limit
{
    if limit == 0u32 || args.len() == 0usize {
        return ty;
    }
    let next = limit - 1u32;
    let mut tag: u8 = 0u8;
    let mut is_mut_f = false;
    let mut is_static_f = false;
    let mut fb_lt: Option<u32> = Option::None;
    let mut inner_id = ty;
    let mut arr_len = ConstVal::U64(0u64);
    let mut adt_def = DefId::new(CrateId::LOCAL, 0u32);
    let mut sub_tys: Vec<TyId> = Vec::new();
    let mut adt_args: Vec<GenericArgTy> = Vec::new();
    let mut ret_id = ty;
    match arena.tys.get(ty) {
        Option::None => return ty,
        Option::Some(t) => match &t.kind {
            TyKind::Param { index, .. } => {
                let idx = *index as usize;
                if idx < args.len() {
                    if let GenericArgTy::Type(rt) = &args[idx] {
                        return *rt;
                    }
                }
                return ty;
            }
            TyKind::Ref { is_mut, is_static, fallback_lifetime, inner } => {
                tag = 1u8;
                is_mut_f = *is_mut;
                is_static_f = *is_static;
                fb_lt = *fallback_lifetime;
                inner_id = *inner;
            }
            TyKind::RawPtr { is_mut, inner } => {
                tag = 2u8;
                is_mut_f = *is_mut;
                inner_id = *inner;
            }
            TyKind::Slice(e) => {
                tag = 3u8;
                inner_id = *e;
            }
            TyKind::Array { elem, len } => {
                tag = 4u8;
                inner_id = *elem;
                arr_len = *len;
            }
            TyKind::Tuple(ts) => {
                tag = 5u8;
                for i in 0usize..ts.len() { sub_tys.push(ts[i]); }
            }
            TyKind::Adt { def, args: a } => {
                tag = 6u8;
                adt_def = *def;
                for i in 0usize..a.len() {
                    match &a[i] {
                        GenericArgTy::Type(at) => adt_args.push(GenericArgTy::Type(*at)),
                        GenericArgTy::Const(cv) => adt_args.push(GenericArgTy::Const(*cv)),
                        GenericArgTy::Lifetime(l) => adt_args.push(GenericArgTy::Lifetime(*l)),
                        GenericArgTy::Effect(r) => adt_args.push(GenericArgTy::Effect(r.clone_row())),
                    }
                }
            }
            TyKind::GhostFn { params, ret } => {
                tag = 7u8;
                for i in 0usize..params.len() { sub_tys.push(params[i]); }
                ret_id = *ret;
            }
            _ => {}
        },
    }
    if tag == 1u8 {
        let ni = ws_prescan_subst_ty(inner_id, args, arena, next);
        return if ni == inner_id { ty } else { arena.alloc(TyKind::Ref { is_mut: is_mut_f, is_static: is_static_f, fallback_lifetime: fb_lt, inner: ni }) };
    }
    if tag == 2u8 {
        let ni = ws_prescan_subst_ty(inner_id, args, arena, next);
        return if ni == inner_id { ty } else { arena.alloc(TyKind::RawPtr { is_mut: is_mut_f, inner: ni }) };
    }
    if tag == 3u8 {
        let ni = ws_prescan_subst_ty(inner_id, args, arena, next);
        return if ni == inner_id { ty } else { arena.alloc(TyKind::Slice(ni)) };
    }
    if tag == 4u8 {
        let ni = ws_prescan_subst_ty(inner_id, args, arena, next);
        let nl = match arr_len {
            ConstVal::Param(ci) => {
                if (ci as usize) < args.len() {
                    match &args[ci as usize] {
                        GenericArgTy::Const(c) => *c,
                        _ => arr_len,
                    }
                } else {
                    arr_len
                }
            }
            other => other,
        };
        return if ni == inner_id && nl == arr_len { ty } else { arena.alloc(TyKind::Array { elem: ni, len: nl }) };
    }
    if tag == 5u8 {
        let mut out: Vec<TyId> = Vec::with_capacity(sub_tys.len());
        for i in 0usize..sub_tys.len() {
            out.push(ws_prescan_subst_ty(sub_tys[i], args, arena, next));
        }
        return arena.alloc(TyKind::Tuple(out));
    }
    if tag == 6u8 {
        let mut nargs: Vec<GenericArgTy> = Vec::with_capacity(adt_args.len());
        for i in 0usize..adt_args.len() {
            match &adt_args[i] {
                GenericArgTy::Type(at) => nargs.push(GenericArgTy::Type(ws_prescan_subst_ty(*at, args, arena, next))),
                GenericArgTy::Const(ConstVal::Param(ci)) => {
                    if (*ci as usize) < args.len() {
                        match &args[*ci as usize] {
                            GenericArgTy::Const(c) => nargs.push(GenericArgTy::Const(*c)),
                            _ => nargs.push(GenericArgTy::Const(ConstVal::Param(*ci))),
                        }
                    } else {
                        nargs.push(GenericArgTy::Const(ConstVal::Param(*ci)));
                    }
                }
                GenericArgTy::Const(cv) => nargs.push(GenericArgTy::Const(*cv)),
                GenericArgTy::Lifetime(l) => nargs.push(GenericArgTy::Lifetime(*l)),
                GenericArgTy::Effect(r) => nargs.push(GenericArgTy::Effect(r.clone_row())),
            }
        }
        return arena.alloc(TyKind::Adt { def: adt_def, args: nargs });
    }
    if tag == 7u8 {
        let mut nps: Vec<TyId> = Vec::with_capacity(sub_tys.len());
        for i in 0usize..sub_tys.len() {
            nps.push(ws_prescan_subst_ty(sub_tys[i], args, arena, next));
        }
        let nr = ws_prescan_subst_ty(ret_id, args, arena, next);
        return arena.alloc(TyKind::GhostFn { params: nps, ret: nr });
    }
    ty
}

fn ws_lower_prescan_ty(
    ws: &LoadedWorkspace,
    cidx: usize,
    src: &str,
    arena: &AstArena,
    file_mod_parts: &Vec<String>,
    mod_path: &str,
    name_map: &HashMap<String, DefId>,
    type_params: &HashMap<String, u32>,
    const_params: &HashMap<String, u32>,
    tid: TypeId,
    ext_type_env: &mut WorkspaceTypeEnv,
    limit: u32,
) -> Option<TyId> with Alloc
    decreases limit
{
    if limit == 0u32 {
        return Option::None;
    }
    let next = limit - 1u32;
    let Option::Some(t) = arena.types.get(tid) else {
        return Option::None;
    };
    match &t.kind {
        TypeKind::Never => Option::Some(ext_type_env.arena.alloc(TyKind::Prim(PrimTy::Never))),
        TypeKind::Ref { label, is_mut, inner } => {
            let inn = ws_lower_prescan_ty(
                ws, cidx, src, arena, file_mod_parts, mod_path, name_map, type_params, const_params, *inner, ext_type_env, next,
            )?;
            Option::Some(ext_type_env.arena.alloc(TyKind::Ref {
                is_mut: *is_mut,
                is_static: match label {
                    Option::Some(sp) => match src.get(sp.lo as usize, sp.hi as usize) {
                        Option::Some(text) => text == "'static",
                        Option::None => false,
                    },
                    Option::None => false,
                },
                fallback_lifetime: Option::None,
                inner: inn,
            }))
        }
        TypeKind::RawPtr { is_mut, inner } => {
            let inn = ws_lower_prescan_ty(
                ws, cidx, src, arena, file_mod_parts, mod_path, name_map, type_params, const_params, *inner, ext_type_env, next,
            )?;
            Option::Some(ext_type_env.arena.alloc(TyKind::RawPtr { is_mut: *is_mut, inner: inn }))
        }
        TypeKind::Slice(inner) => {
            let inn = ws_lower_prescan_ty(
                ws, cidx, src, arena, file_mod_parts, mod_path, name_map, type_params, const_params, *inner, ext_type_env, next,
            )?;
            Option::Some(ext_type_env.arena.alloc(TyKind::Slice(inn)))
        }
        TypeKind::Tuple(ts) => {
            let mut out: Vec<TyId> = Vec::with_capacity(ts.len());
            for i in 0usize..ts.len() {
                let et = ws_lower_prescan_ty(
                    ws, cidx, src, arena, file_mod_parts, mod_path, name_map, type_params, const_params, ts[i], ext_type_env, next,
                )?;
                out.push(et);
            }
            Option::Some(ext_type_env.arena.alloc(TyKind::Tuple(out)))
        }
        TypeKind::GhostFn { params, ret } => {
            let mut ps: Vec<TyId> = Vec::with_capacity(params.len());
            for i in 0usize..params.len() {
                let pt = ws_lower_prescan_ty(
                    ws, cidx, src, arena, file_mod_parts, mod_path, name_map, type_params, const_params, params[i], ext_type_env, next,
                )?;
                ps.push(pt);
            }
            let rt = ws_lower_prescan_ty(
                ws, cidx, src, arena, file_mod_parts, mod_path, name_map, type_params, const_params, *ret, ext_type_env, next,
            )?;
            Option::Some(ext_type_env.arena.alloc(TyKind::GhostFn { params: ps, ret: rt }))
        }
        TypeKind::Path { path, index_expr } => {
            if index_expr.is_some() || path.segs.len() == 0usize {
                return Option::None;
            }
            let last = path.segs.len() - 1usize;
            let mut args: Vec<GenericArgTy> = Vec::new();
            if let Option::Some(gargs) = &path.segs[last].args {
                for i in 0usize..gargs.len() {
                    match &gargs[i] {
                        GenericArgAst::TypeOrRow(ts, _) => {
                            if ts.len() != 1usize {
                                return Option::None;
                            }
                            let mut handled_const = false;
                            if let Option::Some(at) = arena.types.get(ts[0usize]) {
                                if let TypeKind::Path { path: ap, index_expr: Option::None } = &at.kind {
                                    if ap.segs.len() == 1usize {
                                        let anm = ws_path_seg_str(src, ap.segs[0usize].kind);
                                        if let Option::Some(ci) = const_params.get(&anm) {
                                            args.push(GenericArgTy::Const(ConstVal::Param(*ci)));
                                            handled_const = true;
                                        }
                                    }
                                }
                            }
                            if !handled_const {
                                let lt = ws_lower_prescan_ty(
                                    ws, cidx, src, arena, file_mod_parts, mod_path, name_map, type_params, const_params, ts[0usize], ext_type_env, next,
                                )?;
                                args.push(GenericArgTy::Type(lt));
                            }
                        }
                        GenericArgAst::Const(ConstArgAst::Int { neg: false, lit, .. }) => {
                            let Option::Some(v) = lit.value_u64 else { return Option::None; };
                            args.push(GenericArgTy::Const(ConstVal::U64(v)));
                        }
                        GenericArgAst::Const(ConstArgAst::Bool(b, _)) => {
                            args.push(GenericArgTy::Const(ConstVal::Bool(*b)));
                        }
                        _ => return Option::None,
                    }
                }
            }
            if path.segs.len() == 1usize {
                let nm = ws_path_seg_str(src, path.segs[0usize].kind);
                if let Option::Some(pidx) = type_params.get(&nm) {
                    return Option::Some(ext_type_env.arena.alloc(TyKind::Param { index: *pidx, span: t.span }));
                }
                if let Option::Some(prim) = ws_prim_key_to_prim_ty(nm.as_str()) {
                    return Option::Some(ext_type_env.arena.alloc(TyKind::Prim(prim)));
                }
                let Option::Some(def_ref) = name_map.get(&nm) else {
                    return Option::None;
                };
                let cd = ext_type_env.canonical_def(*def_ref);
                if let Option::Some(ta) = ext_type_env.type_aliases.get(&cd) {
                    let ta_copy = *ta;
                    if ta_copy.param_count == 0usize {
                        return Option::Some(ta_copy.aliased);
                    }
                    if args.len() == ta_copy.param_count {
                        return Option::Some(ws_prescan_subst_ty(ta_copy.aliased, args.as_slice(), &mut ext_type_env.arena, 24u32));
                    }
                    return Option::None;
                }
                return Option::Some(ext_type_env.arena.alloc(TyKind::Adt { def: cd, args }));
            }
            let mut seg_strs: Vec<String> = Vec::with_capacity(path.segs.len());
            for si in 0usize..path.segs.len() {
                seg_strs.push(ws_path_seg_str(src, path.segs[si].kind));
            }
            let target_name = seg_strs[seg_strs.len() - 1usize].as_str();
            let Option::Some((tcidx, target_mod)) = ws_resolve_use_target_mod(
                ws, cidx, file_mod_parts, mod_path, &seg_strs, seg_strs.len() - 1usize,
            ) else {
                return Option::None;
            };
            let Option::Some(exp) = ws_lookup_crate_export(ws, tcidx, target_mod.as_str(), target_name) else {
                return Option::None;
            };
            let cd = ext_type_env.canonical_def(ws_export_def(exp.def_id));
            if let Option::Some(ta) = ext_type_env.type_aliases.get(&cd) {
                let ta_copy = *ta;
                if ta_copy.param_count == 0usize {
                    return Option::Some(ta_copy.aliased);
                }
                if args.len() == ta_copy.param_count {
                    return Option::Some(ws_prescan_subst_ty(ta_copy.aliased, args.as_slice(), &mut ext_type_env.arena, 24u32));
                }
                return Option::None;
            }
            Option::Some(ext_type_env.arena.alloc(TyKind::Adt { def: cd, args }))
        }
        _ => Option::None,
    }
}

fn ws_prescan_type_aliases_range(
    ws: &LoadedWorkspace,
    cidx: usize,
    src: &str,
    arena: &AstArena,
    file_mod_parts: &Vec<String>,
    mod_path: &str,
    items: IdRange<Item>,
    ws_lang_map: &HashMap<String, DefId>,
    ext_type_env: &mut WorkspaceTypeEnv,
    limit: u32,
) with Alloc + div
    decreases limit
{
    if limit == 0u32 || !ws_has_type_alias_range(arena, items, limit) {
        return;
    }
    let next = limit - 1u32;
    let name_map = ws_prescan_collect_uses(
        ws, cidx, src, arena, file_mod_parts, mod_path, items, ws_lang_map, ext_type_env,
    );
    for ii in 0u32..items.len() {
        let iid = items.at(ii);
        let Option::Some(it) = arena.items.get(iid) else { continue; };
        match &it.kind {
            ItemKind::Mod(m) => {
                if let Option::Some(ib) = &m.inline_body {
                    let mname = ws_decl_ident_str(src, m.name);
                    if !mname.is_empty() {
                        let sub_mod = ws_join_mod_path(mod_path, mname.as_str());
                        let mut sub_parts: Vec<String> = Vec::with_capacity(file_mod_parts.len() + 1usize);
                        for pi in 0usize..file_mod_parts.len() {
                            sub_parts.push(file_mod_parts[pi].clone());
                        }
                        sub_parts.push(mname);
                        ws_prescan_type_aliases_range(
                            ws, cidx, src, arena, &sub_parts, sub_mod.as_str(), ib.items, ws_lang_map, ext_type_env, next,
                        );
                    }
                }
            }
            ItemKind::TypeAlias(ta) => {
                if let Option::Some(aliased_tid) = ta.aliased {
                    let nm = ws_decl_ident_str(src, ta.name);
                    if let Option::Some(exp) = ws_lookup_crate_export(ws, cidx, mod_path, nm.as_str()) {
                        let edef = ext_type_env.canonical_def(ws_export_def(exp.def_id));
                        let mut tparams: HashMap<String, u32> = HashMap::new();
                        let mut cparams: HashMap<String, u32> = HashMap::new();
                        let mut ti: u32 = 0u32;
                        let mut ci: u32 = 0u32;
                        for gi in 0usize..ta.generics.len() {
                            match &ta.generics[gi] {
                                GenericParamAst::Type { name: gname, .. } => {
                                    let gn = ws_span_ident(src, *gname);
                                    if !gn.is_empty() {
                                        let _ = tparams.insert(gn, ti);
                                    }
                                    ti = ti.wrapping_add(1u32);
                                }
                                GenericParamAst::Const { name: gname, .. } => {
                                    let gn = ws_span_ident(src, *gname);
                                    if !gn.is_empty() {
                                        let _ = cparams.insert(gn, ci);
                                    }
                                    ci = ci.wrapping_add(1u32);
                                }
                                _ => {}
                            }
                        }
                        if let Option::Some(aliased) = ws_lower_prescan_ty(
                            ws,
                            cidx,
                            src,
                            arena,
                            file_mod_parts,
                            mod_path,
                            &name_map,
                            &tparams,
                            &cparams,
                            aliased_tid,
                            ext_type_env,
                            24u32,
                        ) {
                            let _ = ext_type_env.type_aliases.insert(
                                edef,
                                TypeAliasSig { def: edef, param_count: ti as usize, aliased },
                            );
                        }
                    }
                }
            }
            _ => {}
        }
    }
}

/// Pre-scans all `ItemKind::TypeAlias` items across one crate before its file groups run
/// (2 passes to expand chained aliases like `CoreModelComp -> CoreModelRes -> CoreTrace`),
/// eliminating intra-crate file-group ordering bugs across cyclic module graphs.
fn ws_prescan_crate_type_aliases(
    ws: &LoadedWorkspace,
    cidx: usize,
    ws_lang_map: &HashMap<String, DefId>,
    ext_type_env: &mut WorkspaceTypeEnv,
) with Alloc + div {
    let krate = &ws.crates[cidx];
    let mut ta_files: Vec<usize> = Vec::new();
    for fi in 0usize..krate.files.len() {
        if ws_has_type_alias_range(&krate.arena, krate.files[fi].ast.items, 16u32) {
            ta_files.push(fi);
        }
    }
    if ta_files.len() == 0usize {
        return;
    }
    for _pass in 0u32..2u32 {
        for k in 0usize..ta_files.len() {
            let lf = &krate.files[ta_files[k]];
            ws_prescan_type_aliases_range(
                ws,
                cidx,
                lf.source.as_str(),
                &krate.arena,
                &lf.mod_path,
                lf.mod_path_str.as_str(),
                lf.ast.items,
                ws_lang_map,
                ext_type_env,
                16u32,
            );
        }
    }
}

/// Flips `same_crate = false` on all `ext_open_map` entries recorded for the finished crate
/// and removes crate-local `crate::...` path keys so downstream crates see strict `open(pub)`.
fn ws_finish_crate_open_scope(
    ext_open_map: &mut ExternOpenMap,
    tracked: &WsCrateOpenTracked,
) with Alloc {
    for i in 0usize..tracked.defs.len() {
        let (def, scope, is_ghost) = tracked.defs[i];
        ext_open_map.insert_def(def, scope, false, is_ghost);
    }
    for i in 0usize..tracked.paths.len() {
        let entry = &tracked.paths[i];
        if let Option::Some(cur) = ext_open_map.lookup_path(&entry.0) {
            if cur.same_crate {
                ext_open_map.insert_path(entry.0.clone(), entry.1, false, entry.2);
            }
        }
    }
    for i in 0usize..tracked.local_only_paths.len() {
        let _ = ext_open_map.by_path.remove(&tracked.local_only_paths[i]);
    }
}

/// The path under which the crate indexes module `mod_id` of the group starting at `group_lo`: that
/// of the file holding it, then the inline modules down to it. The modules of the entry file's `mod`
/// tree are not under the entry's own path.
fn ws_def_mod_path(krate: &LoadedCrate, group_lo: usize, res_map: &ResolveMap, mod_id: ModId) -> String with Alloc {
    let mut inline_names: Vec<String> = Vec::new();
    let mut cur = mod_id;
    let max_depth = res_map.mod_tree.nodes.len() + 1usize;
    for _ in 0usize..max_depth {
        let idx = cur.index() as usize;
        if cur == ModId::ROOT || idx >= res_map.mod_tree.nodes.len() { break; }
        let node = &res_map.mod_tree.nodes[idx];
        if !node.is_inline { break; }
        inline_names.push(node.name.clone());
        match node.parent {
            Option::Some(p) => { cur = p; }
            Option::None => break,
        }
    }
    let mut fi = group_lo;
    let idx = cur.index() as usize;
    if cur != ModId::ROOT && idx < res_map.mod_tree.nodes.len() {
        let file = res_map.mod_tree.nodes[idx].file.index();
        for k in group_lo..krate.files.len() {
            if krate.files[k].file_id.index() == file { fi = k; break; }
        }
    }
    let mut out = if fi < krate.files.len() { krate.files[fi].mod_path_str.clone() } else { String::new() };
    let mut i = inline_names.len();
    while i > 0usize
        decreases i
    {
        i -= 1usize;
        out = ws_join_mod_path(out.as_str(), inline_names[i].as_str());
    }
    out
}

/// Maps every local `DefId` allocated by `Resolver::resolve_crate` for one file group onto its
/// collision-free canonical `DefId` (the exact `ws.exports` `DefId` for exported declarations,
/// or a monotonically allocated unique `DefId` above all export indices for local/member items).
fn ws_build_group_def_remap(
    ws: &LoadedWorkspace,
    cidx: usize,
    krate: &LoadedCrate,
    group_lo: usize,
    res_map: &ResolveMap,
    next_synth_def: &mut u32,
) -> HashMap<DefId, DefId> with Alloc {
    let mut remap: HashMap<DefId, DefId> = HashMap::with_capacity(res_map.defs.len() * 2usize + 8usize);
    // Only module-level items (`res_map.item_defs`) may map onto `ws.exports` entries; associated
    // `impl`/`trait` methods (e.g. `DeclInfo::law_ref` vs top-level `fn law_ref`) and enum variants
    // MUST receive distinct synthetic `DefId`s so they never overwrite a same-named module export.
    let mut top_item_defs: HashMap<DefId, bool> = HashMap::with_capacity(res_map.item_defs.len() * 2usize + 8usize);
    res_map.item_defs.for_each(|_, did| {
        let _ = top_item_defs.insert(*did, true);
    });
    for i in 0usize..res_map.defs.len() {
        let di = &res_map.defs[i];
        let full_mod = ws_def_mod_path(krate, group_lo, res_map, di.def_mod);
        let mut target_opt: Option<DefId> = Option::None;
        if !di.name.is_empty() && top_item_defs.contains_key(&di.id) {
            if let Option::Some(exp) = ws_lookup_crate_export(ws, cidx, full_mod.as_str(), di.name.as_str()) {
                if ws_defkind_matches_export(di.kind, exp.kind) {
                    target_opt = Option::Some(ws_export_def(exp.def_id));
                }
            }
        }
        let target = match target_opt {
            Option::Some(d) => d,
            Option::None => {
                let d = DefId::new(krate.crate_id, *next_synth_def);
                *next_synth_def += 1u32;
                d
            }
        };
        let _ = remap.insert(di.id, target);
    }
    remap
}

fn ws_remap_def(d: DefId, def_remap: &HashMap<DefId, DefId>) -> DefId {
    match def_remap.get(&d) {
        Option::Some(mapped) => *mapped,
        Option::None => d,
    }
}

fn ws_remap_ty_with_defs(
    ty: TyId,
    src: &TyArena,
    dst: &mut TyArena,
    cache: &mut HashMap<TyId, TyId>,
    def_remap: &HashMap<DefId, DefId>,
    limit: u32,
) -> TyId with Alloc
    decreases limit
{
    if let Option::Some(mapped) = cache.get(&ty) {
        return *mapped;
    }
    if limit == 0u32 {
        return dst.alloc(TyKind::Error);
    }
    let next = limit - 1u32;
    let out = match src.tys.get(ty) {
        Option::None => dst.alloc(TyKind::Error),
        Option::Some(t) => match &t.kind {
            TyKind::Prim(p) => dst.alloc(TyKind::Prim(*p)),
            TyKind::Error => dst.alloc(TyKind::Error),
            TyKind::Proof { prop_expr } => dst.alloc(TyKind::Proof { prop_expr: *prop_expr }),
            TyKind::Param { index, span } => dst.alloc(TyKind::Param { index: *index, span: *span }),
            TyKind::Infer(v) => dst.alloc(TyKind::Infer(*v)),
            TyKind::IntInfer { var, is_shift_rhs, is_ghost, span } => dst.alloc(TyKind::IntInfer {
                var: *var,
                is_shift_rhs: *is_shift_rhs,
                is_ghost: *is_ghost,
                span: *span,
            }),
            TyKind::Ref { is_mut, is_static, fallback_lifetime, inner } => {
                let ni = ws_remap_ty_with_defs(*inner, src, dst, cache, def_remap, next);
                dst.alloc(TyKind::Ref {
                    is_mut: *is_mut,
                    is_static: *is_static,
                    fallback_lifetime: *fallback_lifetime,
                    inner: ni,
                })
            }
            TyKind::RawPtr { is_mut, inner } => {
                let ni = ws_remap_ty_with_defs(*inner, src, dst, cache, def_remap, next);
                dst.alloc(TyKind::RawPtr { is_mut: *is_mut, inner: ni })
            }
            TyKind::Slice(inner) => {
                let ni = ws_remap_ty_with_defs(*inner, src, dst, cache, def_remap, next);
                dst.alloc(TyKind::Slice(ni))
            }
            TyKind::Array { elem, len } => {
                let ne = ws_remap_ty_with_defs(*elem, src, dst, cache, def_remap, next);
                dst.alloc(TyKind::Array { elem: ne, len: *len })
            }
            TyKind::Tuple(ts) => {
                let mut nts: Vec<TyId> = Vec::with_capacity(ts.len());
                for i in 0usize..ts.len() {
                    nts.push(ws_remap_ty_with_defs(ts[i], src, dst, cache, def_remap, next));
                }
                dst.alloc(TyKind::Tuple(nts))
            }
            TyKind::Adt { def, args } => {
                let mut nargs: Vec<GenericArgTy> = Vec::with_capacity(args.len());
                for i in 0usize..args.len() {
                    nargs.push(ws_remap_generic_arg_with_defs(&args[i], src, dst, cache, def_remap, next));
                }
                dst.alloc(TyKind::Adt { def: ws_remap_def(*def, def_remap), args: nargs })
            }
            TyKind::GhostFn { params, ret } => {
                let mut nps: Vec<TyId> = Vec::with_capacity(params.len());
                for i in 0usize..params.len() {
                    nps.push(ws_remap_ty_with_defs(params[i], src, dst, cache, def_remap, next));
                }
                let nr = ws_remap_ty_with_defs(*ret, src, dst, cache, def_remap, next);
                dst.alloc(TyKind::GhostFn { params: nps, ret: nr })
            }
            TyKind::Closure { def, args, kind, has_explicit_ret, row } => {
                let mut nargs: Vec<GenericArgTy> = Vec::with_capacity(args.len());
                for i in 0usize..args.len() {
                    nargs.push(ws_remap_generic_arg_with_defs(&args[i], src, dst, cache, def_remap, next));
                }
                let nrow = ws_remap_effect_row_with_defs(row, src, dst, cache, def_remap, next);
                dst.alloc(TyKind::Closure {
                    def: ws_remap_def(*def, def_remap),
                    args: nargs,
                    kind: *kind,
                    has_explicit_ret: *has_explicit_ret,
                    row: nrow,
                })
            }
            TyKind::ImplTrait { bounds, captured_generics } => {
                let mut nbounds: Vec<TraitRef> = Vec::with_capacity(bounds.len());
                for i in 0usize..bounds.len() {
                    let mut bargs: Vec<GenericArgTy> = Vec::with_capacity(bounds[i].args.len());
                    for j in 0usize..bounds[i].args.len() {
                        bargs.push(ws_remap_generic_arg_with_defs(&bounds[i].args[j], src, dst, cache, def_remap, next));
                    }
                    nbounds.push(TraitRef { def: ws_remap_def(bounds[i].def, def_remap), args: bargs });
                }
                let mut ncaps: Vec<GenericArgTy> = Vec::with_capacity(captured_generics.len());
                for i in 0usize..captured_generics.len() {
                    ncaps.push(ws_remap_generic_arg_with_defs(&captured_generics[i], src, dst, cache, def_remap, next));
                }
                dst.alloc(TyKind::ImplTrait { bounds: nbounds, captured_generics: ncaps })
            }
            TyKind::AssocProj { self_ty, trait_ref, assoc_def } => {
                let ns = ws_remap_ty_with_defs(*self_ty, src, dst, cache, def_remap, next);
                let mut nargs: Vec<GenericArgTy> = Vec::with_capacity(trait_ref.args.len());
                for i in 0usize..trait_ref.args.len() {
                    nargs.push(ws_remap_generic_arg_with_defs(&trait_ref.args[i], src, dst, cache, def_remap, next));
                }
                dst.alloc(TyKind::AssocProj {
                    self_ty: ns,
                    trait_ref: TraitRef { def: ws_remap_def(trait_ref.def, def_remap), args: nargs },
                    assoc_def: ws_remap_def(*assoc_def, def_remap),
                })
            }
        },
    };
    let _ = cache.insert(ty, out);
    out
}

fn ws_remap_generic_arg_with_defs(
    arg: &GenericArgTy,
    src: &TyArena,
    dst: &mut TyArena,
    cache: &mut HashMap<TyId, TyId>,
    def_remap: &HashMap<DefId, DefId>,
    limit: u32,
) -> GenericArgTy with Alloc
    decreases limit
{
    if limit == 0u32 {
        return GenericArgTy::Lifetime(0u32);
    }
    match arg {
        GenericArgTy::Type(t) => GenericArgTy::Type(ws_remap_ty_with_defs(*t, src, dst, cache, def_remap, limit - 1u32)),
        GenericArgTy::Const(c) => GenericArgTy::Const(*c),
        GenericArgTy::Lifetime(l) => GenericArgTy::Lifetime(*l),
        GenericArgTy::Effect(r) => GenericArgTy::Effect(ws_remap_effect_row_with_defs(r, src, dst, cache, def_remap, limit - 1u32)),
    }
}

fn ws_remap_effect_row_with_defs(
    row: &EffectRow,
    src: &TyArena,
    dst: &mut TyArena,
    cache: &mut HashMap<TyId, TyId>,
    def_remap: &HashMap<DefId, DefId>,
    limit: u32,
) -> EffectRow with Alloc
    decreases limit
{
    if limit == 0u32 {
        return EffectRow::empty();
    }
    let next = limit - 1u32;
    let mut atoms: Vec<EffectAtom> = Vec::with_capacity(row.atoms.len());
    for i in 0usize..row.atoms.len() {
        match &row.atoms[i] {
            EffectAtom::Named { def, args } => {
                let mut nargs: Vec<GenericArgTy> = Vec::with_capacity(args.len());
                for j in 0usize..args.len() {
                    nargs.push(ws_remap_generic_arg_with_defs(&args[j], src, dst, cache, def_remap, next));
                }
                atoms.push(EffectAtom::Named { def: ws_remap_def(*def, def_remap), args: nargs });
            }
            EffectAtom::Param(p) => atoms.push(EffectAtom::Param(*p)),
            EffectAtom::Assoc { self_ty, trait_def, assoc_def } => atoms.push(EffectAtom::Assoc {
                self_ty: ws_remap_ty_with_defs(*self_ty, src, dst, cache, def_remap, next),
                trait_def: ws_remap_def(*trait_def, def_remap),
                assoc_def: ws_remap_def(*assoc_def, def_remap),
            }),
            EffectAtom::DropOf(t) => atoms.push(EffectAtom::DropOf(ws_remap_ty_with_defs(*t, src, dst, cache, def_remap, next))),
            EffectAtom::Div => atoms.push(EffectAtom::Div),
            EffectAtom::Trap => atoms.push(EffectAtom::Trap),
            EffectAtom::Infer(v) => atoms.push(EffectAtom::Infer(*v)),
            EffectAtom::Written(n) => atoms.push(EffectAtom::Written(n.clone())),
        }
    }
    EffectRow { atoms }
}

fn ws_remap_fn_sig_with_defs(
    sig: &FnSigTy,
    src: &TyArena,
    dst: &mut TyArena,
    cache: &mut HashMap<TyId, TyId>,
    def_remap: &HashMap<DefId, DefId>,
) -> FnSigTy with Alloc {
    let mut param_tys: Vec<TyId> = Vec::with_capacity(sig.param_tys.len());
    for i in 0usize..sig.param_tys.len() {
        param_tys.push(ws_remap_ty_with_defs(sig.param_tys[i], src, dst, cache, def_remap, 32u32));
    }
    let mut param_is_ghost: Vec<bool> = Vec::with_capacity(sig.param_is_ghost.len());
    for i in 0usize..sig.param_is_ghost.len() {
        param_is_ghost.push(sig.param_is_ghost[i]);
    }
    let exec_ret_ty = ws_remap_ty_with_defs(sig.exec_ret_ty, src, dst, cache, def_remap, 32u32);
    let mut ghost_ret_tys: Vec<TyId> = Vec::with_capacity(sig.ghost_ret_tys.len());
    for i in 0usize..sig.ghost_ret_tys.len() {
        ghost_ret_tys.push(ws_remap_ty_with_defs(sig.ghost_ret_tys[i], src, dst, cache, def_remap, 32u32));
    }
    let effect_row = ws_remap_effect_row_with_defs(&sig.effect_row, src, dst, cache, def_remap, 32u32);
    let self_param_ty = match sig.self_param_ty {
        Option::Some(st) => Option::Some(ws_remap_ty_with_defs(st, src, dst, cache, def_remap, 32u32)),
        Option::None => Option::None,
    };
    FnSigTy {
        def: ws_remap_def(sig.def, def_remap),
        param_tys,
        param_is_ghost,
        exec_ret_ty,
        ghost_ret_tys,
        effect_row,
        has_self_ref: sig.has_self_ref,
        has_self_mut_ref: sig.has_self_mut_ref,
        self_param_ty,
        is_ghost_fn: sig.is_ghost_fn,
        is_law: sig.is_law,
    }
}

/// Records one checked file group's type declarations and signatures into `ext` in O(decls_in_group),
/// remapping every local `DefId` onto its collision-free canonical `ws.exports` `DefId`.
fn ws_record_group_into_type_env(
    ext: &mut WorkspaceTypeEnv,
    res_map: &ResolveMap,
    table: &TypeTable,
    def_remap: &HashMap<DefId, DefId>,
) with Alloc {
    let mut cache: HashMap<TyId, TyId> = HashMap::new();

    for i in 0usize..res_map.defs.len() {
        let di = &res_map.defs[i];
        let cd = ws_remap_def(di.id, def_remap);
        if di.is_ghost {
            let _ = ext.ghost_defs.insert(cd, true);
        }
        if di.is_linear {
            let _ = ext.linear_defs.insert(cd, true);
        }
        if let Option::Some(lk) = &di.lang_key {
            ws_record_lang_def_in_env(ext, lk.clone(), cd);
        }
    }

    for i in 0usize..table.copy_def_keys.len() {
        let d = table.copy_def_keys[i];
        if let Option::Some(true) = table.copy_defs.get(&d) {
            let _ = ext.copy_defs.insert(ws_remap_def(d, def_remap), true);
        }
    }
    for i in 0usize..table.ghost_def_keys.len() {
        let d = table.ghost_def_keys[i];
        if let Option::Some(true) = table.ghost_defs.get(&d) {
            let _ = ext.ghost_defs.insert(ws_remap_def(d, def_remap), true);
        }
    }
    for i in 0usize..table.linear_def_keys.len() {
        let d = table.linear_def_keys[i];
        if let Option::Some(true) = table.linear_defs.get(&d) {
            let _ = ext.linear_defs.insert(ws_remap_def(d, def_remap), true);
        }
    }

    for i in 0usize..table.fn_sig_keys.len() {
        let d = table.fn_sig_keys[i];
        if let Option::Some(sig) = table.fn_sigs.get(&d) {
            let mapped = ws_remap_fn_sig_with_defs(sig, &table.arena, &mut ext.arena, &mut cache, def_remap);
            let _ = ext.fn_sigs.insert(ws_remap_def(d, def_remap), mapped);
        }
    }
    for i in 0usize..table.type_alias_keys.len() {
        let d = table.type_alias_keys[i];
        if let Option::Some(ta) = table.type_aliases.get(&d) {
            let ma = ws_remap_ty_with_defs(ta.aliased, &table.arena, &mut ext.arena, &mut cache, def_remap, 32u32);
            let cd = ws_remap_def(d, def_remap);
            let _ = ext.type_aliases.insert(cd, TypeAliasSig { def: ws_remap_def(ta.def, def_remap), param_count: ta.param_count, aliased: ma });
        }
    }
    for i in 0usize..table.adt_arity_keys.len() {
        let d = table.adt_arity_keys[i];
        if let Option::Some(ar) = table.adt_arity.get(&d) {
            let _ = ext.adt_arity.insert(ws_remap_def(d, def_remap), *ar);
        }
    }
    for i in 0usize..table.adt_field_keys.len() {
        let d = table.adt_field_keys[i];
        if let Option::Some(fs) = table.adt_fields.get(&d) {
            let mut mfs: Vec<TyId> = Vec::with_capacity(fs.len());
            for j in 0usize..fs.len() {
                mfs.push(ws_remap_ty_with_defs(fs[j], &table.arena, &mut ext.arena, &mut cache, def_remap, 32u32));
            }
            let _ = ext.adt_fields.insert(ws_remap_def(d, def_remap), mfs);
        }
    }
    for i in 0usize..table.struct_tuple_field_keys.len() {
        let d = table.struct_tuple_field_keys[i];
        if let Option::Some(fs) = table.struct_tuple_fields.get(&d) {
            let mut mfs: Vec<TyId> = Vec::with_capacity(fs.len());
            for j in 0usize..fs.len() {
                mfs.push(ws_remap_ty_with_defs(fs[j], &table.arena, &mut ext.arena, &mut cache, def_remap, 32u32));
            }
            let _ = ext.struct_tuple_fields.insert(ws_remap_def(d, def_remap), mfs);
        }
    }
    for i in 0usize..table.enum_variant_keys.len() {
        let d = table.enum_variant_keys[i];
        if let Option::Some(vs) = table.enum_variants.get(&d) {
            let mut mvs: Vec<DefId> = Vec::with_capacity(vs.len());
            for j in 0usize..vs.len() {
                mvs.push(ws_remap_def(vs[j], def_remap));
            }
            let _ = ext.enum_variants.insert(ws_remap_def(d, def_remap), mvs);
        }
    }
    for i in 0usize..table.variant_parent_keys.len() {
        let d = table.variant_parent_keys[i];
        if let Option::Some(p) = table.variant_parent.get(&d) {
            let _ = ext.variant_parent.insert(ws_remap_def(d, def_remap), ws_remap_def(*p, def_remap));
        }
    }
    for i in 0usize..table.variant_tuple_field_keys.len() {
        let d = table.variant_tuple_field_keys[i];
        if let Option::Some(fs) = table.variant_tuple_fields.get(&d) {
            let mut mfs: Vec<TyId> = Vec::with_capacity(fs.len());
            for j in 0usize..fs.len() {
                mfs.push(ws_remap_ty_with_defs(fs[j], &table.arena, &mut ext.arena, &mut cache, def_remap, 32u32));
            }
            let _ = ext.variant_tuple_fields.insert(ws_remap_def(d, def_remap), mfs);
        }
    }
    for i in 0usize..table.inherent_method_keys.len() {
        let k = &table.inherent_method_keys[i];
        if let Option::Some(sig) = table.inherent_methods.get(k) {
            let mapped = ws_remap_fn_sig_with_defs(sig, &table.arena, &mut ext.arena, &mut cache, def_remap);
            let _ = ext.inherent_methods.insert((ws_remap_def(k.0, def_remap), k.1.clone()), mapped);
        }
    }
    for i in 0usize..table.trait_method_keys.len() {
        let k = &table.trait_method_keys[i];
        if let Option::Some(sig) = table.trait_methods.get(k) {
            let mapped = ws_remap_fn_sig_with_defs(sig, &table.arena, &mut ext.arena, &mut cache, def_remap);
            let mdef = ws_remap_def(k.0, def_remap);
            let _ = ext.trait_methods.insert((mdef, k.1.clone()), mapped);
            ext.record_trait_method_name(k.1.clone(), mdef);
        }
    }
    for i in 0usize..table.trait_impl_pair_keys.len() {
        let k = table.trait_impl_pair_keys[i];
        let _ = ext.trait_impl_pairs.insert((ws_remap_def(k.0, def_remap), ws_remap_def(k.1, def_remap)), true);
    }
    for i in 0usize..table.assoc_ty_binding_keys.len() {
        let k = table.assoc_ty_binding_keys[i];
        if let Option::Some(t) = table.assoc_ty_bindings.get(&k) {
            let mt = ws_remap_ty_with_defs(*t, &table.arena, &mut ext.arena, &mut cache, def_remap, 32u32);
            let mk = (ws_remap_def(k.0, def_remap), ws_remap_def(k.1, def_remap), ws_remap_def(k.2, def_remap));
            if !ext.assoc_ty_bindings.contains_key(&mk) {
                ext.assoc_ty_binding_keys.push(mk);
            }
            let _ = ext.assoc_ty_bindings.insert(mk, mt);
        }
    }
    for i in 0usize..table.unbounded_fns.len() {
        let _ = ext.unbounded_fns.insert(ws_remap_def(table.unbounded_fns[i], def_remap), true);
    }
    for i in 0usize..table.pending_binds.len() {
        let pb = &table.pending_binds[i];
        let mt = ws_remap_ty_with_defs(pb.ty, &table.arena, &mut ext.arena, &mut cache, def_remap, 32u32);
        ext.pending_binds.push(PendingBind {
            key: ws_remap_def(pb.key, def_remap),
            own: ws_remap_def(pb.own, def_remap),
            trait_ident: pb.trait_ident.clone(),
            name: pb.name.clone(),
            ty: mt,
        });
    }
    for i in 0usize..table.pending_supers.len() {
        let ps = &table.pending_supers[i];
        let ty = ws_remap_ty_with_defs(ps.ty, &table.arena, &mut ext.arena, &mut cache, def_remap, 32u32);
        let mut wheres: Vec<(TyId, String)> = Vec::with_capacity(ps.wheres.len());
        for w in 0usize..ps.wheres.len() {
            let t = ws_remap_ty_with_defs(ps.wheres[w].0, &table.arena, &mut ext.arena, &mut cache, def_remap, 32u32);
            wheres.push((t, ps.wheres[w].1.clone()));
        }
        let mut caller: Vec<(u32, String)> = Vec::with_capacity(ps.caller.len());
        for c in 0usize..ps.caller.len() { caller.push((ps.caller[c].0, ps.caller[c].1.clone())); }
        let mut args: Option<Vec<TyId>> = Option::None;
        if let Option::Some(a) = &ps.args {
            let mut xs: Vec<TyId> = Vec::with_capacity(a.len());
            for k in 0usize..a.len() { xs.push(ws_remap_ty_with_defs(a[k], &table.arena, &mut ext.arena, &mut cache, def_remap, 32u32)); }
            args = Option::Some(xs);
        }
        let mut caller_args: Vec<(TyId, String, Vec<TyId>)> = Vec::with_capacity(ps.caller_args.len());
        for c in 0usize..ps.caller_args.len() {
            let t = ws_remap_ty_with_defs(ps.caller_args[c].0, &table.arena, &mut ext.arena, &mut cache, def_remap, 32u32);
            let mut xs: Vec<TyId> = Vec::with_capacity(ps.caller_args[c].2.len());
            for k in 0usize..ps.caller_args[c].2.len() {
                xs.push(ws_remap_ty_with_defs(ps.caller_args[c].2[k], &table.arena, &mut ext.arena, &mut cache, def_remap, 32u32));
            }
            caller_args.push((t, ps.caller_args[c].1.clone(), xs));
        }
        let mut caller_eqs: Vec<(u32, String, TyId)> = Vec::with_capacity(ps.caller_eqs.len());
        for c in 0usize..ps.caller_eqs.len() {
            let t = ws_remap_ty_with_defs(ps.caller_eqs[c].2, &table.arena, &mut ext.arena, &mut cache, def_remap, 32u32);
            caller_eqs.push((ps.caller_eqs[c].0, ps.caller_eqs[c].1.clone(), t));
        }
        ext.pending_supers.push(PendingSuper { ty, name: ps.name.clone(), span: ps.span, caller, wheres, args, caller_args, caller_eqs });
    }
    for i in 0usize..table.drop_impl_row_keys.len() {
        let d = table.drop_impl_row_keys[i];
        if let Option::Some(dr) = table.drop_impl_rows.get(&d) {
            let mdr = ws_remap_effect_row_with_defs(dr, &table.arena, &mut ext.arena, &mut cache, def_remap, 32u32);
            let _ = ext.drop_impl_rows.insert(ws_remap_def(d, def_remap), mdr);
        }
    }
    for i in 0usize..table.const_ty_keys.len() {
        let d = table.const_ty_keys[i];
        if let Option::Some(t) = table.const_tys.get(&d) {
            let mt = ws_remap_ty_with_defs(*t, &table.arena, &mut ext.arena, &mut cache, def_remap, 32u32);
            let _ = ext.const_tys.insert(ws_remap_def(d, def_remap), mt);
        }
    }
    for i in 0usize..table.const_val_keys.len() {
        let d = table.const_val_keys[i];
        if let Option::Some(cv) = table.const_vals.get(&d) {
            let _ = ext.const_vals.insert(ws_remap_def(d, def_remap), *cv);
        }
    }
    for i in 0usize..table.def_name_keys.len() {
        let d = table.def_name_keys[i];
        if let Option::Some(nm) = table.def_names.get(&d) {
            let _ = ext.def_names.insert(ws_remap_def(d, def_remap), nm.clone());
        }
    }
    for i in 0usize..table.adt_named_field_keys.len() {
        let k = &table.adt_named_field_keys[i];
        if let Option::Some(ft) = table.adt_named_fields.get(k) {
            let mft = ws_remap_ty_with_defs(*ft, &table.arena, &mut ext.arena, &mut cache, def_remap, 32u32);
            let _ = ext.adt_named_fields.insert((ws_remap_def(k.0, def_remap), k.1.clone()), mft);
        }
    }
    for i in 0usize..table.struct_field_order_keys.len() {
        let d = table.struct_field_order_keys[i];
        if let Option::Some(order) = table.struct_field_order.get(&d) {
            let md = ws_remap_def(d, def_remap);
            if !ext.struct_field_order.contains_key(&md) {
                ext.struct_field_order_keys.push(md);
            }
            let _ = ext.struct_field_order.insert(md, order.clone());
        }
    }
    for i in 0usize..table.adt_index_output_keys.len() {
        let d = table.adt_index_output_keys[i];
        if let Option::Some(ot) = table.adt_index_output.get(&d) {
            let mot = ws_remap_ty_with_defs(*ot, &table.arena, &mut ext.arena, &mut cache, def_remap, 32u32);
            let _ = ext.adt_index_output.insert(ws_remap_def(d, def_remap), mot);
        }
    }
    for i in 0usize..table.adt_deref_target_keys.len() {
        let d = table.adt_deref_target_keys[i];
        if let Option::Some(dt) = table.adt_deref_target.get(&d) {
            let mdt = ws_remap_ty_with_defs(*dt, &table.arena, &mut ext.arena, &mut cache, def_remap, 32u32);
            let _ = ext.adt_deref_target.insert(ws_remap_def(d, def_remap), mdt);
        }
    }
    for i in 0usize..table.assoc_ty_bound_eq_keys.len() {
        let k = &table.assoc_ty_bound_eq_keys[i];
        if let Option::Some(bt) = table.assoc_ty_bound_eq.get(k) {
            let mbt = ws_remap_ty_with_defs(*bt, &table.arena, &mut ext.arena, &mut cache, def_remap, 32u32);
            let _ = ext.assoc_ty_bound_eq.insert((ws_remap_def(k.0, def_remap), k.1.clone()), mbt);
        }
    }
    for i in 0usize..table.assoc_def_name_keys.len() {
        let d = table.assoc_def_name_keys[i];
        if let Option::Some(nm) = table.assoc_def_names.get(&d) {
            let _ = ext.assoc_def_names.insert(ws_remap_def(d, def_remap), nm.clone());
        }
    }
    for i in 0usize..table.trait_name_assoc_keys.len() {
        let k = &table.trait_name_assoc_keys[i];
        if let Option::Some(ad) = table.trait_name_assoc.get(k) {
            let _ = ext.trait_name_assoc.insert((k.0.clone(), k.1.clone()), ws_remap_def(*ad, def_remap));
        }
    }
    for i in 0usize..table.fn_param_kind_keys.len() {
        let d = table.fn_param_kind_keys[i];
        if let Option::Some(ks) = table.fn_param_kinds.get(&d) {
            let mut kc: Vec<u8> = Vec::with_capacity(ks.len());
            for j in 0usize..ks.len() { kc.push(ks[j]); }
            let _ = ext.fn_param_kinds.insert(ws_remap_def(d, def_remap), kc);
        }
    }
}

fn ws_impl_has_cond_copy_bound(
    generics: &[GenericParamAst],
    where_preds: &[WherePredAst],
) -> bool {
    let mut has_tp = false;
    for i in 0usize..generics.len() {
        if let GenericParamAst::Type { bounds, .. } = &generics[i] {
            has_tp = true;
            for b in 0usize..bounds.len() {
                if let BoundAst::Trait { .. } = &bounds[b] {
                    return true;
                }
            }
        }
    }
    if !has_tp {
        return false;
    }
    for i in 0usize..where_preds.len() {
        if let WherePredAst::Bound { bounds, .. } = &where_preds[i] {
            for b in 0usize..bounds.len() {
                if let BoundAst::Trait { .. } = &bounds[b] {
                    return true;
                }
            }
        }
    }
    false
}

fn ws_scan_group_items_for_copy(
    items: IdRange<Item>,
    ast: &AstArena,
    res_map: &ResolveMap,
    copy_trait: Option<DefId>,
    local_copy_trait: Option<DefId>,
    generic_adts: &mut HashMap<DefId, bool>,
    explicit_uncond_copy: &mut HashMap<DefId, bool>,
    explicit_cond_copy: &mut HashMap<DefId, bool>,
    limit: u32,
) with Alloc
    decreases limit
{
    if limit == 0u32 {
        return;
    }
    let next = limit - 1u32;
    for ii in 0u32..items.len() {
        let iid: Id<Item> = items.at(ii);
        let Option::Some(it) = ast.items.get(iid) else {
            continue;
        };
        match &it.kind {
            ItemKind::Mod(m) => {
                if let Option::Some(ib) = &m.inline_body {
                    ws_scan_group_items_for_copy(
                        ib.items,
                        ast,
                        res_map,
                        copy_trait,
                        local_copy_trait,
                        generic_adts,
                        explicit_uncond_copy,
                        explicit_cond_copy,
                        next,
                    );
                }
            }
            ItemKind::Struct(s) => {
                let mut has_tp = false;
                for g in 0usize..s.generics.len() {
                    if let GenericParamAst::Type { .. } = &s.generics[g] {
                        has_tp = true;
                    }
                }
                if has_tp {
                    if let Option::Some(d) = res_map.item_defs.get(&iid) {
                        let _ = generic_adts.insert(*d, true);
                    }
                }
            }
            ItemKind::Enum(e) => {
                let mut has_tp = false;
                for g in 0usize..e.generics.len() {
                    if let GenericParamAst::Type { .. } = &e.generics[g] {
                        has_tp = true;
                    }
                }
                if has_tp {
                    if let Option::Some(d) = res_map.item_defs.get(&iid) {
                        let _ = generic_adts.insert(*d, true);
                    }
                }
            }
            ItemKind::Impl(im) => {
                if let Option::Some(tt) = im.trait_ty {
                    if let Option::Some(Resolution::Def(_, tdef)) = res_map.type_res.get(&tt) {
                        let matches_copy = match copy_trait {
                            Option::Some(cd) => *tdef == cd,
                            Option::None => false,
                        } || match local_copy_trait {
                            Option::Some(cd) => *tdef == cd,
                            Option::None => false,
                        };
                        if matches_copy {
                            if let Option::Some(Resolution::Def(_, sd)) = res_map.type_res.get(&im.self_ty) {
                                if ws_impl_has_cond_copy_bound(
                                    im.generics.as_slice(),
                                    im.where_preds.as_slice(),
                                ) || impl_self_fixes_args(im.self_ty, ast, res_map) {
                                    let _ = explicit_cond_copy.insert(*sd, true);
                                } else {
                                    let _ = explicit_uncond_copy.insert(*sd, true);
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

/// Records one checked file group's ownership, loan-carrying, static-effect, and function-signature
/// facts into `ext` in strictly O(items_in_group + defs + sigs), remapping every local `DefId`
/// onto its collision-free canonical `ws.exports` `DefId`.
fn ws_record_group_into_own_map(
    ext: &mut ExternOwnershipMap,
    files: &[AstFile],
    ast: &AstArena,
    res_map: &ResolveMap,
    types: &TypeTable,
    loans: &LoanTable,
    def_remap: &HashMap<DefId, DefId>,
) with Alloc {
    let local_copy_trait = res_map.lang_item("copy");
    if ext.copy_trait_def.is_none() {
        if let Option::Some(cd) = local_copy_trait {
            ext.copy_trait_def = Option::Some(ws_remap_def(cd, def_remap));
        }
    }

    for i in 0usize..res_map.defs.len() {
        let info = &res_map.defs[i];
        let cd = ws_remap_def(info.id, def_remap);
        let mut is_lin = info.is_linear;
        let mut is_static_eff = false;
        if let Option::Some(k) = &info.lang_key {
            let ks = k.as_str();
            if ks == "points_to" || ks == "points_to_array" || ks == "points_to_bytes" {
                is_lin = true;
            }
            if ks == "alloc" || ks == "world" {
                is_static_eff = true;
            }
        }
        if is_lin {
            ext.register_linear(cd);
        } else if info.is_ghost {
            ext.register_ghost(cd);
        }
        if is_static_eff {
            ext.register_static_effect(cd);
        }
    }

    let mut generic_adts: HashMap<DefId, bool> = HashMap::new();
    let mut explicit_uncond_copy: HashMap<DefId, bool> = HashMap::new();
    let mut explicit_cond_copy: HashMap<DefId, bool> = HashMap::new();
    for fi in 0usize..files.len() {
        ws_scan_group_items_for_copy(
            files[fi].items,
            ast,
            res_map,
            ext.copy_trait_def,
            local_copy_trait,
            &mut generic_adts,
            &mut explicit_uncond_copy,
            &mut explicit_cond_copy,
            16u32,
        );
    }

    for i in 0usize..types.copy_def_keys.len() {
        let d = types.copy_def_keys[i];
        if let Option::Some(true) = types.copy_defs.get(&d) {
            let cd = ws_remap_def(d, def_remap);
            if explicit_uncond_copy.contains_key(&d) {
                ext.register_copy(cd);
            } else if explicit_cond_copy.contains_key(&d) || generic_adts.contains_key(&d) {
                ext.register_conditional_copy(cd);
            } else {
                ext.register_copy(cd);
            }
        }
    }

    loans.adt_carries_loans.for_each(|def, carries| {
        if *carries {
            let cd = ws_remap_def(*def, def_remap);
            ext.register_adt_carries_loans(cd, true);
        }
    });

    for i in 0usize..types.fn_sig_keys.len() {
        let d = types.fn_sig_keys[i];
        if let Option::Some(sig) = types.fn_sigs.get(&d) {
            let passing = if sig.has_self_mut_ref {
                ParamPassing::MutRef
            } else if sig.has_self_ref {
                ParamPassing::SharedRef
            } else {
                ParamPassing::ByValue
            };
            ext.register_fn_self_passing(ws_remap_def(d, def_remap), passing);
        }
    }

    let once = once_param_masks(files, ast, res_map, types, &*ext);
    for i in 0usize..once.len() {
        let (d, mask) = once[i];
        let _ = ext.fn_once_args.insert(ws_remap_def(d, def_remap), mask);
    }
    let muts = mut_param_masks(types);
    for i in 0usize..muts.len() {
        let (d, mask) = muts[i];
        let _ = ext.fn_mut_args.insert(ws_remap_def(d, def_remap), mask);
    }

    loans.fn_sigs.for_each(|def, sig| {
        let cd = ws_remap_def(*def, def_remap);
        let mut cloned = sig.clone_sig();
        cloned.def = cd;
        ext.register_fn_loan_sig(cloned);
    });
}

pub struct WsExternAssoc {
    owner: DefId,
    name: String,
    kind: DefKind,
    member_def: DefId,
}

impl Drop for WsExternAssoc {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let WsExternAssoc { owner: _, name, kind: _, member_def: _ } = self;
        let _ = name;
    }
}

fn ws_res_open_to_hir(os: ResOpenScope) -> HirOpenScope {
    match os {
        ResOpenScope::Pub => HirOpenScope::Pub,
        ResOpenScope::Crate(_) => HirOpenScope::Crate,
        ResOpenScope::Mod(_) => HirOpenScope::Module,
        ResOpenScope::Closed => HirOpenScope::Closed,
    }
}

/// Collects associated members (enum variants, inherent methods, trait methods) from one checked
/// file group under canonical `DefId`s, immediately registers them onto the current crate's
/// `resolver`, records member `open(..)` metadata into `ext_open_map`, and appends them to
/// `crate_assocs[cidx]` for downstream crates.
fn ws_record_group_assocs(
    cidx: usize,
    res_map: &ResolveMap,
    types: &TypeTable,
    def_remap: &HashMap<DefId, DefId>,
    resolver: &mut Resolver,
    ext_open_map: &mut ExternOpenMap,
    tracked: &mut WsCrateOpenTracked,
    crate_assocs: &mut Vec<Vec<WsExternAssoc>>,
    owner_assocs: &mut HashMap<DefId, Vec<(String, DefKind, DefId)>>,
) with Alloc {
    let mut batch: Vec<WsExternAssoc> = Vec::new();
    let mut def_name_map: HashMap<DefId, usize> = HashMap::with_capacity(res_map.defs.len() * 2usize + 8usize);
    for i in 0usize..res_map.defs.len() {
        let _ = def_name_map.insert(res_map.defs[i].id, i);
    }

    for i in 0usize..types.variant_parent_keys.len() {
        let vdef = types.variant_parent_keys[i];
        if let Option::Some(parent) = types.variant_parent.get(&vdef) {
            if let Option::Some(di_idx) = def_name_map.get(&vdef) {
                let vname = &res_map.defs[*di_idx].name;
                if !vname.is_empty() {
                    let owner_c = ws_remap_def(*parent, def_remap);
                    let member_c = ws_remap_def(vdef, def_remap);
                    batch.push(WsExternAssoc {
                        owner: owner_c,
                        name: vname.clone(),
                        kind: DefKind::Variant,
                        member_def: member_c,
                    });
                }
            }
        }
    }

    for i in 0usize..types.inherent_method_keys.len() {
        let k = &types.inherent_method_keys[i];
        if let Option::Some(sig) = types.inherent_methods.get(k) {
            let owner_c = ws_remap_def(k.0, def_remap);
            let member_c = ws_remap_def(sig.def, def_remap);
            let mut mkind = DefKind::Fn;
            if let Option::Some(di_idx) = def_name_map.get(&sig.def) {
                let info = &res_map.defs[*di_idx];
                mkind = info.kind;
                let os = ws_res_open_to_hir(info.open_scope);
                if os != HirOpenScope::Closed || info.is_ghost {
                    ext_open_map.insert_def(member_c, os, true, info.is_ghost);
                    tracked.defs.push((member_c, os, info.is_ghost));
                }
            }
            batch.push(WsExternAssoc {
                owner: owner_c,
                name: k.1.clone(),
                kind: mkind,
                member_def: member_c,
            });
        }
    }

    for i in 0usize..types.trait_method_keys.len() {
        let k = &types.trait_method_keys[i];
        if let Option::Some(sig) = types.trait_methods.get(k) {
            let owner_c = ws_remap_def(k.0, def_remap);
            let member_c = ws_remap_def(sig.def, def_remap);
            if let Option::Some(di_idx) = def_name_map.get(&sig.def) {
                let info = &res_map.defs[*di_idx];
                let os = ws_res_open_to_hir(info.open_scope);
                if os != HirOpenScope::Closed || info.is_ghost {
                    ext_open_map.insert_def(member_c, os, true, info.is_ghost);
                    tracked.defs.push((member_c, os, info.is_ghost));
                }
            }
            batch.push(WsExternAssoc {
                owner: owner_c,
                name: k.1.clone(),
                kind: DefKind::Fn,
                member_def: member_c,
            });
        }
    }

    for i in 0usize..types.assoc_const_keys.len() {
        let k = &types.assoc_const_keys[i];
        if let Option::Some(cd) = types.assoc_consts.get(k) {
            batch.push(WsExternAssoc {
                owner: ws_remap_def(k.0, def_remap),
                name: k.1.clone(),
                kind: DefKind::AssocConst,
                member_def: ws_remap_def(*cd, def_remap),
            });
        }
    }

    for i in 0usize..batch.len() {
        let a = &batch[i];
        resolver.register_extern_assoc(a.owner, a.name.as_str(), a.kind, a.member_def);
        if owner_assocs.contains_key(&a.owner) {
            owner_assocs.update(&a.owner, |v| {
                v.push((a.name.clone(), a.kind, a.member_def));
            });
        } else {
            let mut v: Vec<(String, DefKind, DefId)> = Vec::with_capacity(4usize);
            v.push((a.name.clone(), a.kind, a.member_def));
            let _ = owner_assocs.insert(a.owner, v);
        }
    }

    crate_assocs.update(cidx, |dst| {
        for i in 0usize..batch.len() {
            dst.push(WsExternAssoc {
                owner: batch[i].owner,
                name: batch[i].name.clone(),
                kind: batch[i].kind,
                member_def: batch[i].member_def,
            });
        }
    });
}

/// Registers already-recorded associated members from all previously checked crates onto `resolver`.
pub fn ws_register_all_extern_assocs(
    resolver: &mut Resolver,
    crate_assocs: &Vec<Vec<WsExternAssoc>>,
) with Alloc {
    for ci in 0usize..crate_assocs.len() {
        let list = &crate_assocs[ci];
        for i in 0usize..list.len() {
            let a = &list[i];
            resolver.register_extern_assoc(a.owner, a.name.as_str(), a.kind, a.member_def);
        }
    }
}

/// Bridges `pub use` re-export `DefId`s onto their canonical target `DefId`s across all three
/// O(1) cross-crate tables (`ext_type_env`, `ext_own_map`, `ext_open_map`) plus associated members.
fn ws_bridge_reexports(
    cidx: usize,
    reexports: &Vec<(DefId, DefId)>,
    ext_type_env: &mut WorkspaceTypeEnv,
    ext_own_map: &mut ExternOwnershipMap,
    ext_open_map: &mut ExternOpenMap,
    owner_assocs: &HashMap<DefId, Vec<(String, DefKind, DefId)>>,
    crate_assocs: &mut Vec<Vec<WsExternAssoc>>,
) with Alloc {
    for i in 0usize..reexports.len() {
        let (src_def, dst_def) = reexports[i];
        let canon = ext_type_env.canonical_def(dst_def);
        if src_def != canon {
            let _ = ext_type_env.def_aliases.insert(src_def, canon);
            if ext_type_env.is_copy(canon) {
                let _ = ext_type_env.copy_defs.insert(src_def, true);
            }
            if ext_type_env.is_ghost(canon) {
                let _ = ext_type_env.ghost_defs.insert(src_def, true);
            }
            if ext_type_env.is_linear(canon) {
                let _ = ext_type_env.linear_defs.insert(src_def, true);
            }
        }
        if let Option::Some(true) = ext_own_map.copy_defs.get(&canon) {
            ext_own_map.register_copy(src_def);
        }
        if let Option::Some(true) = ext_own_map.conditional_copy_defs.get(&canon) {
            ext_own_map.register_conditional_copy(src_def);
        }
        if let Option::Some(true) = ext_own_map.ghost_defs.get(&canon) {
            ext_own_map.register_ghost(src_def);
        }
        if let Option::Some(true) = ext_own_map.linear_defs.get(&canon) {
            ext_own_map.register_linear(src_def);
        }
        if let Option::Some(true) = ext_own_map.adt_carries_loans.get(&canon) {
            ext_own_map.register_adt_carries_loans(src_def, true);
        }
        if let Option::Some(true) = ext_own_map.static_effect_defs.get(&canon) {
            ext_own_map.register_static_effect(src_def);
        }
        let passing_opt = match ext_own_map.fn_self_passing.get(&canon) {
            Option::Some(p) => Option::Some(*p),
            Option::None => Option::None,
        };
        if let Option::Some(pv) = passing_opt {
            ext_own_map.register_fn_self_passing(src_def, pv);
        }
        let once_opt = match ext_own_map.fn_once_args.get(&canon) {
            Option::Some(m) => Option::Some(*m),
            Option::None => Option::None,
        };
        if let Option::Some(mask) = once_opt {
            let _ = ext_own_map.fn_once_args.insert(src_def, mask);
        }
        let mut_opt = match ext_own_map.fn_mut_args.get(&canon) {
            Option::Some(m) => Option::Some(*m),
            Option::None => Option::None,
        };
        if let Option::Some(mask) = mut_opt {
            let _ = ext_own_map.fn_mut_args.insert(src_def, mask);
        }
        if ext_own_map.fn_carried_only.contains_key(&canon) {
            let _ = ext_own_map.fn_carried_only.insert(src_def, true);
        }
        if let Option::Some(sig) = ext_own_map.fn_loan_sigs.get(&canon) {
            let mut cloned = sig.clone_sig();
            cloned.def = src_def;
            ext_own_map.register_fn_loan_sig(cloned);
        }
        if let Option::Some(entry) = ext_open_map.lookup_def(&canon) {
            ext_open_map.insert_def(src_def, entry.open_scope, entry.same_crate, entry.is_ghost);
        }
        if src_def != canon {
            if let Option::Some(members) = owner_assocs.get(&canon) {
                crate_assocs.update(cidx, |dst| {
                    for mi in 0usize..members.len() {
                        dst.push(WsExternAssoc {
                            owner: src_def,
                            name: members[mi].0.clone(),
                            kind: members[mi].1,
                            member_def: members[mi].2,
                        });
                    }
                });
            }
        }
    }
}

// ---- Line-Number Indexing & Location Resolution -----------------------------------------------------

/// Precomputes 0-based byte offsets of the start of each line in `src` (O(N)).
fn ws_build_line_starts(src: &str) -> Vec<u32> with Alloc {
    let bs = src.as_bytes();
    let mut starts: Vec<u32> = Vec::with_capacity(64usize);
    starts.push(0u32);
    for i in 0usize..bs.len() {
        if bs[i] == 10u8 && i + 1usize <= (u32::MAX as usize) {
            starts.push(u32::truncate(i + 1usize));
        }
    }
    starts
}

/// Returns 1-based line number for `byte_off` via binary search over `starts` (O(log L)).
fn ws_line_from_starts(starts: &Vec<u32>, byte_off: u32) -> u32 {
    let n = starts.len();
    if n == 0usize {
        return 1u32;
    }
    let mut lo: usize = 0usize;
    let mut hi: usize = n;
    while lo + 1usize < hi
        decreases hi - lo
    {
        let mid = lo + (hi - lo) / 2usize;
        if starts[mid] <= byte_off {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    u32::truncate(lo + 1usize)
}

fn ws_line_for_file(starts: &Vec<u32>, src: &str, byte_off: u32) -> u32 {
    if starts.len() > 0usize {
        return ws_line_from_starts(starts, byte_off);
    }
    let bs = src.as_bytes();
    let lim = if (byte_off as usize) < bs.len() { byte_off as usize } else { bs.len() };
    let mut line: u32 = 1u32;
    for i in 0usize..lim {
        if bs[i] == 10u8 { line += 1u32; }
    }
    line
}

/// Resolves `(file_idx, 1_based_line)` from a phase's `Option<SourceSpan>` using O(1) `FileId`
/// lookup and O(log L) line-start binary search (or lazy byte scan on first error).
fn ws_resolve_diag_loc(
    phase: &str,
    span_opt: Option<SourceSpan>,
    krate: &LoadedCrate,
    file_id_to_idx: &HashMap<u32, usize>,
    line_starts: &Vec<Vec<u32>>,
    fallback_fi: usize,
) -> (usize, u32) {
    let sp = match span_opt {
        Option::Some(s) => s,
        Option::None => return (fallback_fi, 0u32),
    };
    if phase == "check8" {
        if sp.line <= 1u32 {
            let line = ws_line_for_file(&line_starts[fallback_fi], krate.files[fallback_fi].source.as_str(), sp.col);
            return (fallback_fi, line);
        }
        return (fallback_fi, sp.line);
    }
    if phase == "loans" || phase == "borrow" {
        if sp.line > 0u32 {
            let fid_raw = sp.line - 1u32;
            if let Option::Some(fi_ref) = file_id_to_idx.get(&fid_raw) {
                let fi = *fi_ref;
                let byte_off = if sp.col > 0u32 { sp.col - 1u32 } else { 0u32 };
                let line = ws_line_for_file(&line_starts[fi], krate.files[fi].source.as_str(), byte_off);
                return (fi, line);
            }
        }
        return (fallback_fi, 0u32);
    }
    if sp.line > 0u32 {
        let fid_raw = sp.line - 1u32;
        if let Option::Some(fi_ref) = file_id_to_idx.get(&fid_raw) {
            let fi = *fi_ref;
            if (sp.col as usize) <= krate.files[fi].source.len() + 1usize {
                let byte_off = if sp.col > 0u32 { sp.col - 1u32 } else { 0u32 };
                let line = ws_line_for_file(&line_starts[fi], krate.files[fi].source.as_str(), byte_off);
                return (fi, line);
            }
        }
        return (fallback_fi, sp.line);
    }
    (fallback_fi, 0u32)
}

fn ws_resolve_single_file_line(
    phase: &str,
    span_opt: Option<SourceSpan>,
    starts: &Vec<u32>,
) -> u32 {
    let sp = match span_opt {
        Option::Some(s) => s,
        Option::None => return 0u32,
    };
    if phase == "check8" {
        if sp.line <= 1u32 {
            return ws_line_from_starts(starts, sp.col);
        }
        return sp.line;
    }
    if phase == "loans" || phase == "borrow" {
        let byte_off = if sp.col > 0u32 { sp.col - 1u32 } else { 0u32 };
        return ws_line_from_starts(starts, byte_off);
    }
    if sp.line <= 1u32 && sp.col > 0u32 {
        return ws_line_from_starts(starts, sp.col - 1u32);
    }
    sp.line
}

// ---- Exact `(phase, code)` Histogram & Filtered Diagnostic Sampler ----------------------------------

struct HistKey {
    key: String,
    phase: String,
    code: String,
}

impl Drop for HistKey {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let HistKey { key, phase, code } = self;
        let _ = (key, phase, code);
    }
}

struct HistEntry {
    phase: String,
    code: String,
    count: usize,
}

impl Drop for HistEntry {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let HistEntry { phase, code, count: _ } = self;
        let _ = (phase, code);
    }
}

struct DiagCollector {
    counts: HashMap<String, usize>,
    keys: Vec<HistKey>,
    samples: Vec<String>,
    filter_crate: String,
    filter_phase: String,
    filter_code: String,
    sample_limit: usize,
    /// Every types, loans and borrow diagnostic of the crate named `unit` (see `ws_unit_library_error`).
    unit_errors: Vec<WsUnitError>,
    /// The call rows of the crate named `unit`, by the call's span.
    unit_rows: WsUnitRows,
    /// A certified dependency calls a function whose effects are not known.
    unknown_deps: bool,
}

impl Drop for DiagCollector {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let DiagCollector {
            counts,
            keys,
            samples,
            filter_crate,
            filter_phase,
            filter_code,
            sample_limit: _,
            unit_errors,
            unit_rows,
        } = self;
        let _ = (counts, keys, samples, filter_crate, filter_phase, filter_code, unit_errors, unit_rows);
    }
}

fn ws_append_sanitized_msg(out: &mut String, msg: &str) with Alloc {
    let bs = msg.as_bytes();
    for i in 0usize..bs.len() {
        let b = bs[i];
        if b == 10u8 || b == 13u8 || b == 9u8 {
            out.push(' ');
        } else {
            out.push(b as char);
        }
    }
}

impl DiagCollector {
    fn new(
        filter_crate: &str,
        filter_phase: &str,
        filter_code: &str,
        sample_limit: usize,
    ) -> DiagCollector with Alloc {
        DiagCollector {
            counts: HashMap::new(),
            keys: Vec::new(),
            samples: Vec::with_capacity(if sample_limit < 64usize { sample_limit } else { 64usize }),
            filter_crate: String::from_str(filter_crate),
            filter_phase: String::from_str(filter_phase),
            filter_code: String::from_str(filter_code),
            sample_limit,
            unit_errors: Vec::new(),
            unit_rows: WsUnitRows::new(),
            unknown_deps: false,
        }
    }

    fn bump_bucket(&mut self, phase: &str, code: &str, delta: usize) with Alloc {
        if delta == 0usize {
            return;
        }
        let code_norm = if code.is_empty() { "unknown" } else { code };
        let mut key = String::with_capacity(phase.len() + code_norm.len() + 1usize);
        key.push_str(phase);
        key.push(':');
        key.push_str(code_norm);
        match self.counts.get(&key) {
            Option::Some(prev_ref) => {
                let next = *prev_ref + delta;
                let _ = self.counts.insert(key, next);
            }
            Option::None => {
                self.keys.push(HistKey {
                    key: key.clone(),
                    phase: String::from_str(phase),
                    code: String::from_str(code_norm),
                });
                let _ = self.counts.insert(key, delta);
            }
        }
    }

    fn wants_sample(&self, phase: &str, krate_name: &str, code: &str) -> bool {
        if self.samples.len() >= self.sample_limit {
            return false;
        }
        if !self.filter_crate.is_empty() && self.filter_crate.as_str() != krate_name {
            return false;
        }
        if !self.filter_phase.is_empty() && self.filter_phase.as_str() != phase {
            return false;
        }
        let code_norm = if code.is_empty() { "unknown" } else { code };
        if !self.filter_code.is_empty() && self.filter_code.as_str() != code_norm {
            return false;
        }
        true
    }

    fn push_sample(
        &mut self,
        phase: &str,
        krate_name: &str,
        file_path: &str,
        line: u32,
        code: &str,
        msg: &str,
    ) with Alloc {
        let code_norm = if code.is_empty() { "unknown" } else { code };
        let mut s = String::with_capacity(64usize + file_path.len() + msg.len());
        s.push_str("SAMPLE phase=");
        s.push_str(phase);
        s.push_str(" crate=");
        s.push_str(krate_name);
        s.push_str(" file=");
        s.push_str(file_path);
        s.push(':');
        ws_push_u64_dec(&mut s, line as u64);
        s.push_str(" code=");
        s.push_str(code_norm);
        s.push_str(" msg=");
        ws_append_sanitized_msg(&mut s, msg);
        self.samples.push(s);
    }

    fn record_with_loc(
        &mut self,
        phase: &str,
        krate_name: &str,
        file_path: &str,
        line: u32,
        code: &str,
        msg: &str,
    ) with Alloc {
        self.bump_bucket(phase, code, 1usize);
        if self.wants_sample(phase, krate_name, code) {
            self.push_sample(phase, krate_name, file_path, line, code, msg);
        }
    }

    fn append_hist_and_samples(&self, out: &mut String) with Alloc {
        let n = self.keys.len();
        let mut entries: Vec<HistEntry> = Vec::with_capacity(n);
        for i in 0usize..n {
            let count = match self.counts.get(&self.keys[i].key) {
                Option::Some(c_ref) => *c_ref,
                Option::None => 0usize,
            };
            entries.push(HistEntry {
                phase: self.keys[i].phase.clone(),
                code: self.keys[i].code.clone(),
                count,
            });
        }

        // Insertion sort descending by `count`, then ascending by `(phase, code)`.
        let mut order: Vec<usize> = Vec::with_capacity(n);
        for i in 0usize..n {
            order.push(i);
        }
        for i in 1usize..n {
            let cur = order[i];
            let mut j = i;
            while j > 0usize
                decreases j
            {
                let prev = order[j - 1usize];
                let a = &entries[cur];
                let b = &entries[prev];
                let cur_before = if a.count != b.count {
                    a.count > b.count
                } else if a.phase.as_str() != b.phase.as_str() {
                    ws_str_lt(a.phase.as_str(), b.phase.as_str())
                } else {
                    ws_str_lt(a.code.as_str(), b.code.as_str())
                };
                if cur_before {
                    order.update(j, |v| { *v = prev; });
                    j -= 1usize;
                } else {
                    break;
                }
            }
            order.update(j, |v| { *v = cur; });
        }

        for i in 0usize..n {
            let e = &entries[order[i]];
            out.push_str("HIST phase=");
            out.push_str(e.phase.as_str());
            out.push_str(" code=");
            out.push_str(e.code.as_str());
            out.push_str(" count=");
            ws_push_u64_dec(out, e.count as u64);
            out.push('\n');
        }
        for i in 0usize..self.samples.len() {
            out.push_str(self.samples[i].as_str());
            out.push('\n');
        }
    }
}

fn ws_fmt_crate_line(
    name: &str,
    files: usize,
    lines: usize,
    resolve_us: u64,
    types_us: u64,
    loans_us: u64,
    borrow_us: u64,
    hir_us: u64,
    check8_us: u64,
    res_errs: usize,
    ty_errs: usize,
    loan_errs: usize,
    brw_errs: usize,
    c8_errs: usize,
    leaves: usize,
) -> String with Alloc {
    let mut cl = String::from_str("WS_CRATE name=");
    cl.push_str(name);
    cl.push_str(" files=");
    ws_push_u64_dec(&mut cl, files as u64);
    cl.push_str(" lines=");
    ws_push_u64_dec(&mut cl, lines as u64);
    cl.push_str(" resolve_us=");
    ws_push_u64_dec(&mut cl, resolve_us);
    cl.push_str(" types_us=");
    ws_push_u64_dec(&mut cl, types_us);
    cl.push_str(" loans_us=");
    ws_push_u64_dec(&mut cl, loans_us);
    cl.push_str(" borrow_us=");
    ws_push_u64_dec(&mut cl, borrow_us);
    cl.push_str(" hir_us=");
    ws_push_u64_dec(&mut cl, hir_us);
    cl.push_str(" check8_us=");
    ws_push_u64_dec(&mut cl, check8_us);
    cl.push_str(" res_errs=");
    ws_push_u64_dec(&mut cl, res_errs as u64);
    cl.push_str(" ty_errs=");
    ws_push_u64_dec(&mut cl, ty_errs as u64);
    cl.push_str(" loan_errs=");
    ws_push_u64_dec(&mut cl, loan_errs as u64);
    cl.push_str(" brw_errs=");
    ws_push_u64_dec(&mut cl, brw_errs as u64);
    cl.push_str(" c8_errs=");
    ws_push_u64_dec(&mut cl, c8_errs as u64);
    cl.push_str(" leaves=");
    ws_push_u64_dec(&mut cl, leaves as u64);
    cl
}

fn ws_compute_lps(lines_u64: u64, total_us: u64) -> u64 {
    if total_us == 0u64 {
        return 0u64;
    }
    if lines_u64 <= (u64::MAX / 1_000_000u64) {
        (lines_u64 * 1_000_000u64) / total_us
    } else {
        lines_u64 / (total_us / 1_000_000u64 + 1u64)
    }
}

fn ws_append_summary_line(
    out: &mut String,
    manifest_path: &str,
    verdict: &str,
    crates: usize,
    files: usize,
    lines_u64: u64,
    total_us: u64,
    load_us: u64,
    resolve_us: u64,
    types_us: u64,
    loans_us: u64,
    borrow_us: u64,
    hir_us: u64,
    check8_us: u64,
    lex_errs: usize,
    parse_errs: usize,
    use_unres: usize,
    pipe_miss: usize,
    tac_miss: usize,
    res_errs: usize,
    ty_errs: usize,
    loan_errs: usize,
    brw_errs: usize,
    c8_errs: usize,
    leaves: usize,
) with Alloc {
    let lps = ws_compute_lps(lines_u64, total_us);
    out.push_str("WS_CHECK manifest=");
    out.push_str(manifest_path);
    out.push_str(" verdict=");
    out.push_str(verdict);
    out.push_str(" crates=");
    ws_push_u64_dec(out, crates as u64);
    out.push_str(" files=");
    ws_push_u64_dec(out, files as u64);
    out.push_str(" lines=");
    ws_push_u64_dec(out, lines_u64);
    out.push_str(" total_us=");
    ws_push_u64_dec(out, total_us);
    out.push_str(" lps=");
    ws_push_u64_dec(out, lps);
    out.push_str(" load_us=");
    ws_push_u64_dec(out, load_us);
    out.push_str(" resolve_us=");
    ws_push_u64_dec(out, resolve_us);
    out.push_str(" types_us=");
    ws_push_u64_dec(out, types_us);
    out.push_str(" loans_us=");
    ws_push_u64_dec(out, loans_us);
    out.push_str(" borrow_us=");
    ws_push_u64_dec(out, borrow_us);
    out.push_str(" hir_us=");
    ws_push_u64_dec(out, hir_us);
    out.push_str(" check8_us=");
    ws_push_u64_dec(out, check8_us);
    out.push_str(" lex_errs=");
    ws_push_u64_dec(out, lex_errs as u64);
    out.push_str(" parse_errs=");
    ws_push_u64_dec(out, parse_errs as u64);
    out.push_str(" use_unres=");
    ws_push_u64_dec(out, use_unres as u64);
    out.push_str(" pipe_miss=");
    ws_push_u64_dec(out, pipe_miss as u64);
    out.push_str(" tac_miss=");
    ws_push_u64_dec(out, tac_miss as u64);
    out.push_str(" res_errs=");
    ws_push_u64_dec(out, res_errs as u64);
    out.push_str(" ty_errs=");
    ws_push_u64_dec(out, ty_errs as u64);
    out.push_str(" loan_errs=");
    ws_push_u64_dec(out, loan_errs as u64);
    out.push_str(" brw_errs=");
    ws_push_u64_dec(out, brw_errs as u64);
    out.push_str(" c8_errs=");
    ws_push_u64_dec(out, c8_errs as u64);
    out.push_str(" leaves=");
    ws_push_u64_dec(out, leaves as u64);
}

// ---- Standalone `.tl` File Checker ------------------------------------------------------------------

fn ws_check_single_file(
    file_path: &str,
    collector: &mut DiagCollector,
    target_x64: bool,
    over_libs: bool,
) -> (String, u8) with Alloc + World + div {
    let t_all0 = ws_now_ns();
    let src_bytes = match fs_read(file_path) {
        Result::Ok(b) => b,
        Result::Err(_) => {
            let mut s = String::from_str("WS_CHECK manifest=");
            s.push_str(file_path);
            s.push_str(" verdict=load_err detail=failed to read file");
            return (s, 1u8);
        }
    };
    let lines = ws_count_lines(src_bytes.as_slice());
    let src_digest = blake3_hash(src_bytes.as_slice());
    let src_str = match String::from_utf8(src_bytes.clone()) {
        Result::Ok(s) => s,
        Result::Err(_) => String::new(),
    };
    let starts = ws_build_line_starts(src_str.as_str());
    let krate_name = path_basename(file_path);
    let fid = FileId::from_raw(0u32);

    let mut lex_errs: usize = 0usize;
    let mut parse_errs: usize = 0usize;
    let mut res_errs: usize = 0usize;
    let mut ty_errs: usize = 0usize;
    let mut loan_errs: usize = 0usize;
    let mut brw_errs: usize = 0usize;
    let mut c8_errs: usize = 0usize;
    let mut lib_error: Option<Result<Option<WsUnitError>, String>> = Option::None;
    let mut leaves: usize = 0usize;

    let mut resolve_us: u64 = 0u64;
    let mut types_us: u64 = 0u64;
    let mut loans_us: u64 = 0u64;
    let mut borrow_us: u64 = 0u64;
    let mut hir_us: u64 = 0u64;
    let mut check8_us: u64 = 0u64;

    let t_load0 = ws_now_ns();
    let lex_res: Result<LexOutput, LexErr> = handle {
        let out = handle {
            lex(fid, src_digest.copy(), src_bytes.as_slice())
        } with {
            Diag::report(d) => {
                if d.severity == DiagSeverity::Error {
                    lex_errs += 1usize;
                    let line = ws_resolve_single_file_line("lex", d.span, &starts);
                    collector.record_with_loc(
                        "lex",
                        krate_name.as_str(),
                        file_path,
                        line,
                        d.code.as_str(),
                        d.message.as_str(),
                    );
                }
                resume
            }
        };
        Result::Ok(out)
    } with {
        Fail::fail(e) => Result::Err(e),
    };

    let mut arena = AstArena::new();
    let mut ast_opt: Option<AstFile> = Option::None;
    match &lex_res {
        Result::Ok(lex_out) => {
            let pr: Result<AstFile, ParseErr> = handle {
                let out = handle {
                    let mut parser = Parser::new(lex_out);
                    parser.parse_source_file(&mut arena, src_bytes.as_slice())
                } with {
                    Diag::report(d) => {
                        if d.severity == DiagSeverity::Error {
                            parse_errs += 1usize;
                            let line = ws_resolve_single_file_line("parse", d.span, &starts);
                            collector.record_with_loc(
                                "parse",
                                krate_name.as_str(),
                                file_path,
                                line,
                                d.code.as_str(),
                                d.message.as_str(),
                            );
                        }
                        resume
                    }
                };
                Result::Ok(out)
            } with {
                Fail::fail(e) => Result::Err(e),
            };
            match pr {
                Result::Ok(af) => {
                    ast_opt = Option::Some(af);
                }
                Result::Err(_) => {
                    if parse_errs == 0usize {
                        parse_errs = 1usize;
                        collector.record_with_loc("parse", krate_name.as_str(), file_path, 0u32, "parse-fail", "parse failed");
                    }
                }
            }
        }
        Result::Err(_) => {
            if lex_errs == 0usize {
                lex_errs = 1usize;
                collector.record_with_loc("lex", krate_name.as_str(), file_path, 0u32, "lex-fail", "lex failed");
            }
        }
    }
    let load_us = ws_now_ns().saturating_sub(t_load0) / 1000u64;

    if let Option::Some(af) = ast_opt {
        let mut ast_files: Vec<AstFile> = Vec::with_capacity(1usize);
        ast_files.push(af);
        let one_slice = ast_files.as_slice().sub_slice(0usize, 1usize);

        let tr0 = ws_now_ns();
        let (prelude_tab, tactic_scope) = ws_build_prelude();
        let mut resolver = Resolver::new(CrateId::LOCAL, prelude_tab, tactic_scope);
        resolver.register_source(fid, src_str.clone());
        let mut tc = TypeChecker::new();
        tc.orphan_home = Option::Some(CrateId::LOCAL);
        tc.register_source(fid, src_str.clone());
        tc.unknowns_checked_elsewhere = crate::pcc_cli::pcc_library_root(file_path).is_some();
        let mut assoc_effects: Vec<(String, String, Option<Vec<String>>)> = Vec::new();
        ws_note_assoc_effects(&arena, fid, src_str.as_str(), &mut assoc_effects);
        let mut renames: Vec<String> = Vec::new();
        ws_note_renames(&arena, fid, src_str.as_str(), &mut renames);
        tc.assoc_rows = ws_copy_assoc_effects(&assoc_effects, &renames);
        crate::pcc_cli::pcc_seed_standalone_extern_enums(
            file_path,
            src_str.as_str(),
            &one_slice[0usize],
            &arena,
            &mut resolver,
            &mut tc,
        );
        let mut res_map = handle {
            resolver.resolve_crate(one_slice, &arena)
        } with {
            Diag::report(d) => {
                if d.severity == DiagSeverity::Error {
                    res_errs += 1usize;
                    let line = ws_resolve_single_file_line("resolve", d.span, &starts);
                    collector.record_with_loc(
                        "resolve",
                        krate_name.as_str(),
                        file_path,
                        line,
                        d.code.as_str(),
                        d.message.as_str(),
                    );
                }
                resume
            }
        };
        ws_seed_lang_items(&mut res_map);
        resolve_us = ws_now_ns().saturating_sub(tr0) / 1000u64;

        let tt0 = ws_now_ns();
        let mut types = handle {
            tc.check_crate(one_slice, &arena, &res_map)
        } with {
            Diag::report(d) => {
                if d.severity == DiagSeverity::Error {
                    // What an `impl` must restate to be proven does not refuse an unproven build.
                    let proof_only = d.code.as_str() == "trait-ensures" || d.code.as_str() == "trait-requires";
                    let line = ws_resolve_single_file_line("types", d.span, &starts);
                    collector.unit_errors.push(WsUnitError {
                        code: d.code.clone(),
                        msg: d.message.clone(),
                        line,
                        at: ws_diag_offset(&d),
                        phase: String::from_str("types"),
                    });
                    if !proof_only {
                        ty_errs += 1usize;
                        collector.record_with_loc(
                            "types",
                            krate_name.as_str(),
                            file_path,
                            line,
                            d.code.as_str(),
                            d.message.as_str(),
                        );
                    }
                }
                resume
            }
        };
        let method_errs = crate::pcc_cli::pcc_library_method_errors(file_path, &tc.unchecked_methods);
        for mi in 0usize..method_errs.len() {
            let (code, msg, sp) = &method_errs[mi];
            ty_errs += 1usize;
            let line = ws_line_from_starts(&starts, sp.lo);
            collector.record_with_loc("types", krate_name.as_str(), file_path, line, code.as_str(), msg.as_str());
        }
        match crate::pcc_cli::pcc_missing_library_imports(file_path, src_str.as_str(), &arena, &one_slice[0usize]) {
            Result::Ok(missing) => {
                for mi in 0usize..missing.len() {
                    res_errs += 1usize;
                    let mut msg = String::from_str("unresolved import `");
                    msg.push_str(missing[mi].as_str());
                    msg.push_str("`");
                    collector.record_with_loc("resolve", krate_name.as_str(), file_path, 0u32, "unknown-name", msg.as_str());
                }
            }
            Result::Err(e) => {
                res_errs += 1usize;
                collector.record_with_loc("resolve", krate_name.as_str(), file_path, 0u32, "unknown-name", e.as_str());
            }
        }
        types_us = ws_now_ns().saturating_sub(tt0) / 1000u64;

        let tl0 = ws_now_ns();
        let mut ls = LoanSolver::new(LoanMode::InferredLoanSet);
        let loans = handle {
            ls.solve_crate(one_slice, &arena, &res_map, &types)
        } with {
            Diag::report(d) => {
                if d.severity == DiagSeverity::Error {
                    loan_errs += 1usize;
                    let line = ws_resolve_single_file_line("loans", d.span, &starts);
                    collector.record_with_loc(
                        "loans",
                        krate_name.as_str(),
                        file_path,
                        line,
                        d.code.as_str(),
                        d.message.as_str(),
                    );
                }
                resume
            }
        };
        loans_us = ws_now_ns().saturating_sub(tl0) / 1000u64;

        let tb0 = ws_now_ns();
        // A value of an imported `Copy` type is copied, not moved. The check that
        // `ws_unit_library_error` compares the workspace's with (`!over_libs`) does not know this:
        // what it reports too is left to the caller's passes, which do.
        let imports = if over_libs {
            Option::Some(crate::pcc_cli::pcc_import_copy(
                file_path,
                src_str.as_str(),
                &one_slice[0usize],
                &arena,
                &res_map,
                &mut types,
                tc.imported_copy.as_slice(),
            ))
        } else {
            Option::None
        };
        let mut bc: BorrowChecker = BorrowChecker::new();
        if crate::pcc_cli::pcc_library_root(file_path).is_some() {
            bc.leave_libraries_to_their_check();
        }
        let _brep = handle {
            match &imports {
                Option::Some(im) => {
                    bc.know_copies(im.locals.as_slice());
                    bc.check_crate_with_extern(one_slice, &arena, &res_map, &types, &loans, &im.ext)
                }
                Option::None => bc.check_crate(one_slice, &arena, &res_map, &types, &loans),
            }
        } with {
            Diag::report(d) => {
                if d.severity == DiagSeverity::Error {
                    brw_errs += 1usize;
                    let line = ws_resolve_single_file_line("borrow", d.span, &starts);
                    collector.unit_errors.push(WsUnitError {
                        code: d.code.clone(),
                        msg: d.message.clone(),
                        line,
                        at: ws_diag_offset(&d),
                        phase: String::from_str("borrow"),
                    });
                    collector.record_with_loc(
                        "borrow",
                        krate_name.as_str(),
                        file_path,
                        line,
                        d.code.as_str(),
                        d.message.as_str(),
                    );
                }
                resume
            }
        };
        borrow_us = ws_now_ns().saturating_sub(tb0) / 1000u64;

        // Alone, a file does not say what the functions of `lang` and `std` do: the check over
        // their sources does.
        if over_libs && res_errs == 0usize && ty_errs == 0usize {
            if let Option::Some(root) = crate::pcc_cli::pcc_library_root(file_path) {
                let mut rows = WsUnitRows::new();
                lib_error = Option::Some(ws_unit_library_error(file_path, root.as_str(), false, &mut rows));
                ws_apply_call_rows(&rows, &arena, &mut types);
            }
        }

        let mut effect_decls: Vec<(String, Option<Vec<String>>)> = Vec::new();
        ws_note_effect_decls(&arena, fid, src_str.as_str(), &mut effect_decls);
        ws_note_effect_names(&effect_decls, &mut types);
        ws_note_assoc_names(&assoc_effects, &effect_decls, &mut types);

        let th0 = ws_now_ns();
        let mut hir = lower_crate_to_hir(
            krate_name.clone(),
            src_digest,
            src_bytes.as_slice(),
            one_slice,
            &arena,
            &res_map,
            &types,
        );
        hir_us = ws_now_ns().saturating_sub(th0) / 1000u64;

        let tc80 = ws_now_ns();
        let c8_cfg = Check8Config::standard();
        let c8_rep = handle {
            handle {
                run_check8(&mut hir, &c8_cfg)
            } with {
                Steps::tick(_n) => { resume }
            }
        } with {
            Diag::report(d) => {
                if d.severity == DiagSeverity::Error {
                    c8_errs += 1usize;
                    let line = ws_resolve_single_file_line("check8", d.span, &starts);
                    collector.record_with_loc(
                        "check8",
                        krate_name.as_str(),
                        file_path,
                        line,
                        d.code.as_str(),
                        d.message.as_str(),
                    );
                }
                resume
            }
        };
        leaves = c8_rep.leaves.entries.len();
        check8_us = ws_now_ns().saturating_sub(tc80) / 1000u64;
    }

    if over_libs && lex_errs == 0usize && parse_errs == 0usize && res_errs == 0usize && ty_errs == 0usize
        && loan_errs == 0usize && brw_errs == 0usize && c8_errs == 0usize
    {
        // Without library sources nothing of `lang` or `std` passed the checks above.
        if let Option::Some(found) = &lib_error {
            match found {
                Result::Ok(Option::None) => {}
                Result::Ok(Option::Some(e)) => {
                    if e.phase.as_str() == "types" {
                        ty_errs += 1usize;
                    } else if e.phase.as_str() == "loans" {
                        loan_errs += 1usize;
                    } else {
                        brw_errs += 1usize;
                    }
                    collector.record_with_loc(
                        e.phase.as_str(),
                        krate_name.as_str(),
                        file_path,
                        e.line,
                        e.code.as_str(),
                        e.msg.as_str(),
                    );
                }
                Result::Err(msg) => {
                    brw_errs += 1usize;
                    collector.record_with_loc("borrow", krate_name.as_str(), file_path, 0u32, "library-load", msg.as_str());
                }
            }
        }
    }

    let total_us = ws_now_ns().saturating_sub(t_all0) / 1000u64;
    let all_clean = lex_errs == 0usize
        && parse_errs == 0usize
        && res_errs == 0usize
        && ty_errs == 0usize
        && loan_errs == 0usize
        && brw_errs == 0usize
        && c8_errs == 0usize;
    let (status, verdict): (u8, &str) = if all_clean {
        (0u8, "unverified")
    } else if lex_errs > 0usize || parse_errs > 0usize {
        (1u8, "parse_err")
    } else {
        (2u8, "check_err")
    };

    let mut out = String::new();
    let cl = ws_fmt_crate_line(
        krate_name.as_str(),
        1usize,
        lines,
        resolve_us,
        types_us,
        loans_us,
        borrow_us,
        hir_us,
        check8_us,
        res_errs,
        ty_errs,
        loan_errs,
        brw_errs,
        c8_errs,
        leaves,
    );
    out.push_str(cl.as_str());
    out.push('\n');
    collector.append_hist_and_samples(&mut out);
    ws_append_summary_line(
        &mut out,
        file_path,
        verdict,
        1usize,
        1usize,
        lines as u64,
        total_us,
        load_us,
        resolve_us,
        types_us,
        loans_us,
        borrow_us,
        hir_us,
        check8_us,
        lex_errs,
        parse_errs,
        0usize,
        0usize,
        0usize,
        res_errs,
        ty_errs,
        loan_errs,
        brw_errs,
        c8_errs,
        leaves,
    );
    (out, status)
}

// ---- Main Entrypoint (`tl.toml` Workspace or Standalone `.tl` File) ---------------------------------

/// Resolver for crate `cidx`.  With `bind_mods`, the crate's modules are reachable by `crate::`
/// paths as when the whole workspace is checked.  Also returns the crate's alias and the duplicate
/// leaf module names, which `ws_bind_dup_leaves` binds for one file group at a time.
pub fn ws_new_crate_resolver(
    ws: &LoadedWorkspace,
    cidx: usize,
    crate_items: &Vec<Vec<usize>>,
    bind_mods: bool,
    mut prelude_tab: PreludeTable,
    tactic_scope: TacticScope,
) -> (Resolver, String, HashMap<String, Vec<(String, DefId)>>) with Alloc + div {
    let krate = &ws.crates[cidx];
    let (self_mod_bindings, dup_leaf_by_parent) = if bind_mods {
        ws_register_self_crate_mod_prelude(ws, cidx, &mut prelude_tab)
    } else {
        (Vec::new(), HashMap::new())
    };
    let self_aname_str = if krate.aliases.len() > 0usize {
        krate.aliases[0usize].clone()
    } else {
        krate.name.clone()
    };
    let mut resolver = Resolver::new(krate.crate_id, prelude_tab, tactic_scope);
    ws_populate_resolver_from_ws(&mut resolver, ws, crate_items, cidx);
    let sp_mod = Span { file: FileId::from_raw(0u32), lo: 0u32, hi: 0u32 };
    for bi in 0usize..self_mod_bindings.len() {
        let b = &self_mod_bindings[bi];
        let entry = ScopeEntry {
            res: Resolution::Def(DefKind::Mod, b.2),
            vis: VisScope::Pub,
            origin: BindingOrigin::LocalDecl,
            span: sp_mod,
        };
        resolver.register_extern_binding_ns(
            self_aname_str.as_str(),
            b.0.as_str(),
            Namespace::Type,
            b.1.as_str(),
            entry,
        );
    }
    (resolver, self_aname_str, dup_leaf_by_parent)
}

/// Points duplicate sibling leaf module names at the siblings of the module `mod_path`.
pub fn ws_bind_dup_leaves(
    resolver: &mut Resolver,
    self_alias: &str,
    dup_leaves: &HashMap<String, Vec<(String, DefId)>>,
    mod_path: &str,
) with Alloc {
    resolver.set_root_mod_path(mod_path);
    let parent = ws_mod_path_parent(mod_path);
    if parent.is_empty() {
        return;
    }
    if let Option::Some(dlist) = dup_leaves.get(&parent) {
        let sp_mod = Span { file: FileId::from_raw(0u32), lo: 0u32, hi: 0u32 };
        for di in 0usize..dlist.len() {
            let entry = ScopeEntry {
                res: Resolution::Def(DefKind::Mod, dlist[di].1),
                vis: VisScope::Pub,
                origin: BindingOrigin::LocalDecl,
                span: sp_mod,
            };
            resolver.register_extern_binding_ns(
                self_alias,
                parent.as_str(),
                Namespace::Type,
                dlist[di].0.as_str(),
                entry,
            );
        }
    }
}

/// Resolver for checking file `file_idx` of crate `cidx` on its own.
pub fn ws_new_file_resolver(
    ws: &LoadedWorkspace,
    cidx: usize,
    crate_items: &Vec<Vec<usize>>,
    file_idx: usize,
    prelude_tab: PreludeTable,
    tactic_scope: TacticScope,
) -> Resolver with Alloc + div {
    let (mut resolver, self_alias, dup_leaves) =
        ws_new_crate_resolver(ws, cidx, crate_items, true, prelude_tab, tactic_scope);
    let krate = &ws.crates[cidx];
    if file_idx < krate.files.len() {
        ws_bind_dup_leaves(
            &mut resolver,
            self_alias.as_str(),
            &dup_leaves,
            krate.files[file_idx].mod_path_str.as_str(),
        );
    }
    resolver
}

/// The prelude the workspace check uses, bound to the workspace's `#[lang]` items, and the lang
/// items to seed with `ws_seed_lang_items_with_ws`.
pub fn ws_workspace_prelude(ws: &LoadedWorkspace) -> (PreludeTable, TacticScope, Vec<(String, DefId)>) with Alloc + div {
    let mut env = WorkspaceTypeEnv::new();
    let mut own = ExternOwnershipMap::new();
    let (lang_map, lang_pairs) = ws_collect_workspace_lang_items(ws, &mut env, &mut own);
    let (prelude_tab, tactic_scope) = ws_build_prelude_with_lang(&lang_map);
    (prelude_tab, tactic_scope, lang_pairs)
}

/// For checking file `file_idx` of crate `cidx` on its own: aliases its module-level items to the
/// ids under which `ws_record_crate_decls` recorded them.
pub fn ws_alias_module_items(
    ws: &LoadedWorkspace,
    cidx: usize,
    file_idx: usize,
    res_map: &ResolveMap,
    ext_type_env: &WorkspaceTypeEnv,
    tc: &mut TypeChecker,
) with Alloc + div {
    if cidx >= ws.crates.len() || file_idx >= ws.crates[cidx].files.len() {
        return;
    }
    let krate = &ws.crates[cidx];
    let mut next_synth_def: u32 = WS_SYNTH_DEF_BASE;
    let remap = ws_build_group_def_remap(ws, cidx, krate, file_idx, res_map, &mut next_synth_def);
    for di in 0usize..res_map.defs.len() {
        let ldef = res_map.defs[di].id;
        if let Option::Some(mapped) = remap.get(&ldef) {
            if mapped.index >= WS_EXPORT_DEF_BASE {
                tc.register_local_def_alias(ldef, ext_type_env.canonical_def(*mapped));
            }
        }
    }
}

/// Where a function of the target crate is named, by the id its callers resolve it to.
pub struct WsDefSite {
    pub def: DefId,
    pub file: FileId,
    pub lo: u32,
}

impl Drop for WsDefSite {
    effect E = Alloc;
    fn drop(self) {
        let WsDefSite { def, file, lo } = self;
        let _ = (def, file, lo);
    }
}

/// Front-end tables of the dependencies of crate `cidx` (and, with `include_target`, of `cidx`
/// itself), built as the workspace check builds them, for tools that check files of crate `cidx`
/// on their own: types, variants, fields and constant values are recorded into `ext_type_env`
/// under the exported `DefId`s.  Returns the associated names (variants, methods, constants) to
/// register on the resolver, the enums in `enum_defs`, and the target's functions in `def_sites`.
pub fn ws_record_crate_decls(
    ws: &LoadedWorkspace,
    cidx: usize,
    crate_items: &Vec<Vec<usize>>,
    include_target: bool,
    ext_type_env: &mut WorkspaceTypeEnv,
    enum_defs: &mut Vec<DefId>,
    def_sites: &mut Vec<WsDefSite>,
) -> Vec<Vec<WsExternAssoc>> with Alloc + div {
    let mut crate_assocs: Vec<Vec<WsExternAssoc>> = Vec::with_capacity(ws.crates.len());
    for _ in 0usize..ws.crates.len() {
        crate_assocs.push(Vec::new());
    }
    if cidx >= ws.crates.len() {
        return crate_assocs;
    }
    let mut ext_own_map = ExternOwnershipMap::new();
    let mut ext_open_map = ExternOpenMap::new();
    let (ws_lang_map, ws_lang_pairs) = ws_collect_workspace_lang_items(ws, ext_type_env, &mut ext_own_map);
    let crate_reexports = ws_collect_reexport_aliases(ws);
    let crate_order = ws_compute_crate_topo_order(ws);
    let mut owner_assocs: HashMap<DefId, Vec<(String, DefKind, DefId)>> = HashMap::new();
    for ord_i in 0usize..crate_order.len() {
        let ci = crate_order[ord_i];
        if ci == cidx && !include_target {
            break;
        }
        let krate = &ws.crates[ci];
        if krate.name.as_str() == "std" {
            ext_type_env.std_crate = Option::Some(krate.crate_id);
        }
        ws_bridge_reexports(
            ci,
            &crate_reexports[ci],
            ext_type_env,
            &mut ext_own_map,
            &mut ext_open_map,
            &owner_assocs,
            &mut crate_assocs,
        );
        let mut tracked =
            ws_prescan_crate_open_and_mods(ws, ci, ext_type_env, &mut ext_own_map, &mut ext_open_map);
        ws_prescan_crate_type_aliases(ws, ci, &ws_lang_map, ext_type_env);
        let nf = krate.files.len();
        if nf > 0usize {
            let mut ast_files: Vec<AstFile> = Vec::with_capacity(nf);
            for fi in 0usize..nf {
                ast_files.push(ws_clone_ast_file(&krate.files[fi].ast));
            }
            let explicit_cnt = ws_count_explicit_root_files(krate);
            let (prelude_tab, tactic_scope) = ws_build_prelude_with_lang(&ws_lang_map);
            let (mut resolver, self_alias, dup_leaves) = ws_new_crate_resolver(
                ws,
                ci,
                crate_items,
                explicit_cnt < nf,
                prelude_tab,
                tactic_scope,
            );
            ws_register_all_extern_assocs(&mut resolver, &crate_assocs);
            for fi in 0usize..nf {
                resolver.register_source(krate.files[fi].file_id, krate.files[fi].source.clone());
            }
            let group_order = ws_compute_group_topo_order(krate, explicit_cnt);
            ext_type_env.pending_supers = Vec::new();
            let mut next_synth_def: u32 = WS_SYNTH_DEF_BASE;
            for gi in 0usize..group_order.len() {
                let (group_lo, group_hi) = group_order[gi];
                let group_slice = ast_files.as_slice().sub_slice(group_lo, group_hi);
                ws_bind_dup_leaves(
                    &mut resolver,
                    self_alias.as_str(),
                    &dup_leaves,
                    krate.files[group_lo].mod_path_str.as_str(),
                );
                let mut res_map = handle {
                    resolver.resolve_crate(group_slice, &krate.arena)
                } with {
                    Diag::report(_d) => { resume }
                };
                ws_seed_lang_items_with_ws(&mut res_map, &ws_lang_pairs);
                let def_remap =
                    ws_build_group_def_remap(ws, ci, krate, group_lo, &res_map, &mut next_synth_def);
                let mut tc = TypeChecker::new();
                tc.in_library = krate.name.as_str() == "std" || krate.name.as_str() == "lang";
                tc.final_group = gi + 1usize == group_order.len();
                if !tc.in_library { tc.orphan_home = Option::Some(krate.crate_id); }
                for di in 0usize..res_map.defs.len() {
                    let info = &res_map.defs[di];
                    if let Option::Some(mapped) = def_remap.get(&info.id) {
                        let canon = ext_type_env.canonical_def(*mapped);
                        tc.register_local_def_alias(info.id, canon);
                        if ci == cidx && info.kind == DefKind::Fn {
                            def_sites.push(WsDefSite { def: canon, file: info.span.file, lo: info.span.lo });
                        }
                    }
                }
                for sfi in group_lo..group_hi {
                    tc.register_source(krate.files[sfi].file_id, krate.files[sfi].source.clone());
                }
                let types = handle {
                    tc.check_crate_with_env(group_slice, &krate.arena, &res_map, ext_type_env)
                } with {
                    Diag::report(_d) => { resume }
                };
                for vi in 0usize..types.enum_variant_keys.len() {
                    let canon = ws_remap_def(types.enum_variant_keys[vi], &def_remap);
                    let mut seen = false;
                    for k in 0usize..enum_defs.len() {
                        if enum_defs[k] == canon {
                            seen = true;
                            break;
                        }
                    }
                    if !seen {
                        enum_defs.push(canon);
                    }
                }
                ws_record_group_into_type_env(ext_type_env, &res_map, &types, &def_remap);
                ws_record_group_assocs(
                    ci,
                    &res_map,
                    &types,
                    &def_remap,
                    &mut resolver,
                    &mut ext_open_map,
                    &mut tracked,
                    &mut crate_assocs,
                    &mut owner_assocs,
                );
            }
        }
        ws_finish_crate_open_scope(&mut ext_open_map, &tracked);
        ws_bridge_reexports(
            ci,
            &crate_reexports[ci],
            ext_type_env,
            &mut ext_own_map,
            &mut ext_open_map,
            &owner_assocs,
            &mut crate_assocs,
        );
        if ci == cidx {
            break;
        }
    }
    crate_assocs
}

/// Checks a `tl.toml` workspace (all loaded crates) or a standalone `.tl` file, returning formatted
/// `WS_CRATE`, sorted descending `HIST`, filtered `SAMPLE`, and final `WS_CHECK` output + exit code.
pub fn ws_check_entry(
    manifest_path: &str,
    filter_crate: &str,
    filter_phase: &str,
    filter_code: &str,
    sample_limit: usize,
) -> (String, u8) with Alloc + World + div {
    ws_check_entry_for_target(manifest_path, filter_crate, filter_phase, filter_code, sample_limit, false)
}

/// `ws_check_entry` under the `#[cfg(..)]` environment of `--target`.
pub fn ws_check_entry_for_target(
    manifest_path: &str,
    filter_crate: &str,
    filter_phase: &str,
    filter_code: &str,
    sample_limit: usize,
    target_x64: bool,
) -> (String, u8) with Alloc + World + div {
    let mut collector = DiagCollector::new(filter_crate, filter_phase, filter_code, sample_limit);
    if !is_manifest_path(manifest_path) {
        return ws_check_single_file(manifest_path, &mut collector, target_x64, true);
    }

    let t_all0 = ws_now_ns();
    let ws = match load_workspace(manifest_path) {
        Result::Ok(w) => w,
        Result::Err(err) => {
            let mut s = String::from_str("WS_CHECK manifest=");
            s.push_str(manifest_path);
            s.push_str(" verdict=load_err detail=");
            s.push_str(err.as_str());
            return (s, 1u8);
        }
    };
    ws_check_loaded(ws, manifest_path, &mut collector, t_all0, false, false)
}

/// The check of a `tl.toml` workspace that a certificate of its root crate stands on: every
/// crate is checked, and calls whose effects are unknown are refused outside `lang` and `std`.
pub fn ws_check_for_certification(manifest_path: &str, target_x64: bool) -> (String, u8) with Alloc + World + div {
    let t_all0 = ws_now_ns();
    let mut collector = DiagCollector::new("", "", "", 1usize);
    let _ = target_x64;
    let ws = match load_workspace(manifest_path) {
        Result::Ok(w) => w,
        Result::Err(err) => return (err, 1u8),
    };
    ws_check_loaded(ws, manifest_path, &mut collector, t_all0, false, true)
}

/// The bodies of the executable functions among `items`.
fn ws_exec_bodies(items: IdRange<Item>, ast: &AstArena, depth: u32, out: &mut Vec<Span>) with Alloc
    decreases depth
{
    if depth == 0u32 { return; }
    for i in 0u32..items.len() {
        let Option::Some(it) = ast.items.get(items.at(i)) else { continue; };
        let mut bodies: Vec<BlockId> = Vec::new();
        match &it.kind {
            ItemKind::Fn(f) => {
                if it.mods.ghost_span.is_none() {
                    if let Option::Some(b) = f.body { bodies.push(b); }
                }
            }
            ItemKind::Impl(im) => {
                for mi in 0usize..im.members.len() {
                    let m = &im.members[mi];
                    if let ImplMemberKind::Fn(f) = &m.kind {
                        if m.mods.ghost_span.is_none() {
                            if let Option::Some(b) = f.body { bodies.push(b); }
                        }
                    }
                }
            }
            ItemKind::Mod(md) => {
                if let Option::Some(ib) = &md.inline_body {
                    ws_exec_bodies(ib.items, ast, depth - 1u32, out);
                }
            }
            _ => {}
        }
        for bi in 0usize..bodies.len() {
            if let Option::Some(b) = ast.blocks.get(bodies[bi]) { out.push(b.span); }
        }
    }
}

/// A types, loans or borrow diagnostic of a standalone unit.
pub struct WsUnitError {
    pub code: String,
    pub msg: String,
    /// Zero when the diagnostic has no place in the unit.
    pub line: u32,
    /// `ws_diag_offset`.
    pub at: u32,
    pub phase: String,
}

/// A diagnostic's byte offset in its file, plus one; zero without a span.
pub fn ws_diag_offset(d: &Diagnostic) -> u32 {
    match &d.span {
        Option::Some(sp) => sp.col,
        Option::None => 0u32,
    }
}

/// Adds the names the `use` tree renames to, which other imports may start with.
fn ws_use_aliases(src: &str, tree: &UseTree, out: &mut HashMap<String, bool>) with Alloc + div {
    match &tree.kind {
        UseTreeKind::Alias { alias, .. } => { let _ = out.insert(ws_span_ident(src, *alias), true); }
        UseTreeKind::Group(children) => for ci in 0usize..children.len() {
            ws_use_aliases(src, &children[ci], out);
        },
        _ => {}
    }
}

/// Whether the unit imports from a crate that the check over `lang` and `std` does not load, so
/// that what it takes from there has no type. An import from something the file declares or
/// imports, or from the prelude, takes nothing from another crate.
fn ws_unit_imports_unloaded(krate: &LoadedCrate) -> bool with Alloc + div {
    let lf = &krate.files[0usize];
    let mut here: HashMap<String, bool> = HashMap::new();
    let mut paths: Vec<Vec<String>> = Vec::new();
    let no_prefix: Vec<String> = Vec::new();
    let known: [&str; 14usize] = [
        "lang", "std", "crate", "self", "super", "Copy", "Eq", "Clone", "Drop", "Option", "Result", "Seq",
        "View", "Iterator",
    ];
    for k in 0usize..known.len() {
        let _ = here.insert(String::from_str(known[k]), true);
    }
    for ii in 0u32..lf.ast.items.len() {
        let Option::Some(it) = krate.arena.items.get(lf.ast.items.at(ii)) else { continue; };
        let declared = match &it.kind {
            ItemKind::Mod(m) => Option::Some(m.name),
            ItemKind::Struct(s) => Option::Some(s.name),
            ItemKind::Enum(e) => Option::Some(e.name),
            ItemKind::TypeAlias(t) => Option::Some(t.name),
            ItemKind::Trait(t) => Option::Some(t.name),
            ItemKind::Effect(e) => Option::Some(e.name),
            ItemKind::Use(ut) => {
                ws_flatten_use_tree(lf.source.as_str(), ut, &no_prefix, &mut paths);
                ws_use_aliases(lf.source.as_str(), ut, &mut here);
                Option::None
            }
            _ => Option::None,
        };
        if let Option::Some(name) = declared {
            let _ = here.insert(ws_decl_ident_str(lf.source.as_str(), name), true);
        }
    }
    for pi in 0usize..paths.len() {
        if paths[pi].len() >= 2usize {
            let _ = here.insert(paths[pi][paths[pi].len() - 1usize].clone(), true);
        }
    }
    for pi in 0usize..paths.len() {
        if paths[pi].len() > 0usize && !here.contains_key(&paths[pi][0usize]) {
            return true;
        }
    }
    false
}

/// The first types, loans or borrow diagnostic that the workspace check of the standalone unit
/// `file_path` over the `lang` and `std` of `lib_root` has and the check of the file alone does
/// not: a file alone does not say what a library method returns or how it takes `self`.
///
/// Neither check loads the unit's other imports, so both may report moves of their `Copy` types.
/// What the file alone reports is left to the caller's own borrow passes, which know those.
pub fn ws_unit_library_error(file_path: &str, lib_root: &str, certifying: bool, rows: &mut WsUnitRows)
    -> Result<Option<WsUnitError>, String> with Alloc + World + div
{
    let t_all0 = ws_now_ns();
    let ws = load_standalone_workspace(file_path, lib_root)?;
    let mut exec: Vec<Span> = Vec::new();
    let mut unloaded_imports = false;
    for ci in 0usize..ws.crates.len() {
        let krate = &ws.crates[ci];
        if krate.name.as_str() == "unit" && krate.files.len() > 0usize {
            ws_exec_bodies(krate.files[0usize].ast.items, &krate.arena, 8u32, &mut exec);
            unloaded_imports = ws_unit_imports_unloaded(krate);
        }
    }
    let mut collector = DiagCollector::new("unit", "", "", 1usize);
    let _ = ws_check_loaded(ws, file_path, &mut collector, t_all0, true, false);
    for i in 0usize..collector.unit_rows.calls.len() {
        let r = &collector.unit_rows.calls[i];
        rows.calls.push((r.0, r.1, r.2.clone_row()));
    }
    for i in 0usize..collector.unit_rows.assoc.len() {
        let r = &collector.unit_rows.assoc[i];
        rows.assoc.push((r.0, r.1, r.2.clone_row()));
    }
    for i in 0usize..collector.unit_rows.assoc_names.len() {
        rows.assoc_names.push(collector.unit_rows.assoc_names[i].clone());
    }
    for i in 0usize..collector.unit_rows.shared_effects.len() {
        rows.shared_effects.push(collector.unit_rows.shared_effects[i].clone());
    }
    for i in 0usize..collector.unit_rows.absorbed.len() {
        let r = &collector.unit_rows.absorbed[i];
        let mut names: Vec<String> = Vec::new();
        for k in 0usize..r.2.len() {
            names.push(r.2[k].clone());
        }
        rows.absorbed.push((r.0, r.1, names));
    }
    let mut alone = DiagCollector::new("", "", "", 1usize);
    if collector.unit_errors.len() > 0usize {
        let _ = ws_check_single_file(file_path, &mut alone, false, false);
    }
    for i in 0usize..collector.unit_errors.len() {
        let e = &collector.unit_errors[i];
        // The check does not load the unit's other imports, so a type error outside executable
        // code, or about a name, may be its own. An `impl` method that does not have its trait
        // method's signature or `ensures`, or that declares effects its trait method does not (a
        // library generic calls it on the trait's row alone), or a type that is wrongly `Copy`,
        // is one wherever it is.
        let for_proof = e.code.as_str() == "trait-ensures" || e.code.as_str() == "trait-requires";
        if for_proof && !certifying { continue; }
        // What the file takes from an import that is not loaded has no type here.
        if unloaded_imports && (e.code.as_str() == "unknown-mutability" || e.code.as_str() == "for-item-unknown") { continue; }
        let everywhere = e.code.as_str() == "trait-signature" || e.code.as_str() == "row-outgrows-boundary"
            || e.code.as_str() == "copy-field" || e.code.as_str() == "copy-drop" || e.code.as_str() == "copy-linear"
            || e.code.as_str() == "supertrait-unsatisfied" || e.code.as_str() == "unsupported-const-trait-param"
            || e.code.as_str() == "ghost-linear-copy"
            || e.code.as_str() == "orphan-impl" || e.code.as_str() == "impl-shadowed"
            || e.code.as_str() == "drop-away-from-type" || e.code.as_str() == "method-not-for-type"
            || e.code.as_str() == "ambiguous-method";
        if e.phase.as_str() == "types" && !everywhere && !for_proof {
            if e.code.as_str() == "unknown-name" { continue; }
            let mut runs = false;
            for k in 0usize..exec.len() {
                if e.at > exec[k].lo && e.at <= exec[k].hi { runs = true; }
            }
            if !runs { continue; }
        }
        let mut known = false;
        for j in 0usize..alone.unit_errors.len() {
            let a = &alone.unit_errors[j];
            if a.at == e.at && a.code.as_str() == e.code.as_str() && a.phase.as_str() == e.phase.as_str() {
                known = true;
            }
        }
        if !known {
            return Result::Ok(Option::Some(WsUnitError {
                code: e.code.clone(),
                msg: e.msg.clone(),
                line: e.line,
                at: e.at,
                phase: e.phase.clone(),
            }));
        }
    }
    // One in a library file has no entry, and refuses the unit as it refuses a workspace.
    if collector.unit_errors.len() == 0usize {
        for i in 0usize..collector.keys.len() {
            let k = &collector.keys[i];
            if k.phase.as_str() == "loans" || k.phase.as_str() == "borrow" {
                return Result::Ok(Option::Some(WsUnitError {
                    code: k.code.clone(),
                    msg: String::from_str("in `lang` or `std`"),
                    line: 0u32,
                    at: 0u32,
                    phase: k.phase.clone(),
                }));
            }
        }
    }
    Result::Ok(Option::None)
}

/// Notes each `effect` declaration of `arena` named in file `file` (with source `src`): its name,
/// and for an alias of plain paths the last segment of each member.
fn ws_note_effect_decls(
    arena: &AstArena,
    file: FileId,
    src: &str,
    out: &mut Vec<(String, Option<Vec<String>>)>,
) with Alloc {
    let items = arena.items.as_slice();
    for i in 0usize..items.len() {
        match &items[i].kind {
            ItemKind::Effect(e) => {
                if let DeclIdent::Ident(sp) = e.name {
                    if sp.file.index() == file.index() {
                        out.push((ws_decl_ident_str(src, e.name), Option::None));
                    }
                }
            }
            ItemKind::EffectAlias(a) => {
                if let DeclIdent::Ident(sp) = a.name {
                    if sp.file.index() == file.index() {
                        let mut members: Vec<String> = Vec::with_capacity(a.effects.len());
                        let mut plain = true;
                        for j in 0usize..a.effects.len() {
                            if let EffectRefAst::Path(tp) = &a.effects[j] {
                                if tp.segs.len() > 0usize {
                                    if let PathSegKind::Ident(seg) = tp.segs[tp.segs.len() - 1usize].kind {
                                        members.push(ws_span_ident(src, seg));
                                        continue;
                                    }
                                }
                            }
                            plain = false;
                        }
                        let kept = if plain { Option::Some(members) } else { Option::None };
                        out.push((ws_decl_ident_str(src, a.name), kept));
                    }
                }
            }
            _ => {}
        }
    }
}

/// Gives `types` the aliases among `decls` whose name one declaration has, and the names two
/// declarations share.
fn ws_note_effect_names(decls: &Vec<(String, Option<Vec<String>>)>, types: &mut TypeTable) with Alloc {
    let mut count: HashMap<String, u32> = HashMap::with_capacity(decls.len() * 2usize + 4usize);
    for i in 0usize..decls.len() {
        let n = match count.get(&decls[i].0) {
            Option::Some(c) => *c,
            Option::None => 0u32,
        };
        let _ = count.insert(decls[i].0.clone(), if n < 2u32 { n + 1u32 } else { n });
    }
    for i in 0usize..decls.len() {
        let once = match count.get(&decls[i].0) {
            Option::Some(c) => *c == 1u32,
            Option::None => false,
        };
        if !once {
            types.shared_effects.push(decls[i].0.clone());
            continue;
        }
        if let Option::Some(members) = &decls[i].1 {
            let mut ms: Vec<String> = Vec::with_capacity(members.len());
            for j in 0usize..members.len() {
                ms.push(members[j].clone());
            }
            types.effect_aliases.push((decls[i].0.clone(), ms));
        }
    }
}

/// Notes each `impl`'s `effect E = ..` of `arena` in file `file` as (self type, `E`, members);
/// members that name an associated effect are `None`, as they depend on type arguments.
fn ws_note_assoc_effects(
    arena: &AstArena,
    file: FileId,
    src: &str,
    out: &mut Vec<(String, String, Option<Vec<String>>)>,
) with Alloc {
    let items = arena.items.as_slice();
    for i in 0usize..items.len() {
        if items[i].span.file.index() != file.index() {
            continue;
        }
        // An expansion may write `impl`s that are not listed here.
        if let ItemKind::Comptime(_) | ItemKind::Splice(_) = &items[i].kind {
            out.push((String::from_str("!expands"), String::new(), Option::None));
        }
        let ItemKind::Impl(im) = &items[i].kind else { continue; };
        let mut self_ty = im.self_ty;
        for _ in 0usize..4usize {
            if let Option::Some(t) = arena.types.get(self_ty) {
                if let TypeKind::Ref { inner, .. } = &t.kind { self_ty = *inner; }
            }
        }
        let Option::Some(t) = arena.types.get(self_ty) else { continue; };
        // The type as written; `*` where it may be any type.
        let self_name = match &t.kind {
            TypeKind::Path { path, .. } => {
                if path.segs.len() == 0usize {
                    continue;
                }
                let PathSegKind::Ident(nsp) = path.segs[path.segs.len() - 1usize].kind else { continue; };
                let mut n = ws_span_ident(src, nsp);
                for g in 0usize..im.generics.len() {
                    if let GenericParamAst::Type { name, .. } = &im.generics[g] {
                        if ws_span_ident(src, *name).as_str() == ws_span_ident(src, nsp).as_str() {
                            n = String::from_str("*");
                        }
                    }
                }
                n
            }
            TypeKind::QualPath(_) => String::from_str("*"),
            _ => continue,
        };
        for m in 0usize..im.members.len() {
            let ImplMemberKind::AssocEffDef { name, effects, .. } = &im.members[m].kind else { continue; };
            let mut members: Vec<String> = Vec::with_capacity(effects.len());
            let mut plain = true;
            for j in 0usize..effects.len() {
                let EffectRefAst::Path(tp) = &effects[j] else {
                    plain = false;
                    continue;
                };
                let n = tp.segs.len();
                if n == 0usize {
                    continue;
                }
                let PathSegKind::Ident(lsp) = tp.segs[n - 1usize].kind else {
                    plain = false;
                    continue;
                };
                let last = ws_span_ident(src, lsp);
                // Drop effects are not tracked.
                if last.as_str() == "Drop" {
                    continue;
                }
                let assoc = n >= 2usize && match tp.segs[0usize].kind {
                    PathSegKind::SelfUpper(_) => true,
                    PathSegKind::Ident(first) => {
                        let head = ws_span_ident(src, first);
                        let hb = head.as_bytes();
                        hb.len() > 0usize && hb[0usize] >= b'A' && hb[0usize] <= b'Z'
                    }
                    _ => false,
                };
                if assoc {
                    plain = false;
                } else {
                    members.push(last);
                }
            }
            let kept = if plain { Option::Some(members) } else { Option::None };
            out.push((self_name.clone(), ws_decl_ident_str(src, *name), kept));
        }
    }
}

fn ws_workspace_assoc_effects(ws: &LoadedWorkspace) -> (r: Vec<(String, String, Option<Vec<String>>)>) with Alloc {
    let mut out: Vec<(String, String, Option<Vec<String>>)> = Vec::new();
    for ci in 0usize..ws.crates.len() {
        for fi in 0usize..ws.crates[ci].files.len() {
            ws_note_assoc_effects(
                &ws.crates[ci].arena,
                ws.crates[ci].files[fi].file_id,
                ws.crates[ci].files[fi].source.as_str(),
                &mut out,
            );
        }
    }
    out
}

/// The names the `use .. as` of `tree` introduce.
fn ws_note_use_renames(tree: &UseTree, src: &str, out: &mut Vec<String>, depth: u32) with Alloc
    decreases depth
{
    if depth == 0u32 { return; }
    match &tree.kind {
        UseTreeKind::Alias { alias, .. } => out.push(ws_span_ident(src, *alias)),
        UseTreeKind::Group(children) => {
            for i in 0usize..children.len() {
                ws_note_use_renames(&children[i], src, out, depth - 1u32);
            }
        }
        _ => {}
    }
}

/// The names that a `type` alias or a `use .. as` of `arena`'s file `file` introduces.
fn ws_note_renames(arena: &AstArena, file: FileId, src: &str, out: &mut Vec<String>) with Alloc {
    let items = arena.items.as_slice();
    for i in 0usize..items.len() {
        if items[i].span.file.index() != file.index() {
            continue;
        }
        match &items[i].kind {
            ItemKind::TypeAlias(t) => out.push(ws_decl_ident_str(src, t.name)),
            ItemKind::Use(tree) => ws_note_use_renames(tree, src, out, 8u32),
            _ => {}
        }
    }
}

fn ws_workspace_renames(ws: &LoadedWorkspace) -> (r: Vec<String>) with Alloc {
    let mut out: Vec<String> = Vec::new();
    for ci in 0usize..ws.crates.len() {
        for fi in 0usize..ws.crates[ci].files.len() {
            ws_note_renames(
                &ws.crates[ci].arena,
                ws.crates[ci].files[fi].file_id,
                ws.crates[ci].files[fi].source.as_str(),
                &mut out,
            );
        }
    }
    out
}

/// Gives `tc` what each `impl` of `ws` defines its associated effects as. Once `tc` has checked,
/// `ws_note_workspace_effects` takes the result.
pub fn ws_seed_assoc_rows(ws: &LoadedWorkspace, tc: &mut TypeChecker) -> (r: Vec<(String, String, Option<Vec<String>>)>) with Alloc {
    let assoc = ws_workspace_assoc_effects(ws);
    let renames = ws_workspace_renames(ws);
    tc.assoc_rows = ws_copy_assoc_effects(&assoc, &renames);
    assoc
}

/// A copy of `a` for the type checker. An `impl` written for a name in `renames` may be for any
/// type, `*`.
fn ws_copy_assoc_effects(a: &Vec<(String, String, Option<Vec<String>>)>, renames: &Vec<String>) -> (r: Vec<(String, String, Option<Vec<String>>)>) with Alloc {
    let mut out: Vec<(String, String, Option<Vec<String>>)> = Vec::with_capacity(a.len());
    for i in 0usize..a.len() {
        let members = match &a[i].2 {
            Option::Some(ms) => {
                let mut c: Vec<String> = Vec::with_capacity(ms.len());
                for j in 0usize..ms.len() {
                    c.push(ms[j].clone());
                }
                Option::Some(c)
            }
            Option::None => Option::None,
        };
        let mut name = a[i].0.clone();
        for k in 0usize..renames.len() {
            if renames[k].as_str() == a[i].0.as_str() {
                name = String::from_str("*");
            }
        }
        out.push((name, a[i].1.clone(), members));
    }
    out
}

/// The names of `assoc` that no declaration of `decls` has.
fn ws_note_assoc_names(
    assoc: &Vec<(String, String, Option<Vec<String>>)>,
    decls: &Vec<(String, Option<Vec<String>>)>,
    types: &mut TypeTable,
) with Alloc {
    for i in 0usize..assoc.len() {
        // `!expands` rows name no effect.
        let mut declared = assoc[i].1.len() == 0usize;
        for k in 0usize..decls.len() {
            if decls[k].0.as_str() == assoc[i].1.as_str() {
                declared = true;
            }
        }
        for k in 0usize..types.assoc_names.len() {
            if types.assoc_names[k].as_str() == assoc[i].1.as_str() {
                declared = true;
            }
        }
        if !declared {
            types.assoc_names.push(assoc[i].1.clone());
        }
    }
}

/// Gives `types` the effect names every crate of `ws` declares.
pub fn ws_note_workspace_effects(ws: &LoadedWorkspace, assoc: &Vec<(String, String, Option<Vec<String>>)>, types: &mut TypeTable) with Alloc {
    let mut decls: Vec<(String, Option<Vec<String>>)> = Vec::new();
    for ci in 0usize..ws.crates.len() {
        for fi in 0usize..ws.crates[ci].files.len() {
            ws_note_effect_decls(
                &ws.crates[ci].arena,
                ws.crates[ci].files[fi].file_id,
                ws.crates[ci].files[fi].source.as_str(),
                &mut decls,
            );
        }
    }
    ws_note_effect_names(&decls, types);
    ws_note_assoc_names(assoc, &decls, types);
}

/// What the check over `lang` and `std` records of the unit's calls, by source span.
pub struct WsUnitRows {
    calls: Vec<(u32, u32, EffectRow)>,
    assoc: Vec<(u32, u32, EffectRow)>,
    assoc_names: Vec<String>,
    /// Effect names both the unit and a library declare, or two libraries do.
    shared_effects: Vec<String>,
    /// Closures of the unit whose effects the callee handles.
    absorbed: Vec<(u32, u32, Vec<String>)>,
}

impl WsUnitRows {
    pub fn new() -> (r: WsUnitRows) with Alloc {
        WsUnitRows {
            calls: Vec::new(), assoc: Vec::new(), assoc_names: Vec::new(), shared_effects: Vec::new(),
            absorbed: Vec::new(),
        }
    }
}

/// The rows of `rows` by the call of `ast` with the same span.
fn ws_rows_by_call(rows: &Vec<(u32, u32, EffectRow)>, ast: &AstArena) -> HashMap<ExprId, EffectRow> with Alloc {
    let mut by_span: HashMap<u64, usize> = HashMap::new();
    for i in 0usize..rows.len() {
        let _ = by_span.insert(((rows[i].0 as u64) << 32u64) | (rows[i].1 as u64), i);
    }
    let mut out: HashMap<ExprId, EffectRow> = HashMap::new();
    for i in 0usize..ast.exprs.len() {
        let e = &ast.exprs.as_slice()[i];
        let is_call = match &e.kind {
            // A path's row is that of the function it names.
            ExprKind::Call { .. } | ExprKind::MethodCall { .. } | ExprKind::Path(_) => true,
            _ => false,
        };
        if !is_call { continue; }
        if let Option::Some(at) = by_span.get(&(((e.span.lo as u64) << 32u64) | (e.span.hi as u64))) {
            let _ = out.insert(Id::from_raw(u32::truncate(i)), rows[*at].2.clone_row());
        }
    }
    out
}

/// Gives each call of `ast` the row `rows` has for its span, and no other.
pub fn ws_apply_call_rows(rows: &WsUnitRows, ast: &AstArena, table: &mut TypeTable) with Alloc {
    table.call_rows = ws_rows_by_call(&rows.calls, ast);
    table.assoc_call_rows = ws_rows_by_call(&rows.assoc, ast);
    for i in 0usize..rows.assoc_names.len() {
        table.assoc_names.push(rows.assoc_names[i].clone());
    }
    for i in 0usize..rows.shared_effects.len() {
        table.shared_effects.push(rows.shared_effects[i].clone());
    }
    if rows.absorbed.len() == 0usize {
        return;
    }
    let mut by_span: HashMap<u64, usize> = HashMap::new();
    for i in 0usize..rows.absorbed.len() {
        let _ = by_span.insert(((rows.absorbed[i].0 as u64) << 32u64) | (rows.absorbed[i].1 as u64), i);
    }
    for i in 0usize..ast.exprs.len() {
        let e = &ast.exprs.as_slice()[i];
        let ExprKind::Closure { .. } = &e.kind else { continue; };
        if let Option::Some(at) = by_span.get(&(((e.span.lo as u64) << 32u64) | (e.span.hi as u64))) {
            let mut names: Vec<String> = Vec::new();
            for k in 0usize..rows.absorbed[*at].2.len() {
                names.push(rows.absorbed[*at].2[k].clone());
            }
            let _ = table.absorbed.insert(Id::from_raw(u32::truncate(i)), names);
        }
    }
}

/// Checks the crates of `ws`. With `unit_only` the phases after the borrow check, which report
/// nothing about ownership, are left out. With `certify` the verdict may certify the workspace, so
/// a crate other than `lang` and `std` may call nothing whose effects are unknown.
fn ws_check_loaded(
    ws: LoadedWorkspace,
    manifest_path: &str,
    collector: &mut DiagCollector,
    t_all0: u64,
    unit_only: bool,
    certify: bool,
) -> (String, u8) with Alloc + World + div {
    let ws_xref = validate_workspace_cross_refs(&ws);
    let crate_items = ws_build_crate_item_index(&ws);

    let mut ext_type_env = WorkspaceTypeEnv::new();
    // Variant and associated item names of every crate checked so far (and the current one).
    let mut name_index = NameIndex::new();
    let mut ext_own_map = ExternOwnershipMap::new();
    let mut ext_open_map = ExternOpenMap::new();
    let (ws_lang_map, ws_lang_pairs) = ws_collect_workspace_lang_items(
        &ws,
        &mut ext_type_env,
        &mut ext_own_map,
    );
    let crate_reexports = ws_collect_reexport_aliases(&ws);
    let renames = ws_workspace_renames(&ws);
    let crate_order = ws_compute_crate_topo_order(&ws);
    let mut crate_assocs: Vec<Vec<WsExternAssoc>> = Vec::with_capacity(ws.crates.len());
    for _ in 0usize..ws.crates.len() {
        crate_assocs.push(Vec::new());
    }
    let mut owner_assocs: HashMap<DefId, Vec<(String, DefKind, DefId)>> = HashMap::new();

    let mut total_resolve_us: u64 = 0u64;
    let mut total_types_us: u64 = 0u64;
    let mut total_loans_us: u64 = 0u64;
    let mut total_borrow_us: u64 = 0u64;
    let mut total_hir_us: u64 = 0u64;
    let mut total_check8_us: u64 = 0u64;

    let mut total_resolve_errs: usize = 0usize;
    let mut total_type_errs: usize = 0usize;
    let mut total_loan_errs: usize = 0usize;
    let mut total_borrow_errs: usize = 0usize;
    let mut total_check8_errs: usize = 0usize;
    let mut total_leaves: usize = 0usize;

    let mut crate_lines: Vec<String> = Vec::with_capacity(ws.crates.len());
    let c8_cfg = Check8Config::standard();

    if ws.total_lex_errors > 0usize {
        collector.bump_bucket("lex", "lex-error", ws.total_lex_errors);
    }
    if ws.total_parse_errors > 0usize {
        collector.bump_bucket("parse", "parse-error", ws.total_parse_errors);
    }
    if let Option::Some(msg) = workspace_syntax_error(&ws) {
        collector.push_sample("parse", ws.crates[ws.root_crate_idx].name.as_str(), manifest_path, 0u32, "syntax-error", msg.as_str());
    }

    let assoc_effects = ws_workspace_assoc_effects(&ws);
    for ord_i in 0usize..crate_order.len() {
        let cidx = crate_order[ord_i];
        let krate = &ws.crates[cidx];
        // `std` comes before every crate that uses it.
        if krate.name.as_str() == "std" {
            ext_type_env.std_crate = Option::Some(krate.crate_id);
        }
        let mut c_resolve_us: u64 = 0u64;
        let mut c_types_us: u64 = 0u64;
        let mut c_loans_us: u64 = 0u64;
        let mut c_borrow_us: u64 = 0u64;
        let mut c_hir_us: u64 = 0u64;
        let mut c_check8_us: u64 = 0u64;

        let mut c_resolve_errs: usize = 0usize;
        let mut c_type_errs: usize = 0usize;
        let mut c_loan_errs: usize = 0usize;
        let mut c_borrow_errs: usize = 0usize;
        let mut c_check8_errs: usize = 0usize;
        let mut c_leaves: usize = 0usize;

        ws_bridge_reexports(
            cidx,
            &crate_reexports[cidx],
            &mut ext_type_env,
            &mut ext_own_map,
            &mut ext_open_map,
            &owner_assocs,
            &mut crate_assocs,
        );
        let mut crate_open_tracked = ws_prescan_crate_open_and_mods(
            &ws,
            cidx,
            &mut ext_type_env,
            &mut ext_own_map,
            &mut ext_open_map,
        );
        ws_prescan_crate_type_aliases(&ws, cidx, &ws_lang_map, &mut ext_type_env);

        if krate.files.len() > 0usize {
            let nf = krate.files.len();
            {
                let mut indexer = TypeChecker::new();
                for fi in 0usize..nf {
                    indexer.register_source(krate.files[fi].file_id, krate.files[fi].source.clone());
                }
                indexer.swap_name_index(&mut name_index);
                indexer.index_names(&krate.arena);
                indexer.swap_name_index(&mut name_index);
            }
            let mut ast_files: Vec<AstFile> = Vec::with_capacity(nf);
            let mut file_id_to_idx: HashMap<u32, usize> = HashMap::with_capacity(nf * 2usize);
            let mut line_starts: Vec<Vec<u32>> = Vec::with_capacity(nf);
            for fi in 0usize..nf {
                ast_files.push(ws_clone_ast_file(&krate.files[fi].ast));
                let _ = file_id_to_idx.insert(krate.files[fi].file_id.index(), fi);
                line_starts.push(Vec::<u32>::new());
            }

            let explicit_cnt = ws_count_explicit_root_files(krate);
            let t_res0 = ws_now_ns();
            let (mut prelude_tab, tactic_scope) = ws_build_prelude_with_lang(&ws_lang_map);
            let (self_mod_bindings, dup_leaf_by_parent) = if explicit_cnt < nf {
                ws_register_self_crate_mod_prelude(&ws, cidx, &mut prelude_tab)
            } else {
                (Vec::new(), HashMap::new())
            };
            let self_aname_str = if krate.aliases.len() > 0usize {
                krate.aliases[0usize].clone()
            } else {
                krate.name.clone()
            };
            let mut resolver = Resolver::new(krate.crate_id, prelude_tab, tactic_scope);
            ws_populate_resolver_from_ws(&mut resolver, &ws, &crate_items, cidx);
            if self_mod_bindings.len() > 0usize {
                let sp_mod = Span { file: FileId::from_raw(0u32), lo: 0u32, hi: 0u32 };
                for bi in 0usize..self_mod_bindings.len() {
                    let b = &self_mod_bindings[bi];
                    let entry = ScopeEntry {
                        res: Resolution::Def(DefKind::Mod, b.2),
                        vis: VisScope::Pub,
                        origin: BindingOrigin::LocalDecl,
                        span: sp_mod,
                    };
                    resolver.register_extern_binding_ns(
                        self_aname_str.as_str(),
                        b.0.as_str(),
                        Namespace::Type,
                        b.1.as_str(),
                        entry,
                    );
                }
            }
            ws_register_all_extern_assocs(&mut resolver, &crate_assocs);
            for fi in 0usize..nf {
                resolver.register_source(krate.files[fi].file_id, krate.files[fi].source.clone());
            }
            c_resolve_us += ws_now_ns().saturating_sub(t_res0) / 1000u64;

            let group_order = ws_compute_group_topo_order(krate, explicit_cnt);
            ext_type_env.pending_supers = Vec::new();
            let mut next_synth_def: u32 = WS_SYNTH_DEF_BASE;

            for gi in 0usize..group_order.len() {
                let (group_lo, group_hi) = group_order[gi];
                let group_slice = ast_files.as_slice().sub_slice(group_lo, group_hi);

                // Point any duplicate sibling leaf module names (e.g. `front::hir` vs `query::hir`)
                // at the current file's own sibling directory before resolving this file group.
                let grp_parent = ws_mod_path_parent(krate.files[group_lo].mod_path_str.as_str());
                if !grp_parent.is_empty() {
                    if let Option::Some(dlist) = dup_leaf_by_parent.get(&grp_parent) {
                        let sp_mod = Span { file: FileId::from_raw(0u32), lo: 0u32, hi: 0u32 };
                        for di in 0usize..dlist.len() {
                            let entry = ScopeEntry {
                                res: Resolution::Def(DefKind::Mod, dlist[di].1),
                                vis: VisScope::Pub,
                                origin: BindingOrigin::LocalDecl,
                                span: sp_mod,
                            };
                            resolver.register_extern_binding_ns(
                                self_aname_str.as_str(),
                                grp_parent.as_str(),
                                Namespace::Type,
                                dlist[di].0.as_str(),
                                entry,
                            );
                        }
                    }
                }

                resolver.set_root_mod_path(krate.files[group_lo].mod_path_str.as_str());

                // 1. Resolve
                let tr0 = ws_now_ns();
                let mut res_map = handle {
                    resolver.resolve_crate(group_slice, &krate.arena)
                } with {
                    Diag::report(d) => {
                        if d.severity == DiagSeverity::Error {
                            c_resolve_errs += 1usize;
                            collector.bump_bucket("resolve", d.code.as_str(), 1usize);
                            if unit_only && krate.name.as_str() == "unit" {
                                let (_, line) = ws_resolve_diag_loc(
                                    "resolve",
                                    d.span,
                                    krate,
                                    &file_id_to_idx,
                                    &line_starts,
                                    group_lo,
                                );
                                collector.unit_errors.push(WsUnitError {
                                    code: d.code.clone(),
                                    msg: d.message.clone(),
                                    line,
                                    at: ws_diag_offset(&d),
                                    phase: String::from_str("resolve"),
                                });
                            }
                            if collector.wants_sample("resolve", krate.name.as_str(), d.code.as_str()) {
                                let (fi, line) = ws_resolve_diag_loc(
                                    "resolve",
                                    d.span,
                                    krate,
                                    &file_id_to_idx,
                                    &line_starts,
                                    group_lo,
                                );
                                collector.push_sample(
                                    "resolve",
                                    krate.name.as_str(),
                                    krate.files[fi].path.as_str(),
                                    line,
                                    d.code.as_str(),
                                    d.message.as_str(),
                                );
                            }
                        }
                        resume
                    }
                };
                ws_seed_lang_items_with_ws(&mut res_map, &ws_lang_pairs);
                c_resolve_us += ws_now_ns().saturating_sub(tr0) / 1000u64;

                // 2. Type Check (with O(1) shared `WorkspaceTypeEnv` + pre-computed local->canonical DefId bridge)
                let tt0 = ws_now_ns();
                let def_remap = ws_build_group_def_remap(
                    &ws,
                    cidx,
                    krate,
                    group_lo,
                    &res_map,
                    &mut next_synth_def,
                );
                let mut tc = TypeChecker::new();
                tc.assoc_rows = ws_copy_assoc_effects(&assoc_effects, &renames);
                if krate.name.as_str() != "std" && krate.name.as_str() != "lang" {
                    tc.orphan_home = Option::Some(krate.crate_id);
                }
                for di_i in 0usize..res_map.defs.len() {
                    let ldef = res_map.defs[di_i].id;
                    if let Option::Some(mapped) = def_remap.get(&ldef) {
                        let canon = ext_type_env.canonical_def(*mapped);
                        tc.register_local_def_alias(ldef, canon);
                    }
                }
                for sfi in group_lo..group_hi {
                    tc.register_source(krate.files[sfi].file_id, krate.files[sfi].source.clone());
                }
                tc.swap_name_index(&mut name_index);
                tc.in_library = krate.name.as_str() == "std" || krate.name.as_str() == "lang";
                tc.final_group = gi + 1usize == group_order.len();
                if !tc.in_library { tc.orphan_home = Option::Some(krate.crate_id); }
                let mut types = handle {
                    tc.check_crate_with_env(group_slice, &krate.arena, &res_map, &ext_type_env)
                } with {
                    Diag::report(d) => {
                        // What an `impl` must restate to be proven does not refuse an unproven build.
                        let proof_only = d.code.as_str() == "trait-ensures" || d.code.as_str() == "trait-requires";
                        if d.severity == DiagSeverity::Error {
                            if !proof_only {
                                c_type_errs += 1usize;
                                collector.bump_bucket("types", d.code.as_str(), 1usize);
                            }
                            if unit_only && krate.name.as_str() == "unit" {
                                let (_, line) = ws_resolve_diag_loc(
                                    "types",
                                    d.span,
                                    krate,
                                    &file_id_to_idx,
                                    &line_starts,
                                    group_lo,
                                );
                                collector.unit_errors.push(WsUnitError {
                                    code: d.code.clone(),
                                    msg: d.message.clone(),
                                    line,
                                    at: ws_diag_offset(&d),
                                    phase: String::from_str("types"),
                                });
                            }
                            if !proof_only && collector.wants_sample("types", krate.name.as_str(), d.code.as_str()) {
                                let (fi, line) = ws_resolve_diag_loc(
                                    "types",
                                    d.span,
                                    krate,
                                    &file_id_to_idx,
                                    &line_starts,
                                    group_lo,
                                );
                                collector.push_sample(
                                    "types",
                                    krate.name.as_str(),
                                    krate.files[fi].path.as_str(),
                                    line,
                                    d.code.as_str(),
                                    d.message.as_str(),
                                );
                            }
                        }
                        resume
                    }
                };
                tc.swap_name_index(&mut name_index);
                c_types_us += ws_now_ns().saturating_sub(tt0) / 1000u64;
                ws_note_workspace_effects(&ws, &assoc_effects, &mut types);
                if unit_only && krate.name.as_str() == "unit" {
                    types.call_rows.for_each(|eid, row| {
                        if let Option::Some(e) = krate.arena.exprs.get(*eid) {
                            collector.unit_rows.calls.push((e.span.lo, e.span.hi, row.clone_row()));
                        }
                    });
                    types.assoc_call_rows.for_each(|eid, row| {
                        if let Option::Some(e) = krate.arena.exprs.get(*eid) {
                            collector.unit_rows.assoc.push((e.span.lo, e.span.hi, row.clone_row()));
                        }
                    });
                    for i in 0usize..types.assoc_names.len() {
                        collector.unit_rows.assoc_names.push(types.assoc_names[i].clone());
                    }
                    for i in 0usize..types.shared_effects.len() {
                        collector.unit_rows.shared_effects.push(types.shared_effects[i].clone());
                    }
                    types.absorbed.for_each(|eid, names| {
                        if let Option::Some(e) = krate.arena.exprs.get(*eid) {
                            let mut own: Vec<String> = Vec::new();
                            for k in 0usize..names.len() {
                                own.push(names[k].clone());
                            }
                            collector.unit_rows.absorbed.push((e.span.lo, e.span.hi, own));
                        }
                    });
                }

                // 3. Loans (with O(1) shared `ExternOwnershipMap`)
                let tl0 = ws_now_ns();
                let mut ls = LoanSolver::new(LoanMode::InferredLoanSet);
                let loans = handle {
                    ls.solve_crate_with_extern(group_slice, &krate.arena, &res_map, &types, &ext_own_map)
                } with {
                    Diag::report(d) => {
                        if d.severity == DiagSeverity::Error {
                            c_loan_errs += 1usize;
                            collector.bump_bucket("loans", d.code.as_str(), 1usize);
                            if unit_only && krate.name.as_str() == "unit" {
                                let (_, line) = ws_resolve_diag_loc(
                                    "loans",
                                    d.span,
                                    krate,
                                    &file_id_to_idx,
                                    &line_starts,
                                    group_lo,
                                );
                                collector.unit_errors.push(WsUnitError {
                                    code: d.code.clone(),
                                    msg: d.message.clone(),
                                    line,
                                    at: ws_diag_offset(&d),
                                    phase: String::from_str("loans"),
                                });
                            }
                            if collector.wants_sample("loans", krate.name.as_str(), d.code.as_str()) {
                                let (fi, line) = ws_resolve_diag_loc(
                                    "loans",
                                    d.span,
                                    krate,
                                    &file_id_to_idx,
                                    &line_starts,
                                    group_lo,
                                );
                                collector.push_sample(
                                    "loans",
                                    krate.name.as_str(),
                                    krate.files[fi].path.as_str(),
                                    line,
                                    d.code.as_str(),
                                    d.message.as_str(),
                                );
                            }
                        }
                        resume
                    }
                };
                c_loans_us += ws_now_ns().saturating_sub(tl0) / 1000u64;

                // 4. Borrow Check (with O(1) shared `ExternOwnershipMap`)
                let tb0 = ws_now_ns();
                let mut bc: BorrowChecker = BorrowChecker::new();
                let _brep = handle {
                    bc.check_crate_with_extern(
                        group_slice,
                        &krate.arena,
                        &res_map,
                        &types,
                        &loans,
                        &ext_own_map,
                    )
                } with {
                    Diag::report(d) => {
                        if d.severity == DiagSeverity::Error {
                            c_borrow_errs += 1usize;
                            collector.bump_bucket("borrow", d.code.as_str(), 1usize);
                            if unit_only && krate.name.as_str() == "unit" {
                                let (_, line) = ws_resolve_diag_loc(
                                    "borrow",
                                    d.span,
                                    krate,
                                    &file_id_to_idx,
                                    &line_starts,
                                    group_lo,
                                );
                                collector.unit_errors.push(WsUnitError {
                                    code: d.code.clone(),
                                    msg: d.message.clone(),
                                    line,
                                    at: ws_diag_offset(&d),
                                    phase: String::from_str("borrow"),
                                });
                            }
                            if collector.wants_sample("borrow", krate.name.as_str(), d.code.as_str()) {
                                let (fi, line) = ws_resolve_diag_loc(
                                    "borrow",
                                    d.span,
                                    krate,
                                    &file_id_to_idx,
                                    &line_starts,
                                    group_lo,
                                );
                                collector.push_sample(
                                    "borrow",
                                    krate.name.as_str(),
                                    krate.files[fi].path.as_str(),
                                    line,
                                    d.code.as_str(),
                                    d.message.as_str(),
                                );
                            }
                        }
                        resume
                    }
                };
                c_borrow_us += ws_now_ns().saturating_sub(tb0) / 1000u64;

                // 5. Per-file HIR lowering (with O(1) `ExternOpenMap`) + Check8
                let hir_hi = if unit_only { group_lo } else { group_hi };
                for fi in group_lo..hir_hi {
                    let one_slice = ast_files.as_slice().sub_slice(fi, fi + 1usize);
                    let lf_bytes = krate.files[fi].source.as_bytes();
                    let lf_digest = Digest::ZERO;

                    let th0 = ws_now_ns();
                    let mut hir = lower_crate_to_hir_with_extern(
                        krate.name.clone(),
                        lf_digest,
                        lf_bytes,
                        one_slice,
                        &krate.arena,
                        &res_map,
                        &types,
                        &ext_open_map,
                    );
                    hir.certifying = certify && krate.name.as_str() != "std" && krate.name.as_str() != "lang";
                    // A call whose effects are not known makes the proof `unproved`, after any other
                    // refusal.
                    hir.defer_unknown = certify;
                    if hir.certifying && cidx != ws.root_crate_idx && hir.unknown_callees.len() > 0usize {
                        collector.unknown_deps = true;
                    }
                    c_hir_us += ws_now_ns().saturating_sub(th0) / 1000u64;

                    let tc80 = ws_now_ns();
                    let c8_rep = handle {
                        handle {
                            run_check8(&mut hir, &c8_cfg)
                        } with {
                            Steps::tick(_n) => { resume }
                        }
                    } with {
                        Diag::report(d) => {
                            if d.severity == DiagSeverity::Error {
                                c_check8_errs += 1usize;
                                collector.bump_bucket("check8", d.code.as_str(), 1usize);
                                if collector.wants_sample("check8", krate.name.as_str(), d.code.as_str()) {
                                    let (dfi, line) = ws_resolve_diag_loc(
                                        "check8",
                                        d.span,
                                        krate,
                                        &file_id_to_idx,
                                        &line_starts,
                                        fi,
                                    );
                                    collector.push_sample(
                                        "check8",
                                        krate.name.as_str(),
                                        krate.files[dfi].path.as_str(),
                                        line,
                                        d.code.as_str(),
                                        d.message.as_str(),
                                    );
                                }
                            }
                            resume
                        }
                    };
                    c_leaves += c8_rep.leaves.entries.len();
                    c_check8_us += ws_now_ns().saturating_sub(tc80) / 1000u64;
                }

                // 6. Record group results into O(1) cross-crate / cross-file tables under
                //    collision-free canonical `ws.exports` `DefId`s (reusing `def_remap` from Step 2).
                ws_record_group_into_type_env(&mut ext_type_env, &res_map, &types, &def_remap);
                ws_record_group_into_own_map(
                    &mut ext_own_map,
                    group_slice,
                    &krate.arena,
                    &res_map,
                    &types,
                    &loans,
                    &def_remap,
                );
                ws_record_group_assocs(
                    cidx,
                    &res_map,
                    &types,
                    &def_remap,
                    &mut resolver,
                    &mut ext_open_map,
                    &mut crate_open_tracked,
                    &mut crate_assocs,
                    &mut owner_assocs,
                );
            }
        }

        ws_finish_crate_open_scope(&mut ext_open_map, &crate_open_tracked);
        ws_bridge_reexports(
            cidx,
            &crate_reexports[cidx],
            &mut ext_type_env,
            &mut ext_own_map,
            &mut ext_open_map,
            &owner_assocs,
            &mut crate_assocs,
        );

        total_resolve_us += c_resolve_us;
        total_types_us += c_types_us;
        total_loans_us += c_loans_us;
        total_borrow_us += c_borrow_us;
        total_hir_us += c_hir_us;
        total_check8_us += c_check8_us;

        total_resolve_errs += c_resolve_errs;
        total_type_errs += c_type_errs;
        total_loan_errs += c_loan_errs;
        total_borrow_errs += c_borrow_errs;
        total_check8_errs += c_check8_errs;
        total_leaves += c_leaves;

        crate_lines.push(ws_fmt_crate_line(
            krate.name.as_str(),
            krate.files.len(),
            krate.total_lines,
            c_resolve_us,
            c_types_us,
            c_loans_us,
            c_borrow_us,
            c_hir_us,
            c_check8_us,
            c_resolve_errs,
            c_type_errs,
            c_loan_errs,
            c_borrow_errs,
            c_check8_errs,
            c_leaves,
        ));
    }

    let total_us = ws_now_ns().saturating_sub(t_all0) / 1000u64;
    let ws_use_unres = ws_xref.use_imports_unresolved;
    let ws_pipe_miss = ws_xref.pipeline_passes_missing.len();
    let ws_tac_miss = ws_xref.tactics_crates_missing.len()
        + (if ws_xref.default_tactic_ok { 0usize } else { 1usize });

    if ws_use_unres > 0usize {
        collector.bump_bucket("xref", "use-unresolved", ws_use_unres);
    }
    if ws_pipe_miss > 0usize {
        collector.bump_bucket("xref", "pipeline-pass-missing", ws_pipe_miss);
    }
    if ws_tac_miss > 0usize {
        collector.bump_bucket("xref", "tactic-missing", ws_tac_miss);
    }

    let all_clean = ws.total_lex_errors == 0usize
        && ws.total_parse_errors == 0usize
        && ws_use_unres == 0usize
        && ws_pipe_miss == 0usize
        && ws_tac_miss == 0usize
        && total_resolve_errs == 0usize
        && total_type_errs == 0usize
        && total_loan_errs == 0usize
        && total_borrow_errs == 0usize
        && total_check8_errs == 0usize;

    let (status, verdict): (u8, &str) = if all_clean {
        (0u8, "unverified")
    } else if ws.total_lex_errors > 0usize || ws.total_parse_errors > 0usize {
        (1u8, "parse_err")
    } else {
        (2u8, "check_err")
    };

    let mut out = String::new();
    for i in 0usize..crate_lines.len() {
        out.push_str(crate_lines[i].as_str());
        out.push('\n');
    }
    let max_xref_d = if ws_xref.diagnostics.len() < 20usize { ws_xref.diagnostics.len() } else { 20usize };
    for i in 0usize..max_xref_d {
        out.push_str("WS_XREF ");
        out.push_str(ws_xref.diagnostics[i].as_str());
        out.push('\n');
    }
    collector.append_hist_and_samples(&mut out);
    ws_append_summary_line(
        &mut out,
        manifest_path,
        verdict,
        ws.crates.len(),
        ws.total_files,
        ws.total_lines as u64,
        total_us,
        ws.load_us,
        total_resolve_us,
        total_types_us,
        total_loans_us,
        total_borrow_us,
        total_hir_us,
        total_check8_us,
        ws.total_lex_errors,
        ws.total_parse_errors,
        ws_use_unres,
        ws_pipe_miss,
        ws_tac_miss,
        total_resolve_errs,
        total_type_errs,
        total_loan_errs,
        total_borrow_errs,
        total_check8_errs,
        total_leaves,
    );
    // Nothing wrong but calls whose effects are not known: the proof is refused, not the check.
    let status = if certify && status == 0u8 && collector.unknown_deps { 5u8 } else { status };
    (out, status)
}
