//! The checker's resolution of the paths a workspace writes, for the back ends: `MonoProgram`
//! answers a written path from this table, so a binary calls what the checker verified.

use crate::a64_mono::Checked;
use crate::mono_text::checked_key;
use crate::workspace::{LoadedWorkspace, load_workspace, path_basename};
use crate::ws_check::{
    ws_bind_dup_leaves, ws_build_crate_item_index, ws_clone_ast_file,
    ws_collect_reexport_aliases, ws_count_explicit_root_files, ws_export_def, ws_new_crate_resolver,
    ws_workspace_prelude,
};
use compiler::front::resolve::{DefId, DefKind, ModId, Namespace, Resolution, ResolveMap, Resolver};
use compiler::front::parse::{AstArena, AstFile, Item, ItemKind};
use door::types::Diagnostic;
use ir::pass::Diag;
use lang::option::Option;
use lang::result::Result;
use std::alloc::alloc::Alloc;
use std::alloc::arena::IdRange;
use std::alloc::hashmap::HashMap;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use lang::world::World;

/// The canonical crate name `MonoProgram` prefixes module paths with.
fn crate_canon(ws: &LoadedWorkspace, ci: usize) -> String with Alloc {
    let dir = path_basename(ws.crates[ci].root_dir.as_str());
    if !dir.is_empty() && dir.as_str() != "." && dir.as_str() != "/" {
        dir
    } else {
        ws.crates[ci].name.clone()
    }
}

fn join_mod(a: &str, b: &str) -> String with Alloc {
    let mut s = String::from_str(a);
    if !a.is_empty() && !b.is_empty() {
        s.push_str("::");
    }
    s.push_str(b);
    s
}


// ---- The paths a source file writes -----------------------------------------------------------------

fn ident_start(c: u8) -> bool {
    (c >= b'a' && c <= b'z') || (c >= b'A' && c <= b'Z') || c == b'_'
}

fn ident_cont(c: u8) -> bool {
    ident_start(c) || (c >= b'0' && c <= b'9')
}

fn byte_at(bs: &[u8], i: usize) -> u8 {
    if i < bs.len() { bs[i] } else { 0u8 }
}

/// The first byte at or after `i` that is neither blank nor in a line comment.
fn skip_blank(bs: &[u8], mut i: usize) -> usize with div {
    while i < bs.len() {
        let c = bs[i];
        if c == b' ' || c == b'\n' || c == b'\t' || c == b'\r' {
            i += 1usize;
        } else if c == b'/' && byte_at(bs, i + 1usize) == b'/' {
            while i < bs.len() && bs[i] != b'\n' {
                i += 1usize;
            }
        } else {
            break;
        }
    }
    i
}

/// The index after the `>` closing the `<` at `i`.
fn skip_angles(bs: &[u8], mut i: usize) -> usize with div {
    let mut depth: usize = 0usize;
    while i < bs.len() {
        let c = bs[i];
        if (c == b'-' || c == b'=') && byte_at(bs, i + 1usize) == b'>' {
            i += 2usize;
            continue;
        }
        if c == b'<' {
            depth += 1usize;
        } else if c == b'>' && depth > 0usize {
            depth -= 1usize;
            if depth == 0usize {
                return i + 1usize;
            }
        }
        i += 1usize;
    }
    i
}

/// Reads the identifier at `i` (which may be raw, `r#x`) and returns its end.
fn read_ident(src: &str, i: usize, out: &mut String) -> usize with Alloc + div {
    let bs = src.as_bytes();
    let mut lo = i;
    if byte_at(bs, i) == b'r' && byte_at(bs, i + 1usize) == b'#' && ident_start(byte_at(bs, i + 2usize)) {
        lo = i + 2usize;
    }
    let mut j = lo;
    while ident_cont(byte_at(bs, j)) {
        j += 1usize;
    }
    if let Option::Some(s) = src.get(lo, j) {
        out.push_str(s);
    }
    j
}

/// Every identifier path written in `src` and each of its prefixes, once. It reads the text, not the
/// syntax, so it finds more than the paths; an extra entry costs a lookup.
fn written_paths(src: &str) -> Vec<Vec<String>> with Alloc + div {
    let bs = src.as_bytes();
    let mut out: Vec<Vec<String>> = Vec::new();
    let mut seen: HashMap<String, bool> = HashMap::with_capacity(1024usize);
    let none = String::new();
    let mut i: usize = 0usize;
    while i < bs.len() {
        if !ident_cont(bs[i]) {
            i += 1usize;
            continue;
        }
        if !ident_start(bs[i]) {
            while ident_cont(byte_at(bs, i)) {
                i += 1usize;
            }
            continue;
        }
        let mut segs: Vec<String> = Vec::new();
        let mut name = String::new();
        let next = read_ident(src, i, &mut name);
        segs.push(name);
        let mut k = next;
        loop {
            let key = checked_key(none.as_str(), &segs);
            if !seen.contains_key(&key) {
                let _ = seen.insert(key, true);
                let mut copy: Vec<String> = Vec::with_capacity(segs.len());
                for s in 0usize..segs.len() {
                    copy.push(segs[s].clone());
                }
                out.push(copy);
            }
            k = skip_blank(bs, k);
            if byte_at(bs, k) != b':' || byte_at(bs, k + 1usize) != b':' {
                break;
            }
            k = skip_blank(bs, k + 2usize);
            if byte_at(bs, k) == b'<' {
                k = skip_blank(bs, skip_angles(bs, k));
                if byte_at(bs, k) != b':' || byte_at(bs, k + 1usize) != b':' {
                    break;
                }
                k = skip_blank(bs, k + 2usize);
            }
            if !ident_start(byte_at(bs, k)) {
                break;
            }
            let mut seg = String::new();
            k = read_ident(src, k, &mut seg);
            segs.push(seg);
        }
        i = next;
    }
    out
}

// ---- The checker's answers --------------------------------------------------------------------------

/// The exported items of the workspace and what each re-export stands for.
struct Exports {
    by_def: HashMap<DefId, usize>,
    reexports: HashMap<DefId, DefId>,
}

fn is_item_kind(k: DefKind) -> bool {
    match k {
        DefKind::Struct | DefKind::Enum | DefKind::TypeAlias | DefKind::Trait | DefKind::Effect
        | DefKind::EffectAlias | DefKind::Fn | DefKind::AsmFn | DefKind::Law | DefKind::Const => true,
        _ => false,
    }
}

/// Marks the definitions of the items in `items` and their inline modules: an associated item also
/// has a module and a name, but is not what that name means in the module.
fn mark_module_items(
    arena: &AstArena,
    map: &ResolveMap,
    items: IdRange<Item>,
    out: &mut HashMap<DefId, bool>,
) with Alloc + div {
    for i in 0u32..items.len() {
        let iid = items.at(i);
        if let Option::Some(d) = map.def_for_item(iid) {
            let _ = out.insert(d, true);
        }
        let Option::Some(it) = arena.items.get(iid) else { continue; };
        if let ItemKind::Mod(m) = &it.kind {
            if let Option::Some(body) = &m.inline_body {
                mark_module_items(arena, map, body.items, out);
            }
        }
    }
}

/// The `(module, name)` of the module-level item `res` names, in `MonoProgram`'s terms.
fn item_of(
    ws: &LoadedWorkspace,
    ex: &Exports,
    map: &ResolveMap,
    local: &HashMap<DefId, usize>,
    module_level: &HashMap<DefId, bool>,
    mod_paths: &Vec<String>,
    res: Resolution,
) -> Option<(String, String)> with Alloc + div {
    let Resolution::Def(kind, did) = res else { return Option::None; };
    if !is_item_kind(kind) {
        return Option::None;
    }
    if let Option::Some(di) = local.get(&did) {
        if !module_level.contains_key(&did) {
            return Option::None;
        }
        let d = &map.defs[*di];
        let m = d.def_mod.index() as usize;
        if m >= mod_paths.len() {
            return Option::None;
        }
        return Option::Some((mod_paths[m].clone(), d.name.clone()));
    }
    let mut cur = did;
    for _ in 0usize..8usize {
        let Option::Some(next) = ex.reexports.get(&cur) else { break; };
        cur = *next;
    }
    let Option::Some(i) = ex.by_def.get(&cur) else { return Option::None; };
    let item = &ws.exports.items[*i];
    for ci in 0usize..ws.crates.len() {
        if ws.crates[ci].crate_id == item.def_id.krate {
            let canon = crate_canon(ws, ci);
            return Option::Some((join_mod(canon.as_str(), item.mod_path.as_str()), item.name.clone()));
        }
    }
    Option::None
}

/// Resolves every path written in each module of the group `map` was built from.
fn record_group(
    ws: &LoadedWorkspace,
    ci: usize,
    ex: &Exports,
    resolver: &mut Resolver,
    map: &ResolveMap,
    written: &Vec<Vec<Vec<String>>>,
    out: &mut HashMap<String, (String, String)>,
) with Alloc + div {
    let krate = &ws.crates[ci];
    let canon = crate_canon(ws, ci);
    let n = map.mod_tree.nodes.len();
    let mut mod_paths: Vec<String> = Vec::with_capacity(n);
    let mut mod_files: Vec<usize> = Vec::with_capacity(n);
    for m in 0usize..n {
        let node = &map.mod_tree.nodes[m];
        let mut path = String::new();
        let mut file = krate.files.len();
        if node.is_inline {
            if let Option::Some(p) = node.parent {
                let pi = p.index() as usize;
                if pi < mod_paths.len() {
                    path = join_mod(mod_paths[pi].as_str(), node.name.as_str());
                    file = mod_files[pi];
                }
            }
        } else {
            for fi in 0usize..krate.files.len() {
                if krate.files[fi].file_id == node.file {
                    path = join_mod(canon.as_str(), krate.files[fi].mod_path_str.as_str());
                    file = fi;
                    break;
                }
            }
        }
        mod_paths.push(path);
        mod_files.push(file);
    }
    let mut local: HashMap<DefId, usize> = HashMap::with_capacity(map.defs.len() * 2usize + 8usize);
    for di in 0usize..map.defs.len() {
        let _ = local.insert(map.defs[di].id, di);
    }
    let mut module_level: HashMap<DefId, bool> = HashMap::with_capacity(map.defs.len() * 2usize + 8usize);
    for m in 0usize..n {
        if !map.mod_tree.nodes[m].is_inline && mod_files[m] < krate.files.len() {
            mark_module_items(&krate.arena, map, krate.files[mod_files[m]].ast.items, &mut module_level);
        }
    }
    for m in 0usize..n {
        let file = mod_files[m];
        if file >= written.len() {
            continue;
        }
        let mod_id = map.mod_tree.nodes[m].id;
        for p in 0usize..written[file].len() {
            let segs = &written[file][p];
            let key = checked_key(mod_paths[m].as_str(), segs);
            if out.contains_key(&key) {
                continue;
            }
            let as_value = resolver.resolve_written(&map.mod_tree, mod_id, segs, Namespace::Value);
            let mut found = item_of(ws, ex, map, &local, &module_level, &mod_paths, as_value);
            if found.is_none() {
                let as_type = resolver.resolve_written(&map.mod_tree, mod_id, segs, Namespace::Type);
                found = item_of(ws, ex, map, &local, &module_level, &mod_paths, as_type);
            }
            if let Option::Some(t) = found {
                let _ = out.insert(key, t);
            }
        }
    }
}

/// `manifest_path` loaded, with `checked_key(module, path)` to the `(module, name)` the checker resolves that path of that module
/// to, for every crate of `manifest_path`. Crates and file groups are resolved as `ws_check` does.
pub fn checker_names(manifest_path: &str) -> Result<Checked, String> with World + Alloc + div {
    let ws = load_workspace(manifest_path)?;
    let crate_items = ws_build_crate_item_index(&ws);
    let mut ex = Exports { by_def: HashMap::with_capacity(8192usize), reexports: HashMap::with_capacity(512usize) };
    for i in 0usize..ws.exports.items.len() {
        let _ = ex.by_def.insert(ws_export_def(ws.exports.items[i].def_id), i);
    }
    let per_crate = ws_collect_reexport_aliases(&ws);
    for c in 0usize..per_crate.len() {
        for r in 0usize..per_crate[c].len() {
            let _ = ex.reexports.insert(per_crate[c][r].0, per_crate[c][r].1);
        }
    }
    let mut out: HashMap<String, (String, String)> = HashMap::with_capacity(32768usize);
    for ci in 0usize..ws.crates.len() {
        let krate = &ws.crates[ci];
        let nf = krate.files.len();
        if nf == 0usize {
            continue;
        }
        let explicit = ws_count_explicit_root_files(krate);
        let (prelude_tab, tactic_scope, _) = ws_workspace_prelude(&ws);
        let (mut resolver, self_alias, dup_leaves): (Resolver, String, HashMap<String, Vec<(String, DefId)>>) = ws_new_crate_resolver(
            &ws,
            ci,
            &crate_items,
            explicit < nf,
            prelude_tab,
            tactic_scope,
        );
        let mut ast_files: Vec<AstFile> = Vec::with_capacity(nf);
        let mut written: Vec<Vec<Vec<String>>> = Vec::with_capacity(nf);
        for fi in 0usize..nf {
            ast_files.push(ws_clone_ast_file(&krate.files[fi].ast));
            resolver.register_source(krate.files[fi].file_id, krate.files[fi].source.clone());
            written.push(written_paths(krate.files[fi].source.as_str()));
        }
        let mut lo: usize = 0usize;
        while lo < nf {
            let hi = if lo == 0usize && explicit > 0usize { explicit } else { lo + 1usize };
            let group = ast_files.as_slice().sub_slice(lo, hi);
            ws_bind_dup_leaves(&mut resolver, self_alias.as_str(), &dup_leaves, krate.files[lo].mod_path_str.as_str());
            let map = handle {
                resolver.resolve_crate(group, &krate.arena)
            } with {
                Diag::report(_d) => { resume }
            };
            record_group(&ws, ci, &ex, &mut resolver, &map, &written, &mut out);
            lo = hi;
        }
    }
    Result::Ok(Checked { ws, names: out })
}
