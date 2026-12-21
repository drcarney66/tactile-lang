//! The law elaborator finds a name by its last segment, or as a built-in it models, while the
//! program is compiled as the front end's resolver reads it. `law_name_mismatch` refuses a law
//! statement, or a definition a law may read, in which the two may name different items, and
//! `law_trait_truths` gives each trait `impl` the trait the resolver gives its path.

use compiler::elab::law_scope::{LawScope, ResolvedTrait};
use compiler::front::lex::Span;
use compiler::front::parse::{
    AssertBy, AstArena, AstFile, DeclIdent, ExprKind, FnItem, GhostBy, ImplMemberKind, Item, ItemKind, LawBody,
    LawItem, StmtKind, TraitMemberKind, TypeKind,
};
use compiler::front::resolve::{CrateId, DefId, DefKind, Resolution, ResolveMap};
use compiler::front::spec_src::{decl_ident_str, machine_int, str_eq, type_path_segs};
use compiler::model::spec_ast::is_builtin_type_name;
use lang::bool::bool;
use lang::drop::Drop;
use lang::int::{u8, u32, usize};
use lang::option::Option;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::arena::{Id, IdRange};
use std::alloc::hashmap::HashMap;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;

// ---- The declarations the elaborator may bind -----------------------------------------------------

/// The declarations under each key the elaborator looks a name up by: where the first is declared
/// (file, name offset), and whether there are others. `=name` is a function or constant, `#name` a
/// type, `%name` a struct (which a call constructs), `Type::name` a method or variant.
struct Decls {
    at: HashMap<String, (u32, u32, bool)>,
}

impl Drop for Decls {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let Decls { at } = self;
        let _ = at;
    }
}

impl Decls {
    fn add(&mut self, head: &str, tail: &str, at: Span) with Alloc {
        let mut key = String::from_str(head);
        key.push_str(tail);
        let found = match self.at.get(&key) {
            Option::Some(v) => { let (f, lo, many) = *v; Option::Some((f, lo, many || f != at.file.0 || lo != at.lo)) }
            Option::None => Option::None,
        };
        let v = match found { Option::Some(v) => v, Option::None => (at.file.0, at.lo, false) };
        let _ = self.at.insert(key, v);
    }

    fn has(&self, key: &String) -> bool with Alloc {
        self.at.contains_key(key)
    }

    /// Whether every declaration under each of `keys` is the one `r` names.
    fn agree(&self, keys: &Vec<String>, r: Resolution, single: bool, res: &ResolveMap) -> bool with Alloc {
        let at: Option<(u32, u32)> = match r {
            Resolution::Def(_, id) => match res.def_info(id) {
                Option::Some(d) => Option::Some((d.span.file.0, d.span.lo)),
                Option::None => Option::None,
            },
            _ => Option::None,
        };
        // A local shadows every item of its name, in the elaborator too.
        let local = match r { Resolution::Local(_) => true, _ => false };
        for i in 0usize..keys.len() {
            let found = match self.at.get(&keys[i]) {
                Option::Some(v) => { let (f, lo, many) = *v; Option::Some((f, lo, many)) }
                Option::None => Option::None,
            };
            let Option::Some((file, lo, many)) = found else { continue; };
            if local && single { continue; }
            let same = match at { Option::Some((f, l)) => !many && f == file && l == lo, Option::None => false };
            if !same { return false; }
        }
        true
    }
}

fn name_span(name: DeclIdent, fallback: Span) -> Span {
    match name {
        DeclIdent::Ident(sp) => sp,
        DeclIdent::Splice(_) => fallback,
    }
}

/// Records what the elaborator indexes among the top-level `items` of a file.
fn collect_decls(srcs: &[String], ast: &AstArena, items: IdRange<Item>, decls: &mut Decls) with Alloc {
    for ii in 0u32..items.len() {
        let it = (&ast.items.as_slice()[(items.at(ii)).as_usize()]);
        match &it.kind {
            ItemKind::Fn(f) => {
                if f.body.is_some() || it.mods.family || it.mods.ghost_span.is_some() {
                    decls.add("=", decl_ident_str(srcs, f.name).as_str(), name_span(f.name, it.span));
                }
            }
            ItemKind::Const(c) => {
                decls.add("=", decl_ident_str(srcs, c.name).as_str(), name_span(c.name, it.span));
            }
            ItemKind::Struct(s) => {
                let name = decl_ident_str(srcs, s.name);
                decls.add("#", name.as_str(), name_span(s.name, it.span));
                decls.add("%", name.as_str(), name_span(s.name, it.span));
            }
            ItemKind::Enum(e) => {
                let name = decl_ident_str(srcs, e.name);
                decls.add("#", name.as_str(), name_span(e.name, it.span));
                let mut head = name.clone();
                head.push_str("::");
                for vi in 0usize..e.variants.len() {
                    let v = &e.variants[vi];
                    decls.add(head.as_str(), decl_ident_str(srcs, v.name).as_str(), name_span(v.name, v.span));
                }
            }
            ItemKind::TypeAlias(ta) => {
                if ta.aliased.is_some() {
                    decls.add("#", decl_ident_str(srcs, ta.name).as_str(), name_span(ta.name, it.span));
                }
            }
            ItemKind::Impl(imp) => {
                if imp.trait_ty.is_some() { continue; }
                let TypeKind::Path { path, .. } = &ast.types.as_slice()[(imp.self_ty).as_usize()].kind else { continue; };
                let segs = type_path_segs(srcs, path);
                if segs.is_empty() { continue; }
                let mut head = segs[segs.len() - 1usize].clone();
                head.push_str("::");
                for mi in 0usize..imp.members.len() {
                    let ImplMemberKind::Fn(f) = &imp.members[mi].kind else { continue; };
                    if f.body.is_some() {
                        decls.add(head.as_str(), decl_ident_str(srcs, f.name).as_str(), name_span(f.name, imp.members[mi].span));
                    }
                }
            }
            _ => {}
        }
    }
}

// ---- What the elaborator reads --------------------------------------------------------------------

/// Marks (with `v`) the bytes of `sp` in the mask of its file.
fn mark(masks: &mut Vec<Vec<u8>>, sp: Span, v: u8) {
    let f = sp.file.0 as usize;
    if f >= masks.len() { return; }
    let mut i = sp.lo as usize;
    let hi = sp.hi as usize;
    while i < hi && i < masks[f].len() decreases hi - i {
        masks[f][i] = v;
        i += 1usize;
    }
}

fn masked(masks: &Vec<Vec<u8>>, sp: Span) -> bool {
    let f = sp.file.0 as usize;
    f < masks.len() && (sp.lo as usize) < masks[f].len() && masks[f][sp.lo as usize] == 1u8
}

/// A function whose body the elaborator does not read: it models it from the compiled code.
fn skip_body(ast: &AstArena, f: &FnItem, read: bool, masks: &mut Vec<Vec<u8>>) {
    if read { return; }
    let Option::Some(b) = f.body else { return; };
    let Option::Some(blk) = ast.blocks.get(b) else { return; };
    mark(masks, blk.span, 0u8);
}

/// A proof is checked by the kernels, whatever its names bind.
fn skip_proof(ast: &AstArena, l: &LawItem, masks: &mut Vec<Vec<u8>>) {
    match &l.body {
        LawBody::None => {}
        LawBody::Block(b) => {
            let Option::Some(blk) = ast.blocks.get(*b) else { return; };
            mark(masks, blk.span, 0u8);
        }
        LawBody::ByCall(cj) => { mark(masks, cj.span, 0u8); }
    }
}

fn skip_unread(ast: &AstArena, items: IdRange<Item>, masks: &mut Vec<Vec<u8>>) {
    for ii in 0u32..items.len() {
        let it = (&ast.items.as_slice()[(items.at(ii)).as_usize()]);
        let is_ghost = it.mods.ghost_span.is_some() || it.mods.family;
        match &it.kind {
            ItemKind::Fn(f) => { skip_body(ast, f, is_ghost, masks); }
            ItemKind::Law(l) => { skip_proof(ast, l, masks); }
            ItemKind::Impl(imp) => {
                // The path of an implemented trait is `law_trait_truths`'.
                if let Option::Some(t) = imp.trait_ty { mark(masks, ast.types.as_slice()[(t).as_usize()].span, 0u8); }
                for mi in 0usize..imp.members.len() {
                    let mem = &imp.members[mi];
                    match &mem.kind {
                        ImplMemberKind::Fn(f) => { skip_body(ast, f, is_ghost || mem.mods.ghost_span.is_some(), masks); }
                        ImplMemberKind::Law(l) => { skip_proof(ast, l, masks); }
                        _ => {}
                    }
                }
            }
            ItemKind::Trait(tr) => {
                for mi in 0usize..tr.members.len() {
                    let mem = &tr.members[mi];
                    match &mem.kind {
                        TraitMemberKind::Fn(f) => { skip_body(ast, f, is_ghost || mem.mods.ghost_span.is_some(), masks); }
                        TraitMemberKind::Law(l) => { skip_proof(ast, l, masks); }
                        _ => {}
                    }
                }
            }
            // Items of an inline module are not elaborated.
            ItemKind::Mod(_) => { mark(masks, it.span, 0u8); }
            _ => {}
        }
    }
}

/// The masks of the source read by the elaborator, of the files of `files` below `resolved`.
fn read_masks(srcs: &[String], files: &[AstFile], ast: &AstArena, resolved: usize) -> Vec<Vec<u8>> with Alloc {
    let mut masks: Vec<Vec<u8>> = Vec::new();
    for f in 0usize..resolved {
        let mut m: Vec<u8> = Vec::new();
        let mut ours = false;
        for k in 0usize..files.len() { if files[k].file.0 as usize == f { ours = true; } }
        if ours && f < srcs.len() {
            for _ in 0usize..srcs[f].as_bytes().len() { m.push(0u8); }
        }
        masks.push(m);
    }
    for k in 0usize..files.len() {
        let items = files[k].items;
        for ii in 0u32..items.len() {
            mark(&mut masks, ast.items.as_slice()[(items.at(ii)).as_usize()].span, 1u8);
        }
    }
    for k in 0usize..files.len() {
        skip_unread(ast, files[k].items, &mut masks);
    }
    for i in 0usize..ast.clauses.len() {
        let Option::Some(c) = ast.clauses.get(Id::from_raw(u32::truncate(i))) else { continue; };
        if let Option::Some(cj) = &c.by_call { mark(&mut masks, cj.span, 0u8); }
    }
    for i in 0usize..ast.stmts.len() {
        let Option::Some(st) = ast.stmts.get(Id::from_raw(u32::truncate(i))) else { continue; };
        let just: Option<Span> = match &st.kind {
            StmtKind::GhostExpr { expr: _, by_just } => ghost_by_span(ast, by_just),
            StmtKind::Expr { expr: _, has_semi: _, by_just } => ghost_by_span(ast, by_just),
            StmtKind::Assert { label: _, pred: _, by_just } => match by_just {
                Option::Some(AssertBy::Call(cj)) => Option::Some(cj.span),
                Option::Some(AssertBy::Block(b)) => match ast.blocks.get(*b) {
                    Option::Some(blk) => Option::Some(blk.span),
                    Option::None => Option::None,
                },
                _ => Option::None,
            },
            _ => Option::None,
        };
        if let Option::Some(sp) = just { mark(&mut masks, sp, 0u8); }
    }
    masks
}

fn ghost_by_span(ast: &AstArena, just: &Option<GhostBy>) -> Option<Span> {
    match just {
        Option::Some(GhostBy::Call(cj)) => Option::Some(cj.span),
        Option::Some(GhostBy::Block(b)) => match ast.blocks.get(*b) {
            Option::Some(blk) => Option::Some(blk.span),
            Option::None => Option::None,
        },
        Option::None => Option::None,
    }
}

// ---- Agreement ------------------------------------------------------------------------------------

/// Whether `r` is a declaration of the program's own, not of `lang` or `std`.
fn user_decl(r: Resolution, trusted: &Vec<CrateId>) -> bool {
    let krate = match r {
        Resolution::Def(k, id) => {
            if k == DefKind::GenericTypeParam { return false; }
            id.krate
        }
        Resolution::Generated(id, _) => id.krate,
        _ => return false,
    };
    for i in 0usize..trusted.len() {
        if trusted[i] == krate { return false; }
    }
    true
}

/// Whether the elaborator reads `prev::last` as a built-in before it looks for a declaration.
fn builtin_form(prev: &str, last: &str) -> bool {
    if str_eq(prev, "Option") { return str_eq(last, "None") || str_eq(last, "Some"); }
    if str_eq(prev, "Ordering") { return str_eq(last, "Less") || str_eq(last, "Equal") || str_eq(last, "Greater"); }
    if machine_int(prev).is_some() {
        return str_eq(last, "BITS") || str_eq(last, "MAX") || str_eq(last, "MIN") || str_eq(last, "truncate") || str_eq(last, "narrow");
    }
    if str_eq(prev, "Seq") || str_eq(prev, "Vec") {
        return str_eq(last, "empty") || str_eq(last, "new") || str_eq(last, "with_capacity") || str_eq(last, "singleton")
            || str_eq(last, "cons") || str_eq(last, "from");
    }
    if str_eq(prev, "Map") || str_eq(prev, "Set") { return str_eq(last, "empty"); }
    str_eq(prev, "String") && str_eq(last, "from_str")
}

fn key1(head: &str, name: &str) -> String with Alloc {
    let mut k = String::from_str(head);
    k.push_str(name);
    k
}

fn key2(ty: &str, name: &str) -> String with Alloc {
    let mut k = String::from_str(ty);
    k.push_str("::");
    k.push_str(name);
    k
}

struct Check {
    decls: Decls,
    scope: LawScope,
    trusted: Vec<CrateId>,
}

impl Drop for Check {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let Check { decls, scope, trusted } = self;
        let _ = (decls, scope, trusted);
    }
}

impl Check {
    /// A value path: `Path` expressions, callees included.
    fn value_agrees(&self, segs: &Vec<String>, r: Resolution, res: &ResolveMap) -> bool with Alloc {
        let n = segs.len();
        if n == 0usize || str_eq(segs[0usize].as_str(), "Self") { return true; }
        let last = segs[n - 1usize].as_str();
        let mut keys: Vec<String> = Vec::new();
        if n == 1usize {
            keys.push(key1("=", last));
            keys.push(key1("%", last));
        } else {
            let prev = segs[n - 2usize].as_str();
            if builtin_form(prev, last) { return !user_decl(r, &self.trusted); }
            keys.push(key2(prev, last));
            if self.scope.last_segment_may_name(segs.as_slice()) { keys.push(key1("=", last)); }
        }
        self.decls.agree(&keys, r, n == 1usize, res)
    }

    /// The path of a struct literal: a type, or a variant.
    fn struct_agrees(&self, segs: &Vec<String>, r: Resolution, res: &ResolveMap) -> bool with Alloc {
        let n = segs.len();
        if n == 0usize || str_eq(segs[0usize].as_str(), "Self") { return true; }
        let last = segs[n - 1usize].as_str();
        let mut keys: Vec<String> = Vec::new();
        let ty = key1("#", last);
        if self.decls.has(&ty) || n == 1usize {
            keys.push(ty);
        } else {
            keys.push(key2(segs[n - 2usize].as_str(), last));
        }
        self.decls.agree(&keys, r, false, res)
    }

    /// A type path: the elaborator reads the built-in names first, then any type of the last one.
    fn type_agrees(&self, segs: &Vec<String>, r: Resolution, res: &ResolveMap) -> bool with Alloc {
        let n = segs.len();
        if n == 0usize || str_eq(segs[0usize].as_str(), "Self") || str_eq(segs[n - 1usize].as_str(), "Self") { return true; }
        if n == 1usize {
            if let Resolution::Def(DefKind::GenericTypeParam, _) = r { return true; }
        }
        let last = segs[n - 1usize].as_str();
        if is_builtin_type_name(last) { return !user_decl(r, &self.trusted); }
        let mut keys: Vec<String> = Vec::new();
        keys.push(key1("#", last));
        self.decls.agree(&keys, r, false, res)
    }
}

fn mismatch(segs: &Vec<String>) -> String with Alloc {
    let mut why = String::from_str("ambiguous name, cannot be resolved here: `");
    for i in 0usize..segs.len() {
        if i > 0usize { why.push_str("::"); }
        why.push_str(segs[i].as_str());
    }
    why.push_str("` may not be the item the compiled program names");
    why
}

/// Why the elaborator may read a name of `files` as another item than the program does. `res`
/// resolves the files of `ast` below `resolved`; later ones only declare. `trusted` are the crates
/// whose declarations the elaborator's built-ins model.
pub fn law_name_mismatch(srcs: &[String], files: &[AstFile], ast: &AstArena, res: &ResolveMap, resolved: usize,
    trusted: &Vec<CrateId>) -> Option<String> with Alloc
{
    let mut decls = Decls { at: HashMap::new() };
    for k in 0usize..files.len() { collect_decls(srcs, ast, files[k].items, &mut decls); }
    let mut scope = LawScope::new();
    scope.scan(srcs, files, ast);
    let mut ids: Vec<CrateId> = Vec::new();
    for i in 0usize..trusted.len() { ids.push(trusted[i]); }
    let check = Check { decls, scope, trusted: ids };
    let masks = read_masks(srcs, files, ast, resolved);
    for i in 0usize..ast.exprs.len() {
        let id = Id::from_raw(u32::truncate(i));
        let Option::Some(e) = ast.exprs.get(id) else { continue; };
        if !masked(&masks, e.span) { continue; }
        let (path, lit) = match &e.kind {
            ExprKind::Path(p) => (p, false),
            ExprKind::StructLit { path, .. } => (path, true),
            _ => continue,
        };
        // A path the resolver never visited is in code the program does not have.
        let mut r = match res.expr_res.get(&id) { Option::Some(r) => *r, Option::None => Resolution::Err };
        let late = match res.late_fn_res.get(&id) { Option::Some(l) => Option::Some(*l), Option::None => Option::None };
        if !res.expr_res.contains_key(&id) && late.is_none() { continue; }
        if let Option::Some(l) = late {
            if r == Resolution::Err { r = l; }
        }
        let segs = type_path_segs(srcs, path);
        let ok = if lit { check.struct_agrees(&segs, r, res) } else { check.value_agrees(&segs, r, res) };
        if !ok { return Option::Some(mismatch(&segs)); }
    }
    for i in 0usize..ast.types.len() {
        let id = Id::from_raw(u32::truncate(i));
        let Option::Some(t) = ast.types.get(id) else { continue; };
        if !masked(&masks, t.span) { continue; }
        let TypeKind::Path { path, .. } = &t.kind else { continue; };
        let Option::Some(r) = res.type_res.get(&id) else { continue; };
        let segs = type_path_segs(srcs, path);
        if !check.type_agrees(&segs, *r, res) { return Option::Some(mismatch(&segs)); }
    }
    Option::None
}

/// For each trait `impl` of `files` below `resolved`, the trait the resolver gives its path.
/// `externs` names the traits of other crates.
pub fn law_trait_truths(files: &[AstFile], ast: &AstArena, res: &ResolveMap, resolved: usize,
    externs: &Vec<(DefId, String)>) -> Vec<ResolvedTrait> with Alloc
{
    let mut out: Vec<ResolvedTrait> = Vec::new();
    for i in 0usize..ast.items.len() {
        let Option::Some(it) = ast.items.get(Id::from_raw(u32::truncate(i))) else { continue; };
        let ItemKind::Impl(imp) = &it.kind else { continue; };
        let Option::Some(t) = imp.trait_ty else { continue; };
        if it.span.file.0 as usize >= resolved { continue; }
        let mut at: Option<usize> = Option::None;
        for k in 0usize..files.len() { if files[k].file.0 == it.span.file.0 { at = Option::Some(k); } }
        let Option::Some(k) = at else { continue; };
        let Option::Some(Resolution::Def(_, id)) = res.type_res.get(&t) else { continue; };
        let mut name = String::new();
        let mut in_unit = false;
        if let Option::Some(d) = res.def_info(*id) {
            name = d.name.clone();
            for j in 0usize..files.len() { if files[j].file.0 == d.span.file.0 { in_unit = true; } }
        } else {
            let mut known = false;
            for j in 0usize..externs.len() {
                if externs[j].0 == *id { name = externs[j].1.clone(); known = true; }
            }
            if !known { continue; }
        }
        out.push(ResolvedTrait { file: u32::truncate(k), lo: ast.types.as_slice()[(t).as_usize()].span.lo, name, in_unit });
    }
    out
}
