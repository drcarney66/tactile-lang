//! Which declaration a name in a law or ghost function refers to: what each name declares in this
//! crate, what `use` binds it to elsewhere, and the laws that are never elaborated. The law
//! elaborator (`compiler/model/spec_ast.tl`) resolves no name this reports as ambiguous.

use compiler::elab::core_build::push_u64_dec_core;
use compiler::front::lex::Span;
use compiler::front::lower_hir::may_owe;
use compiler::front::parse::{
    AstArena, AstFile, ClauseKind, DeclIdent, FnItem, GenericParamAst, ImplItem, ImplMemberKind,
    ExprKind, ExprPathOrQual, Item, ItemKind, LawItem, PatKind, PathSegKind, StmtKind, TraitMemberKind, TypeId, TypeKind, TypePathAst,
    UseTree, UseTreeKind,
    VisAst,
};
use compiler::front::spec_src::{
    decl_ident_str, pat_ident_name, path_seg_str, span_to_string, str_eq, type_path_last, type_path_segs,
};
use lang::bool::bool;
use lang::char::char;
use lang::drop::Drop;
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::arena::{Id, IdRange};
use std::alloc::hashmap::HashMap;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;

// ---- Identifier matching -------------------------------------------------------------------------

fn is_ident_byte(c: u8) -> bool {
    c == b'_' || (c >= b'0' && c <= b'9') || (c >= b'a' && c <= b'z') || (c >= b'A' && c <= b'Z')
}

/// Whether `pat` occurs in `text` not followed by an identifier character.
pub fn text_has_suffix_ident(text: &str, pat: &str) -> bool {
    let (t, n) = (text.as_bytes(), pat.as_bytes());
    if n.len() == 0usize || n.len() > t.len() { return false; }
    for i in 0usize..t.len() - n.len() + 1usize {
        let mut same = true;
        for k in 0usize..n.len() {
            if t[i + k] != n[k] { same = false; break; }
        }
        if same && (i + n.len() >= t.len() || !is_ident_byte(t[i + n.len()])) { return true; }
    }
    false
}

/// Whether `name` occurs in `text` as a whole identifier.
fn text_mentions_ident(text: &str, name: &str) -> bool {
    let (t, n) = (text.as_bytes(), name.as_bytes());
    if n.len() == 0usize || n.len() > t.len() { return false; }
    for i in 0usize..t.len() - n.len() + 1usize {
        let mut same = true;
        for k in 0usize..n.len() {
            if t[i + k] != n[k] { same = false; break; }
        }
        if !same { continue; }
        if i > 0usize && is_ident_byte(t[i - 1usize]) { continue; }
        if i + n.len() < t.len() && is_ident_byte(t[i + n.len()]) { continue; }
        return true;
    }
    false
}

fn has_name(names: &Vec<String>, name: &str) -> bool {
    for i in 0usize..names.len() {
        if str_eq(names[i].as_str(), name) { return true; }
    }
    false
}

// ---- Declaration keys: `name`, `Type::member`, `#Type` -------------------------------------------

pub fn member_key(ty: &str, name: &str) -> String with Alloc {
    let mut s = String::from_str(ty);
    s.push_str("::");
    s.push_str(name);
    s
}

pub fn type_key(name: &str) -> String with Alloc {
    let mut s = String::from_str("#");
    s.push_str(name);
    s
}

fn file_key(file: u32, key: &str) -> String with Alloc {
    let mut s = String::new();
    push_u64_dec_core(&mut s, file as u64);
    s.push(':');
    s.push_str(key);
    s
}

fn has_ensures(ast: &AstArena, f: &FnItem) -> bool {
    for i in 0u32..f.tail.clauses.len() {
        if ast.clauses.as_slice()[(f.tail.clauses.at(i)).as_usize()].kind == ClauseKind::Ensures { return true; }
    }
    false
}

// ---- Trait declarations and `impl`s --------------------------------------------------------------

/// Whether `t` is written `Self` or `&Self`.
fn is_self_ty(srcs: &[String], ast: &AstArena, t: TypeId) -> bool with Alloc {
    let inner = match &ast.types.as_slice()[(t).as_usize()].kind {
        TypeKind::Ref { inner, .. } => *inner,
        _ => t,
    };
    match &ast.types.as_slice()[(inner).as_usize()].kind {
        TypeKind::Path { path, .. } => path.segs.len() == 1usize && str_eq(type_path_last(srcs, path).as_str(), "Self"),
        _ => false,
    }
}

fn impl_defines(srcs: &[String], imp: &ImplItem, name: &str) -> bool with Alloc {
    for i in 0usize..imp.members.len() {
        if let ImplMemberKind::Fn(f) = &imp.members[i].kind {
            if str_eq(decl_ident_str(srcs, f.name).as_str(), name) { return true; }
        }
    }
    false
}

/// A law an `impl` of a trait owes: the law item at `member` proves the statement of the trait's
/// law at `trait_member`, with `Self` standing for `self_ty`.
pub struct TraitDuty {
    pub impl_item: u32,
    pub member: usize,
    pub trait_item: u32,
    pub trait_member: usize,
    pub self_ty: String,
}

impl Drop for TraitDuty {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let TraitDuty { impl_item: _, member: _, trait_item: _, trait_member: _, self_ty } = self;
        let _ = self_ty;
    }
}

/// The trait the compiler's resolver gives the path of a trait `impl`, written at offset `lo` of
/// the unit's file `file`: its declared name, and whether a file of the unit declares it.
pub struct ResolvedTrait {
    pub file: u32,
    pub lo: u32,
    pub name: String,
    pub in_unit: bool,
}

impl Drop for ResolvedTrait {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let ResolvedTrait { file: _, lo: _, name, in_unit: _ } = self;
        let _ = name;
    }
}

struct TraitDecl {
    name: String,
    item: u32,
    local: bool,
    file: u32,
    /// Declared at the top level of its file.
    top: bool,
}

impl Drop for TraitDecl {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let TraitDecl { name, item: _, local: _, file: _, top: _ } = self;
        let _ = name;
    }
}

fn collect_traits(srcs: &[String], ast: &AstArena, items: IdRange<Item>, local: bool, top: bool, out: &mut Vec<TraitDecl>, fuel: u32) with Alloc
    decreases fuel
{
    if fuel == 0u32 { return; }
    for ii in 0u32..items.len() {
        let id = items.at(ii);
        let it = (&ast.items.as_slice()[(id).as_usize()]);
        match &it.kind {
            ItemKind::Trait(tr) => out.push(TraitDecl { name: decl_ident_str(srcs, tr.name), item: id.index(), local, file: it.span.file.0, top }),
            ItemKind::Mod(m) => {
                if let Option::Some(body) = &m.inline_body { collect_traits(srcs, ast, body.items, local, false, out, fuel - 1u32); }
            }
            _ => {}
        }
    }
}

/// The trait `impl`s among `items`, each with whether it is inside an inline module.
fn collect_trait_impls(ast: &AstArena, items: IdRange<Item>, inline: bool, out: &mut Vec<(u32, bool)>, fuel: u32) with Alloc
    decreases fuel
{
    if fuel == 0u32 { return; }
    for ii in 0u32..items.len() {
        let id = items.at(ii);
        match &ast.items.as_slice()[(id).as_usize()].kind {
            ItemKind::Impl(imp) => { if imp.trait_ty.is_some() { out.push((id.index(), inline)); } }
            ItemKind::Mod(m) => {
                if let Option::Some(body) = &m.inline_body { collect_trait_impls(ast, body.items, true, out, fuel - 1u32); }
            }
            _ => {}
        }
    }
}

fn trait_has_laws(ast: &AstArena, item: u32) -> bool {
    let ItemKind::Trait(tr) = &ast.items.as_slice()[(Id::from_raw(item)).as_usize()].kind else { return false; };
    for i in 0usize..tr.members.len() {
        if let TraitMemberKind::Law(_) = &tr.members[i].kind { return true; }
    }
    false
}

// ---- The scope -----------------------------------------------------------------------------------

pub struct LawScope {
    /// What each key declares, across files and inline modules.
    decls: HashMap<String, usize>,
    /// Keys a file also binds to another item with `use`, keyed `file:key`.
    shadowed: HashMap<String, bool>,
    /// This crate's module names, and its type and trait names.
    local_mods: HashMap<String, bool>,
    /// The method names of every `impl`.
    methods: HashMap<String, bool>,
    type_like: HashMap<String, bool>,
    /// `use` leaves: (file, first path segment, imported name, local name).
    imports: Vec<(u32, String, String, String)>,
    /// The first of them, which are the `use` items at the top level of a file.
    item_imports: usize,
    /// The names a `use` renames something to.
    renames: Vec<String>,
    /// Laws, and ghost functions with `ensures`, that are never elaborated (inline modules and
    /// trait impls).
    skipped_laws: Vec<Span>,
    /// Laws in trait declarations, which each `impl` proves (`trait_law_duties`).
    trait_laws: Vec<Span>,
    /// A law or ghost `ensures` nothing proves, reported after all that is proven.
    pub unproven: String,
    /// Why the crate cannot be elaborated, if it cannot.
    pub refusal: String,
    /// The file of the item being elaborated.
    pub cur_file: u32,
    /// While a trait law's statement is lowered for an `impl`, the file that writes it: its names
    /// must be unambiguous there too.
    pub stmt_file: Option<u32>,
    /// What `Self` stands for in the item being elaborated; empty outside `impl`.
    pub cur_self_ty: String,
    /// The generic parameters of laws and ghost functions.
    spec_generics: Vec<String>,
    /// Keys declared in a file, keyed `file:key`.
    declared_in: HashMap<String, bool>,
    /// What a path through a module may import: `(first segment, local name)` of every `pub use`
    /// and every `use` in an inline module.
    exports: Vec<(String, String)>,
    /// Glob imports: (file, first path segment, whether re-exported or in an inline module).
    globs: Vec<(u32, String, bool)>,
    /// Names a re-export may give another meaning.
    reexported: HashMap<String, bool>,
    /// Files with a glob of another crate, keyed `file:*`; `*` if such a glob is re-exported.
    globbed: HashMap<String, bool>,
    /// The traits the compiler gives the unit's trait `impl`s.
    pub resolved_traits: Vec<ResolvedTrait>,
}

impl Drop for LawScope {
    effect E = Alloc;
    fn drop(self) with Alloc {
        let LawScope { decls, shadowed, local_mods, methods, type_like, imports, item_imports: _, renames, skipped_laws, trait_laws, unproven, refusal, cur_file: _, stmt_file: _, cur_self_ty, spec_generics, declared_in, exports, globs, reexported, globbed, resolved_traits } = self;
        let _ = (decls, shadowed, local_mods, methods, type_like, imports, renames, skipped_laws, trait_laws, unproven, refusal, cur_self_ty, spec_generics, declared_in, exports, globs, reexported, globbed, resolved_traits);
    }
}

impl LawScope {
    pub fn new() -> LawScope {
        LawScope {
            decls: HashMap::new(),
            shadowed: HashMap::new(),
            local_mods: HashMap::new(),
            methods: HashMap::new(),
            type_like: HashMap::new(),
            imports: Vec::new(),
            item_imports: 0usize,
            renames: Vec::new(),
            skipped_laws: Vec::new(),
            trait_laws: Vec::new(),
            unproven: String::new(),
            refusal: String::new(),
            cur_file: 0u32,
            stmt_file: Option::None,
            cur_self_ty: String::new(),
            spec_generics: Vec::new(),
            declared_in: HashMap::new(),
            exports: Vec::new(),
            globs: Vec::new(),
            reexported: HashMap::new(),
            globbed: HashMap::new(),
            resolved_traits: Vec::new(),
        }
    }

    /// Records what `files` declare and import, then marks the names a `use` rebinds.
    pub fn scan(&mut self, srcs: &[String], files: &[AstFile], ast: &AstArena) with Alloc {
        for fi in 0usize..files.len() {
            self.scan_items(srcs, ast, files[fi].items, false, 16u32);
        }
        self.item_imports = self.imports.len();
        for si in 0usize..ast.stmts.len() {
            let Option::Some(st) = ast.stmts.get(Id::from_raw(u32::truncate(si))) else { continue; };
            let StmtKind::LocalItem(iid) = &st.kind else { continue; };
            let Option::Some(it) = ast.items.get(*iid) else { continue; };
            if let ItemKind::Use(tree) = &it.kind { self.scan_use(srcs, st.span.file.0, tree, "", "", false, false, 16u32); }
        }
        self.mark_shadowed();
        self.check_spec_generics();
    }

    fn note_generics(&mut self, srcs: &[String], generics: &Vec<GenericParamAst>) with Alloc {
        for i in 0usize..generics.len() {
            match &generics[i] {
                GenericParamAst::Type { name, .. } => { self.spec_generics.push(span_to_string(srcs, *name)); }
                GenericParamAst::Const { name, .. } => { self.spec_generics.push(span_to_string(srcs, *name)); }
                _ => {}
            }
        }
    }

    /// The law elaborator binds no generic parameter, so a name written like one would be taken for
    /// the item of that name.
    fn check_spec_generics(&mut self) with Alloc {
        for i in 0usize..self.spec_generics.len() {
            let name = self.spec_generics[i].clone();
            let mut taken = self.decls.contains_key(&name) || self.type_like.contains_key(&name);
            for k in 0usize..self.imports.len() {
                if str_eq(self.imports[k].3.as_str(), name.as_str()) { taken = true; }
            }
            if taken {
                let mut m = String::from_str("a generic parameter of a law or ghost function is named like an item: ");
                m.push_str(name.as_str());
                self.refusal = m;
            }
        }
    }

    /// The same rule for a trait method whose source a trait law's statement is lowered from.
    pub fn check_method_generics(&mut self, srcs: &[String], generics: &Vec<GenericParamAst>) with Alloc {
        self.note_generics(srcs, generics);
        self.check_spec_generics();
    }

    /// Refuses a never-elaborated law that mentions one of `specs`, or a `use` alias of one.
    pub fn check_skipped_laws(&mut self, srcs: &[String], specs: &mut Vec<String>) with Alloc {
        for i in 0usize..self.imports.len() {
            for k in 0usize..specs.len() {
                if str_eq(self.imports[i].2.as_str(), specs[k].as_str()) {
                    let alias = self.imports[i].3.clone();
                    specs.push(alias);
                    break;
                }
            }
        }
        let mut all = Vec::<Span>::with_capacity(self.skipped_laws.len() + self.trait_laws.len());
        for i in 0usize..self.skipped_laws.len() { all.push(self.skipped_laws[i]); }
        for i in 0usize..self.trait_laws.len() { all.push(self.trait_laws[i]); }
        for i in 0usize..all.len() {
            let txt = span_to_string(srcs, all[i]);
            for k in 0usize..specs.len() {
                if text_mentions_ident(txt.as_str(), specs[k].as_str()) {
                    let mut m = String::from_str("a law that is never elaborated (in an inline module, trait or trait impl) mentions the #[kernel] spec ");
                    m.push_str(specs[k].as_str());
                    self.refusal = m;
                    break;
                }
            }
        }
        if self.skipped_laws.len() > 0usize {
            self.unproven = String::from_str("a law, or a ghost function's `ensures`, in an inline module, trait or trait impl is never proven");
        }
    }

    /// A ghost item whose name another has taken is never elaborated, so it may not owe or claim
    /// anything.
    pub fn note_shadowed(&mut self, ast: &AstArena, f: Option<&FnItem>, sp: Span, name: &str) with Alloc {
        let claims = match f { Option::Some(f) => has_ensures(ast, f), Option::None => false };
        if claims || may_owe(ast, sp) {
            self.set_unproven("two ghost items are named `", name, "`, and only one of them is verified");
        }
    }

    fn set_unproven(&mut self, head: &str, name: &str, tail: &str) with Alloc {
        if !self.unproven.is_empty() { return; }
        let mut m = String::from_str(head);
        m.push_str(name);
        m.push_str(tail);
        self.unproven = m;
    }

    // ---- Trait laws ------------------------------------------------------------------------------

    /// The trait laws this unit's `impl`s owe. `lib` holds the files of other crates that declare
    /// traits. A law no `impl` can be made to prove leaves the unit unproven.
    pub fn trait_law_duties(&mut self, srcs: &[String], files: &[AstFile], lib: &[AstFile], ast: &AstArena) -> Vec<TraitDuty> with Alloc {
        let mut traits = Vec::<TraitDecl>::new();
        let mut impls = Vec::<(u32, bool)>::new();
        for fi in 0usize..files.len() {
            collect_traits(srcs, ast, files[fi].items, true, true, &mut traits, 16u32);
            collect_trait_impls(ast, files[fi].items, false, &mut impls, 16u32);
        }
        for fi in 0usize..lib.len() { collect_traits(srcs, ast, lib[fi].items, false, true, &mut traits, 16u32); }
        // An `impl` written in a function body.
        for si in 0usize..ast.stmts.len() {
            let Option::Some(st) = ast.stmts.get(Id::from_raw(u32::truncate(si))) else { continue; };
            let StmtKind::LocalItem(iid) = &st.kind else { continue; };
            let Option::Some(it) = ast.items.get(*iid) else { continue; };
            let ItemKind::Impl(imp) = &it.kind else { continue; };
            let mut ours = false;
            for fi in 0usize..files.len() {
                if files[fi].file.0 == it.span.file.0 { ours = true; }
            }
            if ours && imp.trait_ty.is_some() { impls.push((iid.index(), true)); }
        }
        let mut out = Vec::<TraitDuty>::new();
        let mut implemented = HashMap::<u32, bool>::new();
        for i in 0usize..impls.len() {
            self.impl_duties(srcs, ast, impls[i].0, impls[i].1, traits.as_slice(), &mut implemented, &mut out);
        }
        // A law of this unit's own trait is proven only by the `impl`s that repeat it.
        for i in 0usize..traits.len() {
            if traits[i].local && trait_has_laws(ast, traits[i].item) && !implemented.contains_key(&traits[i].item) {
                self.set_unproven("no `impl` proves the laws of trait `", traits[i].name.as_str(), "`");
            }
        }
        out
    }

    /// The laws one trait `impl` owes.
    fn impl_duties(&mut self, srcs: &[String], ast: &AstArena, impl_item: u32, inline: bool, traits: &[TraitDecl], implemented: &mut HashMap<u32, bool>, out: &mut Vec<TraitDuty>) with Alloc {
        let it = (&ast.items.as_slice()[(Id::from_raw(impl_item)).as_usize()]);
        let ItemKind::Impl(imp) = &it.kind else { return; };
        let Option::Some(trait_ty) = imp.trait_ty else { return; };
        let mut name = String::new();
        // A path into another crate does not name this unit's trait of the same name.
        let mut may_be_local = true;
        // Whether the path says where the trait is in this crate.
        let mut own_path = false;
        let mut qualified = false;
        let mut generic_args = false;
        if let TypeKind::Path { path, .. } = &ast.types.as_slice()[(trait_ty).as_usize()].kind {
            name = type_path_last(srcs, path);
            let segs = type_path_segs(srcs, path);
            may_be_local = self.last_segment_may_name(segs.as_slice());
            qualified = segs.len() > 1usize;
            if qualified {
                let head = segs[0usize].as_str();
                own_path = str_eq(head, "crate") || str_eq(head, "self") || str_eq(head, "super");
            }
            for i in 0usize..path.segs.len() {
                if path.segs[i].args.is_some() { generic_args = true; }
            }
        }
        // `use` may rename the trait in this file, or bind its name to another crate's. An `impl` at
        // the top level of a file sees no `use` of a function body.
        let written = name.clone();
        let uses = if inline { self.imports.len() } else { self.item_imports };
        let mut imported = false;
        for i in 0usize..uses {
            if self.imports[i].0 == it.span.file.0 && str_eq(self.imports[i].3.as_str(), name.as_str()) {
                if self.foreign(&self.imports[i].1) { may_be_local = false; }
                name = self.imports[i].2.clone();
                imported = true;
                break;
            }
        }
        let mut local = false;
        let mut declared_here = false;
        for i in 0usize..traits.len() {
            if may_be_local && traits[i].local && str_eq(traits[i].name.as_str(), name.as_str()) {
                local = true;
                if !qualified && traits[i].top && traits[i].file == it.span.file.0 { declared_here = true; }
            }
        }
        // Where the compiler gives the path another trait, say through a renaming re-export, the
        // laws this `impl` owes are not the ones read below.
        let at = ast.types.as_slice()[(trait_ty).as_usize()].span.lo;
        for r in 0usize..self.resolved_traits.len() {
            if self.resolved_traits[r].file != it.span.file.0 || self.resolved_traits[r].lo != at { continue; }
            if self.resolved_traits[r].in_unit == local && str_eq(self.resolved_traits[r].name.as_str(), name.as_str()) { continue; }
            for i in 0usize..traits.len() {
                if (str_eq(traits[i].name.as_str(), name.as_str())
                    || str_eq(traits[i].name.as_str(), self.resolved_traits[r].name.as_str()))
                    && trait_has_laws(ast, traits[i].item)
                {
                    self.set_unproven("cannot tell which trait `", written.as_str(), "` is implemented, so its laws are not proven");
                    return;
                }
            }
        }
        // This unit's trait is certainly the one implemented only if the `impl`'s file declares it,
        // or a path or `use` names it and the unit brings in no other of that name. Else the
        // compiler may take another crate's: the prelude's `Eq` for a bare `Eq`.
        if imported && may_be_local { own_path = true; }
        let certain = !inline && (declared_here || (own_path && !self.brings_foreign(written.as_str())));
        // A renaming `use` may have given the written name to a trait of any other name.
        let renamed = !imported && !declared_here && has_name(&self.renames, written.as_str());
        for i in 0usize..traits.len() {
            let other = local && !certain && !traits[i].local && str_eq(traits[i].name.as_str(), name.as_str());
            if (other || renamed) && trait_has_laws(ast, traits[i].item) {
                self.set_unproven("cannot tell which trait `", written.as_str(), "` is implemented, so its laws are not proven");
                return;
            }
        }
        // A glob or a re-export can bind the written name to a trait other than this unit's.
        if local && self.rebound(it.span.file.0, type_key(written.as_str()).as_str()) {
            self.set_unproven("cannot tell which trait `", written.as_str(), "` is implemented, so its laws are not proven");
            return;
        }
        let mut found = false;
        let mut with_laws = Vec::<u32>::new();
        for i in 0usize..traits.len() {
            if traits[i].local != local || !str_eq(traits[i].name.as_str(), name.as_str()) { continue; }
            found = true;
            if trait_has_laws(ast, traits[i].item) { with_laws.push(traits[i].item); }
        }
        if !found {
            self.set_unproven("cannot check the laws of trait `", name.as_str(), "`: its declaration was not found");
            return;
        }
        if with_laws.len() > 1usize {
            self.set_unproven("cannot tell which trait `", name.as_str(), "` is implemented, so its laws are not proven");
            return;
        }
        let mut self_ty = String::new();
        if let TypeKind::Path { path, .. } = &ast.types.as_slice()[(imp.self_ty).as_usize()].kind {
            self_ty = type_path_last(srcs, path);
            for i in 0usize..path.segs.len() {
                if path.segs[i].args.is_some() { generic_args = true; }
            }
        }
        let mut proven = Vec::<usize>::new();
        if with_laws.len() == 1usize {
            let trait_item = with_laws[0usize];
            let _ = implemented.insert(trait_item, true);
            let ItemKind::Trait(tr) = &ast.items.as_slice()[(Id::from_raw(trait_item)).as_usize()].kind else { return; };
            let supported = !inline && !generic_args && imp.generics.len() == 0usize && imp.where_preds.len() == 0usize
                && tr.generics.len() == 0usize && self.decls.contains_key(&type_key(self_ty.as_str()));
            for tm in 0usize..tr.members.len() {
                let TraitMemberKind::Law(lw) = &tr.members[tm].kind else { continue; };
                let law_name = decl_ident_str(srcs, lw.name);
                let mut at = imp.members.len();
                for mi in 0usize..imp.members.len() {
                    if let ImplMemberKind::Law(l) = &imp.members[mi].kind {
                        if str_eq(decl_ident_str(srcs, l.name).as_str(), law_name.as_str()) { at = mi; break; }
                    }
                }
                if at == imp.members.len() {
                    self.set_unproven("an `impl` does not prove its trait's law `", law_name.as_str(), "`");
                    continue;
                }
                proven.push(at);
                let ImplMemberKind::Law(l) = &imp.members[at].kind else { continue; };
                // The statement is the trait's: the `impl` law only names the parameters.
                let same_shape = l.generics.len() == 0usize && lw.generics.len() == 0usize && l.clauses.len() == 0u32
                    && l.params.self_param.is_none() && lw.params.self_param.is_none()
                    && l.params.params.len() == lw.params.params.len();
                if !supported || !same_shape {
                    self.set_unproven("cannot prove the trait law `", law_name.as_str(), "` for this `impl` (generic, not a top-level `impl` of a struct or enum of this unit, or restating the law)");
                    continue;
                }
                if !local {
                    if let Option::Some(name) = self.captured_name(srcs, ast, tr.members[tm].span, lw, imp) {
                        self.set_unproven("a law of another crate's trait names `", name.as_str(), "`, which this unit also declares");
                        continue;
                    }
                }
                out.push(TraitDuty { impl_item, member: at, trait_item, trait_member: tm, self_ty: self_ty.clone() });
            }
        }
        for mi in 0usize..imp.members.len() {
            let ImplMemberKind::Law(l) = &imp.members[mi].kind else { continue; };
            let mut owed = false;
            for i in 0usize..proven.len() {
                if proven[i] == mi { owed = true; }
            }
            if !owed {
                self.set_unproven("the trait declares no law `", decl_ident_str(srcs, l.name).as_str(), "`, so this `impl` law is never proven");
            }
        }
    }

    /// A name in `lw`'s statement, at `span`, that this unit declares too. `lw` is a law of another
    /// crate's trait, which cannot name this unit's items, yet lowered for `imp` the name would mean
    /// one. `Self`, the law's parameters, and `imp`'s own methods on a `Self` parameter are exempt.
    fn captured_name(&self, srcs: &[String], ast: &AstArena, span: Span, lw: &LawItem, imp: &ImplItem) -> Option<String> with Alloc {
        let mut params = Vec::<String>::new();
        let mut selves = Vec::<String>::new();
        for i in 0usize..lw.params.params.len() {
            let name = pat_ident_name(srcs, ast, lw.params.params[i].pat);
            if is_self_ty(srcs, ast, lw.params.params[i].ty) { selves.push(name.clone()); }
            params.push(name);
        }
        // From the law's name on, so that its doc comment is not read.
        let mut stated = span;
        if let DeclIdent::Ident(sp) = lw.name { stated.lo = sp.hi; }
        let text = span_to_string(srcs, stated);
        let bs = text.as_bytes();
        let n = bs.len();
        let mut i = 0usize;
        // The punctuation since the last identifier: `.`s, `:`s and anything else.
        let (mut dots, mut colons, mut others) = (0usize, 0usize, 0usize);
        // The last two bytes that were not blank, and whether the last identifier was a `Self` value.
        let (mut last, mut before_last) = (b' ', b' ');
        let mut on_self = false;
        // A `.method` is exempt only on the line of its receiver, so no comment's word stands for it.
        let mut broke = false;
        while i < n decreases n - i {
            let c = bs[i];
            if !is_ident_byte(c) {
                if c == b'\n' { broke = true; }
                if !(c == b' ' || c == b'\n' || c == b'\t' || c == b'\r') {
                    if c == b'.' { dots += 1usize; } else if c == b':' { colons += 1usize; } else { others += 1usize; }
                    before_last = last;
                    last = c;
                }
                i += 1usize;
                continue;
            }
            let lo = i;
            while i < n && is_ident_byte(bs[i]) decreases n - i { i += 1usize; }
            let method = dots == 1usize && colons == 0usize && others == 0usize && !broke;
            broke = false;
            let member = last == b'.' || (last == b':' && before_last == b':');
            dots = 0usize;
            colons = 0usize;
            others = 0usize;
            last = b'a';
            before_last = b'a';
            if bs[lo] >= b'0' && bs[lo] <= b'9' { on_self = false; continue; }
            let word = span_to_string(srcs, Span { file: stated.file, lo: stated.lo + u32::truncate(lo), hi: stated.lo + u32::truncate(i) });
            let mut j = i;
            while j < n && (bs[j] == b' ' || bs[j] == b'\n' || bs[j] == b'\t' || bs[j] == b'\r') decreases n - j { j += 1usize; }
            let path_head = j + 1usize < n && bs[j] == b':' && bs[j + 1usize] == b':';
            let value = !member && !path_head;
            // A name that is called is never taken for a parameter.
            let called = j < n && bs[j] == b'(';
            let exempt = str_eq(word.as_str(), "Self")
                || (value && !called && has_name(&params, word.as_str()))
                || (method && on_self && impl_defines(srcs, imp, word.as_str()));
            on_self = value && has_name(&selves, word.as_str());
            if !exempt && (self.decls.contains_key(&word) || self.type_like.contains_key(&word) || self.methods.contains_key(&word)) {
                return Option::Some(word);
            }
        }
        Option::None
    }

    /// Whether some `use` of the unit may bring in another crate's item named `name`.
    fn brings_foreign(&self, name: &str) -> bool with Alloc {
        for i in 0usize..self.imports.len() {
            if str_eq(self.imports[i].3.as_str(), name) && self.foreign(&self.imports[i].1) { return true; }
        }
        for i in 0usize..self.globs.len() {
            if self.foreign(&self.globs[i].1) { return true; }
        }
        false
    }

    fn declare(&mut self, file: u32, key: String) with Alloc {
        let _ = self.declared_in.insert(file_key(file, key.as_str()), true);
        let n = match self.decls.get(&key) { Option::Some(n) => *n, Option::None => 0usize };
        let _ = self.decls.insert(key, n + 1usize);
    }

    fn declare_type(&mut self, file: u32, name: String) with Alloc {
        self.declare(file, type_key(name.as_str()));
        let _ = self.type_like.insert(name, true);
    }

    /// Records what `items` declare and import, including inline modules, and the laws among them
    /// that are never elaborated.
    fn scan_items(&mut self, srcs: &[String], ast: &AstArena, items: IdRange<Item>, inline: bool, fuel: u32) with Alloc
        decreases fuel
    {
        if fuel == 0u32 {
            self.refusal = String::from_str("modules are nested too deeply");
            return;
        }
        for ii in 0u32..items.len() {
            let it = (&ast.items.as_slice()[(items.at(ii)).as_usize()]);
            match &it.kind {
                ItemKind::Fn(f) => {
                    if it.mods.ghost_span.is_some() { self.note_generics(srcs, &f.generics); }
                    self.declare(it.span.file.0, decl_ident_str(srcs, f.name));
                    if inline && it.mods.ghost_span.is_some() && has_ensures(ast, f) { self.skipped_laws.push(it.span); }
                }
                ItemKind::Const(c) => { self.declare(it.span.file.0, decl_ident_str(srcs, c.name)); }
                ItemKind::Struct(s) => { self.declare_type(it.span.file.0, decl_ident_str(srcs, s.name)); }
                ItemKind::Enum(e) => { self.declare_type(it.span.file.0, decl_ident_str(srcs, e.name)); }
                ItemKind::TypeAlias(ta) => {
                    if ta.aliased.is_some() { self.declare_type(it.span.file.0, decl_ident_str(srcs, ta.name)); }
                }
                ItemKind::Trait(tr) => {
                    let name = decl_ident_str(srcs, tr.name);
                    let _ = self.declared_in.insert(file_key(it.span.file.0, type_key(name.as_str()).as_str()), true);
                    let _ = self.type_like.insert(name, true);
                    for mi in 0usize..tr.members.len() {
                        if let TraitMemberKind::Law(_) = &tr.members[mi].kind { self.trait_laws.push(tr.members[mi].span); }
                    }
                }
                ItemKind::Impl(imp) => {
                    let st = match &ast.types.as_slice()[(imp.self_ty).as_usize()].kind {
                        TypeKind::Path { path, .. } => type_path_last(srcs, path),
                        _ => String::new(),
                    };
                    for mi in 0usize..imp.members.len() {
                        match &imp.members[mi].kind {
                            ImplMemberKind::Law(l) => {
                                self.note_generics(srcs, &imp.generics);
                                self.note_generics(srcs, &l.generics);
                                // A top-level trait `impl`'s laws are `trait_law_duties`'.
                                if inline || (imp.trait_ty.is_none() && (l.is_impl_law || st.is_empty())) {
                                    self.skipped_laws.push(imp.members[mi].span);
                                }
                            }
                            ImplMemberKind::Fn(f) => {
                                let _ = self.methods.insert(decl_ident_str(srcs, f.name), true);
                                let in_ghost = it.mods.ghost_span.is_some() || imp.members[mi].mods.ghost_span.is_some();
                                if in_ghost {
                                    self.note_generics(srcs, &imp.generics);
                                    self.note_generics(srcs, &f.generics);
                                }
                                if (inline || imp.trait_ty.is_some()) && in_ghost && has_ensures(ast, f) {
                                    self.skipped_laws.push(imp.members[mi].span);
                                }
                                if imp.trait_ty.is_none() {
                                    self.declare(it.span.file.0, member_key(st.as_str(), decl_ident_str(srcs, f.name).as_str()));
                                }
                            }
                            _ => {}
                        }
                    }
                }
                ItemKind::Law(l) => {
                    self.note_generics(srcs, &l.generics);
                    if inline { self.skipped_laws.push(it.span); }
                }
                ItemKind::Mod(m) => {
                    let _ = self.local_mods.insert(decl_ident_str(srcs, m.name), true);
                    if let Option::Some(body) = &m.inline_body {
                        self.scan_items(srcs, ast, body.items, true, fuel - 1u32);
                    }
                }
                ItemKind::Use(tree) => {
                    let public = match &it.mods.vis { VisAst::Private => false, _ => true };
                    self.scan_use(srcs, it.span.file.0, tree, "", "", inline, inline || public, 16u32);
                }
                _ => {}
            }
        }
    }

    /// Records the names one `use` tree binds. One in an inline module binds none in its file.
    fn scan_use(&mut self, srcs: &[String], file: u32, tree: &UseTree, first: &str, parent: &str, inline: bool, exported: bool, fuel: u32) with Alloc
        decreases fuel
    {
        if fuel == 0u32 {
            self.refusal = String::from_str("a `use` tree is nested too deeply");
            return;
        }
        let mut head = String::from_str(first);
        let mut last = String::from_str(parent);
        for si in 0usize..tree.prefix.segs.len() {
            let seg = path_seg_str(srcs, tree.prefix.segs[si]);
            if head.is_empty() { head = seg.clone(); }
            if !str_eq(seg.as_str(), "self") { last = seg; }
        }
        match &tree.kind {
            UseTreeKind::Simple => {
                let local = last.clone();
                if exported { self.exports.push((head.clone(), local.clone())); }
                if !inline { self.imports.push((file, head, last, local)); }
            }
            UseTreeKind::Alias { alias, is_underscore } => {
                if !*is_underscore {
                    let local = span_to_string(srcs, *alias);
                    if !str_eq(local.as_str(), last.as_str()) { self.renames.push(local.clone()); }
                    if exported { self.exports.push((head.clone(), local.clone())); }
                    if !inline { self.imports.push((file, head, last, local)); }
                }
            }
            UseTreeKind::Glob => { self.globs.push((file, head, exported)); }
            UseTreeKind::Group(subs) => {
                for i in 0usize..subs.len() { self.scan_use(srcs, file, &subs[i], head.as_str(), last.as_str(), inline, exported, fuel - 1u32); }
            }
        }
    }

    /// Whether a `use` path starting with `head` leaves this crate.
    fn foreign(&self, head: &String) -> bool with Alloc {
        !(str_eq(head.as_str(), "crate") || str_eq(head.as_str(), "self")
            || str_eq(head.as_str(), "super") || self.local_mods.contains_key(head))
    }

    /// Marks declared keys that a file's `use` binds to another item: from another crate, or
    /// renamed. A re-export or a glob of another crate may do so without naming the key.
    fn mark_shadowed(&mut self) with Alloc {
        for i in 0usize..self.exports.len() {
            let head = self.exports[i].0.clone();
            if !self.foreign(&head) { continue; }
            let local = self.exports[i].1.clone();
            let _ = self.reexported.insert(type_key(local.as_str()), true);
            let _ = self.reexported.insert(local, true);
        }
        for i in 0usize..self.globs.len() {
            let head = self.globs[i].1.clone();
            if !self.foreign(&head) { continue; }
            if self.globs[i].2 {
                let _ = self.globbed.insert(String::from_str("*"), true);
            } else {
                let _ = self.globbed.insert(file_key(self.globs[i].0, "*"), true);
            }
        }
        for i in 0usize..self.imports.len() {
            let file = self.imports[i].0;
            let head = self.imports[i].1.clone();
            let local = self.imports[i].3.clone();
            let ours = str_eq(head.as_str(), "crate") || str_eq(head.as_str(), "self")
                || str_eq(head.as_str(), "super") || self.local_mods.contains_key(&head);
            if ours && str_eq(self.imports[i].2.as_str(), local.as_str()) { continue; }
            let tk = type_key(local.as_str());
            if self.decls.contains_key(&tk) { let _ = self.shadowed.insert(file_key(file, tk.as_str()), true); }
            if self.decls.contains_key(&local) { let _ = self.shadowed.insert(file_key(file, local.as_str()), true); }
        }
    }

    /// Whether more than one declaration has the key `key`.
    pub fn declared_twice(&self, key: &str) -> bool with Alloc {
        match self.decls.get(&String::from_str(key)) { Option::Some(n) => *n > 1usize, Option::None => false }
    }

    /// Whether a `use`, a re-export or a glob may bind `key` in `file` to another item.
    fn rebound(&self, file: u32, key: &str) -> bool with Alloc {
        let here = file_key(file, key);
        // A declaration of the file itself wins over a glob it imports.
        self.shadowed.contains_key(&here) || self.reexported.contains_key(&String::from_str(key))
            || self.globbed.contains_key(&String::from_str("*"))
            || (self.globbed.contains_key(&file_key(file, "*")) && !self.declared_in.contains_key(&here))
    }

    /// The refusal for a reference to `key` in the item being elaborated, when `key` does not
    /// identify one declaration there.
    pub fn ambiguity(&self, key: &str) -> Option<String> with Alloc {
        let stated = match self.stmt_file { Option::Some(f) => self.rebound(f, key), Option::None => false };
        if !self.declared_twice(key) && !self.rebound(self.cur_file, key) && !stated {
            return Option::None;
        }
        let mut m = String::from_str("ambiguous name, cannot be resolved here: ");
        m.push_str(key);
        Option::Some(m)
    }

    /// Whether the last segment of `segs` alone may name the item: every qualifier is `crate`,
    /// `self`, `super` or a module of this crate.
    pub fn last_segment_may_name(&self, segs: &[String]) -> bool with Alloc {
        if segs.len() < 2usize { return true; }
        let first = segs[0usize].as_str();
        if !(str_eq(first, "crate") || str_eq(first, "self") || str_eq(first, "super")
            || self.local_mods.contains_key(&segs[0usize])) {
            return false;
        }
        for i in 1usize..segs.len() - 1usize {
            if self.type_like.contains_key(&segs[i]) { return false; }
        }
        true
    }

    /// Whether this run declares a type or trait named `name`.
    pub fn names_type(&self, name: &String) -> bool with Alloc {
        self.type_like.contains_key(name)
    }

    /// Path segments with a leading `Self` replaced by the type it stands for.
    pub fn expr_path_segs(&self, srcs: &[String], p: &TypePathAst) -> Vec<String> with Alloc {
        let mut segs = type_path_segs(srcs, p);
        if segs.len() > 1usize && str_eq(segs[0usize].as_str(), "Self") && !self.cur_self_ty.is_empty() {
            segs[0usize] = self.cur_self_ty.clone();
        }
        segs
    }
}

// ---- References outside a `--file` run -----------------------------------------------------------

/// `base` followed by `segs[lo..hi]`, joined by `::`.
fn module_path(base: &str, segs: &Vec<String>, lo: usize, hi: usize) -> String with Alloc {
    let mut s = String::from_str(base);
    for i in lo..hi {
        if i >= segs.len() { break; }
        if !s.is_empty() { s.push_str("::"); }
        s.push_str(segs[i].as_str());
    }
    s
}

fn parent_module(m: &str) -> String with Alloc {
    let b = m.as_bytes();
    let mut cut = 0usize;
    for i in 0usize..b.len() {
        if i + 1usize < b.len() && b[i] == b':' && b[i + 1usize] == b':' { cut = i; }
    }
    let mut s = String::new();
    for i in 0usize..cut { s.push(b[i] as char); }
    s
}

fn has_module(known: &Vec<String>, m: &str) -> bool {
    for i in 0usize..known.len() {
        if str_eq(known[i].as_str(), m) { return true; }
    }
    false
}

/// Why the path `segs`, written in module `m` of a run, may be read as another item: it names, in a
/// module no file of the run declares, something the run also declares, or all of that module.
fn reads_outside(scope: &LawScope, known: &Vec<String>, m: &str, segs: &Vec<String>) -> Option<String> with Alloc {
    if segs.len() < 2usize { return Option::None; }
    let head = segs[0usize].as_str();
    let mut lo = 1usize;
    let mut local = false;
    let base = if str_eq(head, "crate") {
        String::new()
    } else if str_eq(head, "self") {
        String::from_str(m)
    } else if str_eq(head, "super") {
        let mut up = parent_module(m);
        while lo < segs.len() && str_eq(segs[lo].as_str(), "super") decreases segs.len() - lo {
            up = parent_module(up.as_str());
            lo += 1usize;
        }
        up
    } else if scope.local_mods.contains_key(&segs[0usize]) {
        lo = 0usize;
        local = true;
        String::from_str(m)
    } else {
        return Option::None;
    };
    // The item is the first type on the path, or else the last segment.
    let mut at = segs.len() - 1usize;
    for i in lo..segs.len() {
        if i < at && scope.type_like.contains_key(&segs[i]) { at = i; }
    }
    if at < lo { return Option::None; }
    let module = module_path(base.as_str(), segs, lo, at);
    if has_module(known, module.as_str()) { return Option::None; }
    if local && has_module(known, module_path("", segs, 0usize, at).as_str()) { return Option::None; }
    let name = segs[at].clone();
    let glob = str_eq(name.as_str(), "*");
    if !glob && !scope.decls.contains_key(&name) && !scope.decls.contains_key(&type_key(name.as_str())) {
        return Option::None;
    }
    let mut why = String::from_str("ambiguous name, cannot be resolved here: `");
    why.push_str(name.as_str());
    why.push_str("` of module `");
    why.push_str(module.as_str());
    why.push_str("`, which no file of the run declares");
    Option::Some(why)
}

/// The paths one `use` tree binds, `*` standing for a glob.
fn use_leaves(srcs: &[String], tree: &UseTree, prefix: &Vec<String>, out: &mut Vec<Vec<String>>, fuel: u32) with Alloc
    decreases fuel
{
    if fuel == 0u32 { return; }
    let mut segs: Vec<String> = Vec::new();
    for i in 0usize..prefix.len() { segs.push(prefix[i].clone()); }
    for i in 0usize..tree.prefix.segs.len() { segs.push(path_seg_str(srcs, tree.prefix.segs[i])); }
    match &tree.kind {
        UseTreeKind::Group(subs) => {
            for i in 0usize..subs.len() { use_leaves(srcs, &subs[i], &segs, out, fuel - 1u32); }
        }
        UseTreeKind::Glob => {
            segs.push(String::from_str("*"));
            out.push(segs);
        }
        _ => {
            // `use a::b::{self}` binds `a::b`.
            if segs.len() > 1usize && str_eq(segs[segs.len() - 1usize].as_str(), "self") { let _ = segs.pop(); }
            out.push(segs);
        }
    }
}

/// The inline modules of `items`, and their `use` paths, each with the module it is written in.
fn collect_uses(srcs: &[String], ast: &AstArena, items: IdRange<Item>, m: &str, known: &mut Vec<String>, out: &mut Vec<(String, Vec<String>)>, fuel: u32) with Alloc
    decreases fuel
{
    if fuel == 0u32 { return; }
    for ii in 0u32..items.len() {
        let it = (&ast.items.as_slice()[(items.at(ii)).as_usize()]);
        match &it.kind {
            ItemKind::Mod(md) => {
                if let Option::Some(body) = &md.inline_body {
                    let mut sub = String::from_str(m);
                    if !sub.is_empty() { sub.push_str("::"); }
                    let name = decl_ident_str(srcs, md.name);
                    sub.push_str(name.as_str());
                    known.push(sub.clone());
                    collect_uses(srcs, ast, body.items, sub.as_str(), known, out, fuel - 1u32);
                }
            }
            ItemKind::Use(tree) => {
                let mut leaves: Vec<Vec<String>> = Vec::new();
                let none: Vec<String> = Vec::new();
                use_leaves(srcs, tree, &none, &mut leaves, 16u32);
                for k in 0usize..leaves.len() { out.push((String::from_str(m), leaves[k].clone())); }
            }
            _ => {}
        }
    }
}

/// Why a law of a `--file` run may read the wrong item, or `None`. A law resolves a name by its
/// last segment, so a `use` or a path of a run file naming, in a module no run file declares, what
/// the run also declares would be read as the run's item. `modules[i]` is the module of `files[i]`.
pub fn outside_run_reference(srcs: &[String], files: &[AstFile], ast: &AstArena, modules: &Vec<String>) -> Option<String> with Alloc {
    let mut scope = LawScope::new();
    scope.scan(srcs, files, ast);
    let mut known: Vec<String> = Vec::new();
    for i in 0usize..modules.len() { known.push(modules[i].clone()); }
    let mut uses: Vec<(String, Vec<String>)> = Vec::new();
    for fi in 0usize..files.len() {
        if fi < modules.len() {
            collect_uses(srcs, ast, files[fi].items, modules[fi].as_str(), &mut known, &mut uses, 16u32);
        }
    }
    let file_module = |file: u32| -> String {
        if (file as usize) < modules.len() { modules[file as usize].clone() } else { String::new() }
    };
    for si in 0usize..ast.stmts.len() {
        let Option::Some(st) = ast.stmts.get(Id::from_raw(u32::truncate(si))) else { continue; };
        let StmtKind::LocalItem(iid) = &st.kind else { continue; };
        let Option::Some(it) = ast.items.get(*iid) else { continue; };
        if let ItemKind::Use(tree) = &it.kind {
            let mut leaves: Vec<Vec<String>> = Vec::new();
            let none: Vec<String> = Vec::new();
            use_leaves(srcs, tree, &none, &mut leaves, 16u32);
            for k in 0usize..leaves.len() { uses.push((file_module(st.span.file.0), leaves[k].clone())); }
        }
    }
    for i in 0usize..uses.len() {
        if let Option::Some(why) = reads_outside(&scope, &known, uses[i].0.as_str(), &uses[i].1) { return Option::Some(why); }
    }
    for i in 0usize..ast.exprs.len() {
        let Option::Some(e) = ast.exprs.get(Id::from_raw(u32::truncate(i))) else { continue; };
        let path = match &e.kind {
            ExprKind::Path(tp) => tp,
            ExprKind::StructLit { path, .. } => path,
            _ => continue,
        };
        let m = file_module(e.span.file.0);
        if let Option::Some(why) = reads_outside(&scope, &known, m.as_str(), &type_path_segs(srcs, path)) { return Option::Some(why); }
    }
    for i in 0usize..ast.types.len() {
        let Option::Some(t) = ast.types.get(Id::from_raw(u32::truncate(i))) else { continue; };
        let TypeKind::Path { path, .. } = &t.kind else { continue; };
        let m = file_module(t.span.file.0);
        if let Option::Some(why) = reads_outside(&scope, &known, m.as_str(), &type_path_segs(srcs, path)) { return Option::Some(why); }
    }
    for i in 0usize..ast.pats.len() {
        let Option::Some(p) = ast.pats.get(Id::from_raw(u32::truncate(i))) else { continue; };
        let head = match &p.kind {
            PatKind::Struct { path, .. } => path,
            PatKind::TupleStruct { path, .. } => path,
            PatKind::Path(path) => path,
            _ => continue,
        };
        let ExprPathOrQual::Path(tp) = head else { continue; };
        let m = file_module(p.span.file.0);
        if let Option::Some(why) = reads_outside(&scope, &known, m.as_str(), &type_path_segs(srcs, tp)) { return Option::Some(why); }
    }
    Option::None
}
