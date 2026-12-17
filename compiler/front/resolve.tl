//! Name, module, attribute, prelude, and `[proof] tactics` resolution (`compiler/front/resolve.tl`).
//!
//! Implements Tactile's complete name-resolution rules:
//! - Rust-style `mod` tree with one file layout (`mod m;` -> `m.tl`, children in `m/`, never
//!   `m/mod.tl`, plus inline `mod m { .. }`);
//! - three disjoint namespaces (`Type`, `Value`, `Attr`) with direct local-declaration and explicit
//!   `use` shadowing of the prelude (emitting a lint on local prelude shadows) and per-namespace
//!   at-use glob clash detection;
//! - inner attributes `#![..]` resolved in the module's scope after `use` items are collected;
//! - closed set of 11 built-in attributes (`prim`, `kernel`, `ext_op`, `lang`, `ffi`, `syscall`,
//!   `dict`, `tactic`, `attribute`, `cfg`, `target`) plus typed library `Attribute` resolution;
//! - `#[lang("..")]` crate restriction (`lang` crate, plus `door` for tactic keys `goal`, `hint`,
//!   `term`, `tac`, `tac_result`, `prover`);
//! - `by` head resolution across local clause/assert labels, module scope, and `[proof] tactics`
//!   crates (`error[label-shadows]`, `error[ambiguous-hint]`), two-state `old` resolution, pattern
//!   value-namespace + scrutinee-enum fallback, generated `::` items (`f::eq`, `f::induct`,
//!   `f::body`, `f::ensures`/`ok_if`/`exits`, `S::invariant`, `main::model`, `f::'l`), and
//!   per-expansion `HygieneMark` scopes.

use crate::lex::{FileId, Span};
use crate::parse::{
    ArmBody, AssertBy, AstArena, AstFile, AttrArgAst, AttrAst, AttrId, BlockId, BoundAst, CallJ,
    ClauseId, ClauseKind, ClosureBody, ConstArgAst, DeclIdent, EffectMemberKind, EffectRefAst,
    ExprId, ExprKind, ExprPathOrQual, FieldDeclAst, FieldInitAst, FieldPatAst, FnItem, FnTail,
    GenericArgAst, GenericParamAst, GhostBy, ImplItem, ImplMemberKind, ItemId, ItemKind, JArgAst,
    LawBody, LawItem, LitAst, MatchArm, OpenAst, ParamsAst, PatElem, PatId, PatKind, PathSegKind,
    QualPathAst, QuantBinder, QuotePayload, RangeEndAst, RetTypeAst, RowAst, StmtId, StmtKind,
    StructBodyAst, StructItem, TraitItem, TraitMemberKind, TypeId, TypeKind, TypePathAst, UsePath,
    UseTree, UseTreeKind, VisAst, WherePredAst,
};
use derive::copy::derive;
use door::types::{DiagSeverity, Diagnostic};
use ir::pass::Diag;
use lang::bool::bool;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::ordering::Ordering;
use lang::reflect::PathKind;
use lang::result::Result;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::arena::IdRange;
use std::alloc::hashmap::HashMap;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::hash::{Hash, Hasher};
use tactics_api::attrs::simp;

// ---- Constants --------------------------------------------------------------------------------------

/// Exact size of the closed built-in attribute set.
pub const BUILTIN_ATTR_COUNT: usize = 11usize;

// ---- Core Resolution Handle Types -------------------------------------------------------------------

/// Compact identifier of a crate in the active workspace dependency graph.
pub struct CrateId(pub u32);

impl CrateId {
    /// Reserved identifier for the current crate being compiled.
    pub const LOCAL: CrateId = CrateId(0u32);
    /// Reserved identifier for L1 `lang` (home of core `#[lang("..")]` items).
    pub const LANG: CrateId = CrateId(1u32);
    /// Reserved identifier for L5 `door` (home of tactic `#[lang("..")]` keys).
    pub const DOOR: CrateId = CrateId(2u32);

    /// Underlying `u32` crate index.
    pub open(pub) fn index(self) -> u32 { self.0 }
}

impl Copy for CrateId {
    open(pub) fn copy(&self) -> (r: CrateId) ensures r == *self { CrateId(self.0) }
}
impl Clone for CrateId {
    open(pub) fn clone(&self) -> (c: CrateId) ensures c == *self { self.copy() }
}
impl Eq for CrateId {
    open(pub) fn eq(&self, other: &CrateId) -> (b: bool) ensures b <==> (*self == *other) {
        self.0 == other.0
    }
    law eq_spec(a, b) by crush([CrateId::eq]);
}
impl Ord for CrateId {
    open(pub) fn cmp(&self, other: &CrateId) -> Ordering { self.0.cmp(&other.0) }
    law cmp_eq(a, b) by crush([CrateId::cmp]);
    law cmp_antisym(a, b) by crush([CrateId::cmp, Ordering::reverse]);
    law cmp_trans(a, b, c) by crush([CrateId::cmp]);
}
impl Hash for CrateId {
    open(pub) fn hash<H: Hasher>(&self, state: H) -> H { state.write_u32(self.0) }
}

/// Compact identifier of a module in a crate's `ModTree`.
pub struct ModId(pub u32);

impl ModId {
    /// Root module of a crate (`ModId(0)`).
    pub const ROOT: ModId = ModId(0u32);
    /// Underlying `u32` module index.
    pub open(pub) fn index(self) -> u32 { self.0 }
}

impl Copy for ModId {
    open(pub) fn copy(&self) -> (r: ModId) ensures r == *self { ModId(self.0) }
}
impl Clone for ModId {
    open(pub) fn clone(&self) -> (c: ModId) ensures c == *self { self.copy() }
}
impl Eq for ModId {
    open(pub) fn eq(&self, other: &ModId) -> (b: bool) ensures b <==> (*self == *other) {
        self.0 == other.0
    }
    law eq_spec(a, b) by crush([ModId::eq]);
}
impl Ord for ModId {
    open(pub) fn cmp(&self, other: &ModId) -> Ordering { self.0.cmp(&other.0) }
    law cmp_eq(a, b) by crush([ModId::cmp]);
    law cmp_antisym(a, b) by crush([ModId::cmp, Ordering::reverse]);
    law cmp_trans(a, b, c) by crush([ModId::cmp]);
}
impl Hash for ModId {
    open(pub) fn hash<H: Hasher>(&self, state: H) -> H { state.write_u32(self.0) }
}

/// Stable crate-qualified definition identifier for every item, member, variant, field, or op.
pub struct DefId {
    /// Crate owning this definition.
    pub krate: CrateId,
    /// Dense definition index within `krate`.
    pub index: u32,
}

impl DefId {
    /// Constructs a `DefId` in `krate` at `index`.
    pub open(pub) fn new(krate: CrateId, index: u32) -> (d: DefId)
        ensures d.krate == krate && d.index == index
    {
        DefId { krate, index }
    }

    /// Packs `(krate, index)` into a 64-bit symbol identifier for `lang::reflect::Path`.
    pub open(pub) fn to_sym_id(self) -> u64 {
        ((self.krate.0 as u64) << 32u32) | (self.index as u64)
    }
}

impl Copy for DefId {
    open(pub) fn copy(&self) -> (r: DefId) ensures r == *self {
        DefId { krate: self.krate.copy(), index: self.index }
    }
}
impl Clone for DefId {
    open(pub) fn clone(&self) -> (c: DefId) ensures c == *self { self.copy() }
}
impl Eq for DefId {
    open(pub) fn eq(&self, other: &DefId) -> (b: bool) ensures b <==> (*self == *other) {
        self.krate.eq(&other.krate) && self.index == other.index
    }
    law eq_spec(a, b) by crush([DefId::eq, CrateId::eq_spec]);
}
impl Ord for DefId {
    open(pub) fn cmp(&self, other: &DefId) -> Ordering {
        match self.krate.cmp(&other.krate) {
            Ordering::Equal => self.index.cmp(&other.index),
            ord => ord,
        }
    }
    law cmp_eq(a, b) by crush([DefId::cmp, CrateId::cmp_eq]);
    law cmp_antisym(a, b) by crush([DefId::cmp, CrateId::cmp_antisym, Ordering::reverse]);
    law cmp_trans(a, b, c) by crush([DefId::cmp, CrateId::cmp_trans]);
}
impl Hash for DefId {
    open(pub) fn hash<H: Hasher>(&self, state: H) -> H {
        let s = self.krate.hash(state);
        s.write_u32(self.index)
    }
}

/// Function-local binding identifier (parameter, `let` local, pattern binder, named result, or label).
pub struct LocalId(pub u32);

impl LocalId {
    /// Underlying `u32` local index.
    pub open(pub) fn index(self) -> u32 { self.0 }
}

impl Copy for LocalId {
    open(pub) fn copy(&self) -> (r: LocalId) ensures r == *self { LocalId(self.0) }
}
impl Clone for LocalId {
    open(pub) fn clone(&self) -> (c: LocalId) ensures c == *self { self.copy() }
}
impl Eq for LocalId {
    open(pub) fn eq(&self, other: &LocalId) -> (b: bool) ensures b <==> (*self == *other) {
        self.0 == other.0
    }
    law eq_spec(a, b) by crush([LocalId::eq]);
}
impl Ord for LocalId {
    open(pub) fn cmp(&self, other: &LocalId) -> Ordering { self.0.cmp(&other.0) }
    law cmp_eq(a, b) by crush([LocalId::cmp]);
    law cmp_antisym(a, b) by crush([LocalId::cmp, Ordering::reverse]);
    law cmp_trans(a, b, c) by crush([LocalId::cmp]);
}
impl Hash for LocalId {
    open(pub) fn hash<H: Hasher>(&self, state: H) -> H { state.write_u32(self.0) }
}

/// Hygiene scope mark assigned per item-comptime expander or `comptime f(..);` invocation.
///
/// Mark `0` denotes hand-written source text; each expansion call allocates a fresh mark so names
/// introduced across separate quotes of one call resolve together without capturing caller names.
pub struct HygieneMark(pub u32);

impl HygieneMark {
    /// Source-written (unexpanded) hygiene mark.
    pub const ROOT: HygieneMark = HygieneMark(0u32);
    /// Underlying `u32` hygiene mark identifier.
    pub open(pub) fn index(self) -> u32 { self.0 }
}

impl Copy for HygieneMark {
    open(pub) fn copy(&self) -> (r: HygieneMark) ensures r == *self { HygieneMark(self.0) }
}
impl Clone for HygieneMark {
    open(pub) fn clone(&self) -> (c: HygieneMark) ensures c == *self { self.copy() }
}
impl Eq for HygieneMark {
    open(pub) fn eq(&self, other: &HygieneMark) -> (b: bool) ensures b <==> (*self == *other) {
        self.0 == other.0
    }
    law eq_spec(a, b) by crush([HygieneMark::eq]);
}
impl Hash for HygieneMark {
    open(pub) fn hash<H: Hasher>(&self, state: H) -> H { state.write_u32(self.0) }
}

// ---- Namespaces, Visibility & Opacity ---------------------------------------------------------------

/// The three disjoint identifier namespaces.
#[derive(Copy, Eq)]
pub enum Namespace {
    /// Modules, structs, enums, traits, type aliases, effects, effect aliases, type/effect params.
    Type,
    /// Functions, laws, consts, unit structs, enum variants, locals, params, results, clause labels.
    Value,
    /// Closed 11 built-in attributes and library `#[attribute(name)]` structs/expanders.
    Attr,
}

/// Resolved visibility scope (the syntax rules: `pub`, `pub(crate)`, or module-private only).
#[derive(Copy, Eq)]
pub enum VisScope {
    /// Visible only inside `def_mod` and its descendants.
    Private(ModId),
    /// Visible across the defining crate `krate`.
    Crate(CrateId),
    /// Public across crates.
    Pub,
}

/// Resolved body-transparency scope.
#[derive(Copy, Eq)]
pub enum OpenScope {
    /// Body opaque everywhere (default for exec `fn`; mandatory for `law`).
    Closed,
    /// Body open inside `def_mod` (default for `ghost fn`; `open fn` on exec `fn`).
    Mod(ModId),
    /// Body open across `krate` (`open(crate)`).
    Crate(CrateId),
    /// Body open to all importers (`open(pub)`).
    Pub,
}

/// Default `OpenScope` for a function without an explicit `open(..)` modifier:
/// `ghost fn` is module-open by default, while exec `fn` is closed.
pub open(pub) fn default_open_scope(is_ghost_fn: bool, def_mod: ModId) -> OpenScope {
    if is_ghost_fn { OpenScope::Mod(def_mod) } else { OpenScope::Closed }
}

/// Checks the monotonic visibility bound `open_scope <= vis_scope`.
pub open(pub) fn open_within_vis(open_scope: OpenScope, vis: VisScope) -> bool {
    match (open_scope, vis) {
        (OpenScope::Closed, _) => true,
        (OpenScope::Mod(_), _) => true,
        (OpenScope::Crate(_), VisScope::Crate(_) | VisScope::Pub) => true,
        (OpenScope::Pub, VisScope::Pub) => true,
        _ => false,
    }
}

/// Whether `vis` crosses a module boundary (`pub` or `pub(crate)`): triggers full effect-row
/// requirement, `S::invariant` packing/unpacking, and private-in-public contract checks.
pub open(pub) fn is_module_visible(vis: VisScope) -> bool {
    match vis {
        VisScope::Private(_) => false,
        VisScope::Crate(_) | VisScope::Pub => true,
    }
}

// ---- Closed 11 Built-In Attributes & `#[lang("..")]` Keys -------------------------------------------

/// The closed set of 11 built-in compiler attributes.
#[derive(Copy, Eq)]
pub enum BuiltinAttr {
    /// `#[prim("..")]` — binds bodiless `fn` or `type` to the closed primitive table.
    Prim,
    /// `#[kernel("..")]` — binds `law` or `ghost` declaration to a Lean kernel constant.
    Kernel,
    /// `#[ext_op(def)]` — binds bodiless exec `fn` to an `open(pub) ghost fn def`.
    ExtOp,
    /// `#[lang("..")]` — binds a lang item (allowed only in `lang`, plus tactic keys in `door`).
    Lang,
    /// `#[ffi("sym", satisfied_by = path)]` — foreign import (bodiless) or export (bodied).
    Ffi,
    /// `#[syscall("name")]` — binds bodiless `fn` to a pinned syscall contract.
    Syscall,
    /// `#[dict]` — keeps one polymorphic dictionary-passing copy in `inst`.
    Dict,
    /// `#[tactic]` — marks a `fn` resolvable as a `by` tactic head.
    Tactic,
    /// `#[attribute(name)]` or `#[attribute(name, adds(..))]` — declares a library attribute/expander.
    Attribute,
    /// `#[cfg(pred)]` — conditional compilation over `target_arch`, `target_os`, `test`.
    Cfg,
    /// `#[target(a64)]` — target dialect of an `asm fn`.
    Target,
}

/// Classifies a single-segment attribute name against the closed set of 11 built-ins.
pub open(pub) fn classify_builtin_attr(name: &[u8]) -> Option<BuiltinAttr> {
    match name {
        b"prim" => Option::Some(BuiltinAttr::Prim),
        b"kernel" => Option::Some(BuiltinAttr::Kernel),
        b"ext_op" => Option::Some(BuiltinAttr::ExtOp),
        b"lang" => Option::Some(BuiltinAttr::Lang),
        b"ffi" => Option::Some(BuiltinAttr::Ffi),
        b"syscall" => Option::Some(BuiltinAttr::Syscall),
        b"dict" => Option::Some(BuiltinAttr::Dict),
        b"tactic" => Option::Some(BuiltinAttr::Tactic),
        b"attribute" => Option::Some(BuiltinAttr::Attribute),
        b"cfg" => Option::Some(BuiltinAttr::Cfg),
        b"target" => Option::Some(BuiltinAttr::Target),
        _ => Option::None,
    }
}

/// Whether a built-in attribute is forbidden inside expander/`comptime` output
/// (`error[expansion-binds]`).
pub open(pub) fn is_binding_builtin_attr(attr: BuiltinAttr) -> bool {
    match attr {
        BuiltinAttr::Prim
        | BuiltinAttr::Kernel
        | BuiltinAttr::ExtOp
        | BuiltinAttr::Lang
        | BuiltinAttr::Ffi
        | BuiltinAttr::Syscall
        | BuiltinAttr::Target
        | BuiltinAttr::Attribute => true,
        BuiltinAttr::Dict | BuiltinAttr::Tactic | BuiltinAttr::Cfg => false,
    }
}

/// Whether `#[lang(key)]` belongs to L5 `door`'s six tactic keys:
/// `goal`, `hint`, `term`, `tac`, `tac_result`, `prover`.
pub open(pub) fn is_door_lang_key(key: &[u8]) -> bool {
    match key {
        b"goal" | b"hint" | b"term" | b"tac" | b"tac_result" | b"prover" => true,
        _ => false,
    }
}

/// Checks whether crate `krate` is permitted to declare `#[lang(key)]`.
pub open(pub) fn lang_attr_allowed_in_crate(krate: CrateId, key: &[u8]) -> bool {
    if is_door_lang_key(key) {
        krate == CrateId::DOOR
    } else {
        krate == CrateId::LANG
    }
}

/// `adds(..)` item categories permitted on `#[attribute(name, adds(..))]` expanders.
#[derive(Copy, Eq)]
pub enum AddsKind {
    Impls,
    Drop,
    Laws,
    Consts,
    Items,
}

// ---- Rust-Style Module Tree -------------------------------------------------------------------------

/// Single module node in a crate's `ModTree`.
pub struct ModNode {
    /// Module identifier.
    pub id: ModId,
    /// Defining crate.
    pub krate: CrateId,
    /// Parent module (`Option::None` only for `ModId::ROOT`).
    pub parent: Option<ModId>,
    /// Unqualified module name (crate name for root).
    pub name: String,
    /// File containing this module's items.
    pub file: FileId,
    /// `true` for inline `mod m { .. }`, `false` for out-of-line `mod m;`.
    pub is_inline: bool,
    /// Visibility of this module.
    pub vis: VisScope,
    /// Direct child modules keyed by name.
    pub children: Vec<ModId>,
}

/// Module tree of one crate following Rust's single-layout rule (`m.tl` + `m/`, never `m/mod.tl`).
pub struct ModTree {
    /// Owning crate identifier.
    pub krate: CrateId,
    /// All module nodes indexed by `ModId::index()`; `nodes[0]` is always `ModId::ROOT`.
    pub nodes: Vec<ModNode>,
}

impl ModTree {
    /// Ghost well-formedness predicate: module table is non-empty with `ModId::ROOT` at index `0`.
    pub open(pub) ghost fn is_well_formed(&self) -> bool {
        self.nodes.len() > 0usize && self.nodes[0usize].id == ModId::ROOT
    }

    /// Number of modules in `self`.
    pub open(pub) fn len(&self) -> (n: usize)
        ensures n == self.nodes.len()
    {
        self.nodes.len()
    }

    /// Computes the expected file path for out-of-line `mod child_name;` declared in `parent_mod`:
    /// `<parent_dir>/<child_name>.tl` (never `<parent_dir>/<child_name>/mod.tl`).
    pub fn child_file_path(
        &self,
        parent_mod: ModId,
        child_name: &str,
    ) -> (path: String) with Alloc
        requires (parent_mod.index() as usize) < self.len() && !child_name.is_empty()
        ensures !path.is_empty()
    {
        let mut rev_ancestors: Vec<usize> = Vec::new();
        let mut cur = parent_mod;
        for _ in 0usize..self.nodes.len() {
            let idx = cur.index() as usize;
            if idx >= self.nodes.len() || cur == ModId::ROOT {
                break;
            }
            rev_ancestors.push(idx);
            match self.nodes[idx].parent {
                Option::Some(p) => {
                    if p == cur {
                        break;
                    }
                    cur = p;
                }
                Option::None => break,
            }
        }
        let mut out = String::new();
        let mut k = rev_ancestors.len();
        while k > 0usize
            decreases k
        {
            k -= 1usize;
            let seg = self.nodes[rev_ancestors[k]].name.as_str();
            if !seg.is_empty() {
                out.push_str(seg);
                out.push_str("/");
            }
        }
        out.push_str(child_name);
        out.push_str(".tl");
        out
    }

    /// Checks whether `descendant` is `ancestor` or a nested child module of `ancestor`.
    pub fn is_descendant_or_self(&self, ancestor: ModId, descendant: ModId) -> (ok: bool)
        requires (ancestor.index() as usize) < self.len()
        requires (descendant.index() as usize) < self.len()
        ensures (ancestor == descendant) ==> ok
    {
        if ancestor == descendant {
            return true;
        }
        let mut cur = descendant;
        for _ in 0usize..self.nodes.len() {
            let idx = cur.index() as usize;
            if idx >= self.nodes.len() {
                return false;
            }
            match self.nodes[idx].parent {
                Option::Some(p) => {
                    if p == ancestor {
                        return true;
                    }
                    if p == cur || (p.index() as usize) >= self.nodes.len() {
                        return false;
                    }
                    cur = p;
                }
                Option::None => return false,
            }
        }
        false
    }

    /// Appends a child module under `parent` and records it in `parent.children`.
    pub fn add_child(
        &mut self,
        parent: ModId,
        name: String,
        file: FileId,
        is_inline: bool,
        vis: VisScope,
    ) -> (id: ModId) with Alloc
        requires (parent.index() as usize) < self.len()
        ensures (id.index() as usize) == old(self).len() && self.len() == old(self).len() + 1usize
    {
        let id = ModId(u32::truncate(self.nodes.len()));
        self.nodes.push(ModNode {
            id,
            krate: self.krate,
            parent: Option::Some(parent),
            name,
            file,
            is_inline,
            vis,
            children: Vec::new(),
        });
        self.nodes.update(parent.index() as usize, |pnode| {
            pnode.children.push(id);
        });
        id
    }

    /// Finds a direct child module of `parent` by name.
    pub fn find_child(&self, parent: ModId, name: &str) -> Option<ModId>
        requires (parent.index() as usize) < self.len()
    {
        let pnode = &self.nodes[parent.index() as usize];
        for i in 0usize..pnode.children.len() {
            let cid = pnode.children[i];
            let cidx = cid.index() as usize;
            if cidx < self.nodes.len() && self.nodes[cidx].name.as_str() == name {
                return Option::Some(cid);
            }
        }
        Option::None
    }

    /// Checks whether an item with visibility `vis` is accessible from module `from_mod`.
    pub fn is_visible_from(&self, vis: VisScope, from_mod: ModId) -> (visible: bool)
        requires (from_mod.index() as usize) < self.len()
        ensures (vis == VisScope::Pub) ==> visible
    {
        match vis {
            VisScope::Pub => true,
            VisScope::Crate(k) => k == self.krate,
            VisScope::Private(def_mod) => {
                if (def_mod.index() as usize) < self.len() {
                    self.is_descendant_or_self(def_mod, from_mod)
                } else {
                    false
                }
            }
        }
    }
}

// ---- Definitions, Bindings, Prelude & Resolution Targets --------------------------------------------

/// Category of a resolved definition (`DefId`).
#[derive(Copy, Eq)]
pub enum DefKind {
    Mod,
    Struct,
    Enum,
    Variant,
    Field,
    TypeAlias,
    PrimType,
    Trait,
    AssocType,
    AssocConst,
    AssocEffect,
    Effect,
    EffectAlias,
    EffectOp,
    Fn,
    AsmFn,
    Law,
    Const,
    GenericTypeParam,
    GenericConstParam,
    GenericEffectParam,
    LibraryAttr,
    AttrExpander,
}

/// Generated `::` item suffix.
#[derive(Copy, Eq)]
pub enum GeneratedItemKind {
    /// `f::eq` (one-step equation of an `open` fn).
    Eq,
    /// `f::induct` (functional induction principle).
    Induct,
    /// `f::body` (explicitly body-dependent hint inside a `law`).
    Body,
    /// `f::ensures` (postcondition projection).
    Ensures,
    /// `f::ok_if` (no-trap condition projection).
    OkIf,
    /// `f::exits` (abort-edge postcondition projection).
    Exits,
    /// `S::invariant` (or `S::invariant::name` when labelled).
    StructInvariant,
    /// `main::model` (`MainModel` on `fn main`).
    MainModel,
    /// `f::'label` (labelled loop model function).
    LoopModel(Span),
}

/// Resolved target of any name, path, attribute, label, or `by` head.
#[derive(Copy, Eq)]
pub enum Resolution {
    /// Resolved item, member, variant, generic param, or library attribute definition.
    Def(DefKind, DefId),
    /// Resolved function-local binding (parameter, `let`, pattern binder, or named result).
    Local(LocalId),
    /// Resolved clause or `assert` `Proof[P]` label binding.
    ClauseLabel(LocalId),
    /// Resolved `Self` type inside an `impl` or `trait`.
    SelfType(DefId),
    /// Resolved built-in primitive type (`u8`..`isize`, `bool`, `char`, `str`, `Nat`, `Int`, `Seq`, `Prop`).
    PrimTy(PrimTyName),
    /// Resolved built-in effect (`div` or `trap`).
    BuiltinEffect(BuiltinEffectKind),
    /// Resolved built-in attribute (one of the closed 11).
    BuiltinAttr(BuiltinAttr),
    /// Two-state `old` pre-state operator.
    PreStateOld,
    /// Generated `::` item (`f::eq`, `f::body`, `f::ensures`, `S::invariant`, `f::'l`, ..).
    Generated(DefId, GeneratedItemKind),
    /// Deferred unqualified pattern name awaiting scrutinee-enum fallback in `types.tl`.
    ScrutineeVariantPending(Span),
    /// Error recovery resolution.
    Err,
}

/// Built-in primitive type names resolved as ordinary identifiers in `lang`.
#[derive(Copy, Eq)]
pub enum PrimTyName {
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
    Bool,
    Char,
    Str,
    Nat,
    Int,
    Seq,
    Prop,
}

/// Built-in effects with no operations.
#[derive(Copy, Eq)]
pub enum BuiltinEffectKind {
    Div,
    Trap,
}

/// Provenance of a binding in a module's namespace table.
#[derive(Copy, Eq)]
pub enum BindingOrigin {
    /// Local declaration in this module (shadows prelude directly; emits shadow lint).
    LocalDecl,
    /// Explicit `use path;` or `use path as alias;` (shadows prelude directly, no lint).
    ExplicitUse,
    /// Glob `use path::*;` (checks clashes per namespace at use site).
    GlobUse,
    /// Implicit prelude re-export.
    Prelude,
}

/// Single resolved entry in a module's per-namespace scope table.
#[derive(Copy, Eq)]
pub struct ScopeEntry {
    pub res: Resolution,
    pub vis: VisScope,
    pub origin: BindingOrigin,
    pub span: Span,
}

/// Result of looking up a name in one `(ModId, Namespace)` applying the syntax rules.
#[derive(Copy, Eq)]
pub enum LookupOutcome {
    /// Unambiguous binding found.
    Found(ScopeEntry),
    /// Ambiguous clash between two or more globs, or between a glob and the prelude in the
    /// same namespace (requires an explicit `use` to settle).
    GlobAmbiguity { first: Span, second: Span },
    /// Binding exists but is not visible from the call site.
    Private(ScopeEntry),
    /// Name not bound in this namespace.
    NotFound,
}

/// Pure decision function implementing the syntax rules prelude shadowing and glob clash rules
/// for a single namespace:
/// 1. Direct local declarations and explicit `use`s always shadow globs and prelude.
/// 2. If no direct binding exists and exactly one glob matches with no prelude entry, return it.
/// 3. If a glob overlaps the prelude or another glob in the **same** namespace, report ambiguity.
/// 4. Otherwise fall back to the prelude entry (or `NotFound`).
pub open(pub) fn select_namespace_binding(
    direct: Option<ScopeEntry>,
    glob1: Option<ScopeEntry>,
    glob2: Option<ScopeEntry>,
    prelude: Option<ScopeEntry>,
) -> LookupOutcome {
    match direct {
        Option::Some(entry) => LookupOutcome::Found(entry),
        Option::None => match (glob1, glob2, prelude) {
            (Option::Some(g1), Option::Some(g2), _) => {
                if g1.res == g2.res {
                    LookupOutcome::Found(g1)
                } else {
                    LookupOutcome::GlobAmbiguity { first: g1.span, second: g2.span }
                }
            }
            (Option::Some(g1), Option::None, Option::Some(p)) => {
                if g1.res == p.res {
                    LookupOutcome::Found(g1)
                } else {
                    LookupOutcome::GlobAmbiguity { first: g1.span, second: p.span }
                }
            }
            (Option::Some(g1), Option::None, Option::None) => LookupOutcome::Found(g1),
            (Option::None, _, Option::Some(p)) => LookupOutcome::Found(p),
            (Option::None, _, Option::None) => LookupOutcome::NotFound,
        },
    }
}

/// Two-state `old(p)` context classification.
#[derive(Copy, Eq)]
pub enum OldContext {
    /// Ordinary exec expression where `old` is an ordinary identifier.
    Normal,
    /// Allowed two-state position (`ensures`, `exits`, loop/handler `invariant`, loop `decreases`,
    /// or ghost code inside a `fn`, `ghost fn`, or closure body).
    Allowed,
    /// Inside `requires`: refused with fix-it `p`.
    RefusedRequires,
    /// Inside a function's `decreases`: refused with fix-it `p`.
    RefusedFnDecreases,
    /// Inside a `law`: refused (`law`s take no `&mut` parameters).
    RefusedLaw,
}

/// Result of resolving a `by` head.
#[derive(Copy, Eq)]
pub enum ByHeadOutcome {
    /// Local `Proof[P]` clause or `assert` label (takes precedence over unimported `[proof] tactics`).
    LocalLabel(LocalId),
    /// Module-scoped law, function, or imported `#[tactic] fn`.
    ModuleItem(DefKind, DefId),
    /// Public `#[tactic] fn` from `[proof] tactics = [..]` in `tl.toml`.
    ProofTacticCrate(DefId),
    /// Both a local label and a module-scoped item matched (`error[ambiguous-hint]`; fix-it `self::name`).
    AmbiguousHint { label: LocalId, item: DefId },
    /// Unresolved `by` head.
    NotFound,
}

/// Pure `by`-head precedence rule:
/// - local label + module item => `AmbiguousHint` (`error[ambiguous-hint]`);
/// - local label alone => `LocalLabel` (wins over unimported `[proof] tactics` crates);
/// - module item alone => `ModuleItem`;
/// - fallback => `[proof] tactics` crate entry.
pub open(pub) fn resolve_by_head_rule(
    local_label: Option<LocalId>,
    mod_item: Option<(DefKind, DefId)>,
    tactic_crate_fn: Option<DefId>,
) -> ByHeadOutcome {
    match (local_label, mod_item) {
        (Option::Some(lbl), Option::Some((_, did))) => {
            ByHeadOutcome::AmbiguousHint { label: lbl, item: did }
        }
        (Option::Some(lbl), Option::None) => ByHeadOutcome::LocalLabel(lbl),
        (Option::None, Option::Some((dk, did))) => ByHeadOutcome::ModuleItem(dk, did),
        (Option::None, Option::None) => match tactic_crate_fn {
            Option::Some(tid) => ByHeadOutcome::ProofTacticCrate(tid),
            Option::None => ByHeadOutcome::NotFound,
        },
    }
}

// ---- Prelude, `[proof] tactics` Scope, Lexical Ribs & Resolver Output -------------------------------

/// Per-namespace prelude table populated from `lang`, `std`, and common attributes
/// (`derive`, `test`, `repr`, `doc`, `inline`, `cold`, `must_use`, `auto`, `allow`, `warn`, `deny`).
pub struct PreludeTable {
    pub types: HashMap<String, ScopeEntry>,
    pub values: HashMap<String, ScopeEntry>,
    pub attrs: HashMap<String, ScopeEntry>,
}

/// `[proof] tactics = [..]` crate scope configured in `tl.toml`.
pub struct TacticScope {
    /// Configured default tactic path (typically `"tactics::crush"`).
    pub default_tactic: Option<DefId>,
    /// Public `#[tactic] fn` entries exported by `[proof] tactics` crates, keyed by bare name.
    pub public_tactics: HashMap<String, DefId>,
}

/// Active `#[cfg(..)]` target environment.
pub struct CfgEnv {
    /// Target architecture (`"aarch64"`, `"x86_64"`).
    pub target_arch: String,
    /// Target OS (`"linux"`, `"macos"`).
    pub target_os: String,
    /// Whether test configuration `#[cfg(test)]` is active.
    pub is_test: bool,
}

/// Kind of lexical rib pushed during body, clause, and pattern resolution.
#[derive(Copy, Eq)]
pub enum RibKind {
    NormalBlock,
    FnParams,
    NamedResults,
    ClauseLabels,
    LoopHead,
    QuantBinders,
    MatchArm,
    HandlerArm,
    QuoteHygiene(HygieneMark),
}

/// One lexical binding frame recording `(name, HygieneMark) -> Resolution`.
pub struct Rib {
    pub kind: RibKind,
    pub bindings: HashMap<(String, HygieneMark), Resolution>,
}

/// Metadata table for every declared `DefId` produced by name resolution.
pub struct DefInfo {
    pub id: DefId,
    pub kind: DefKind,
    pub def_mod: ModId,
    pub name: String,
    pub vis: VisScope,
    pub open_scope: OpenScope,
    pub is_ghost: bool,
    pub is_linear: bool,
    pub span: Span,
    /// Declared `adds(..)` set when `kind == DefKind::AttrExpander`.
    pub expander_adds: Vec<AddsKind>,
    /// `#[lang("..")]` key when present.
    pub lang_key: Option<String>,
}

/// Lint warning emitted when a local declaration shadows a prelude name.
#[derive(Copy, Eq)]
pub struct PreludeShadowWarning {
    pub namespace: Namespace,
    pub def_id: DefId,
    pub span: Span,
}

/// Complete resolved name tables handed to `types.tl`, `loans.tl`, `borrow.tl`, and `hir.tl`.
pub struct ResolveMap {
    /// Resolved crate module tree.
    pub mod_tree: ModTree,
    /// Definition metadata keyed by `DefId::index` for local definitions.
    pub defs: Vec<DefInfo>,
    /// AST item -> assigned `DefId`.
    pub item_defs: HashMap<ItemId, DefId>,
    /// Expression-site path/ident resolutions.
    pub expr_res: HashMap<ExprId, Resolution>,
    /// Type-site path resolutions.
    pub type_res: HashMap<TypeId, Resolution>,
    /// Pattern-site binding/path/variant resolutions.
    pub pat_res: HashMap<PatId, Resolution>,
    /// Attribute resolutions (built-in or library `Attribute`/expander).
    pub attr_res: HashMap<AttrId, Resolution>,
    /// `by` head resolutions on clauses and `assert` statements.
    pub clause_by_res: HashMap<ClauseId, ByHeadOutcome>,
    /// Local declarations that shadowed a prelude name (for lint reporting).
    pub prelude_shadows: Vec<PreludeShadowWarning>,
    /// `#[lang("..")]` key -> `DefId` lookup index.
    pub lang_items: HashMap<String, DefId>,
}

impl ResolveMap {
    /// Looks up local definition metadata for `id`, if it belongs to this crate.
    pub fn def_info(&self, id: DefId) -> Option<&DefInfo> {
        if id.krate == self.mod_tree.krate {
            self.defs.get(id.index as usize)
        } else {
            Option::None
        }
    }

    /// Looks up a registered `#[lang("..")]` definition by key.
    pub fn lang_item(&self, key: &str) -> Option<DefId> with Alloc {
        match self.lang_items.get(&String::from_str(key)) {
            Option::Some(d) => Option::Some(*d),
            Option::None => Option::None,
        }
    }

    /// Looks up the `DefId` assigned to AST item `item`.
    pub fn def_for_item(&self, item: ItemId) -> Option<DefId> {
        match self.item_defs.get(&item) {
            Option::Some(d) => Option::Some(*d),
            Option::None => Option::None,
        }
    }
}

// ---- Internal Module Namespace Tables & Associated Item Index ---------------------------------------

/// Single-namespace symbol table inside one module, separating direct bindings (`LocalDecl` /
/// `ExplicitUse`) from glob imports (`GlobUse`) for exact the syntax rules clash checking.
struct NsTable {
    direct: HashMap<String, ScopeEntry>,
    direct_keys: Vec<String>,
    globs: HashMap<String, Vec<ScopeEntry>>,
}

impl NsTable {
    fn new() -> NsTable {
        NsTable {
            direct: HashMap::new(),
            direct_keys: Vec::new(),
            globs: HashMap::new(),
        }
    }

    fn insert_direct(&mut self, name: String, entry: ScopeEntry) -> bool with Alloc {
        if self.direct.contains_key(&name) {
            false
        } else {
            self.direct_keys.push(name.clone());
            let _ = self.direct.insert(name, entry);
            true
        }
    }

    fn insert_glob(&mut self, name: String, entry: ScopeEntry) -> bool with Alloc {
        let mut added = false;
        self.globs.update_or_insert(name, Vec::new(), |list| {
            let mut already_present = false;
            for i in 0usize..list.len() {
                if list[i].res == entry.res {
                    already_present = true;
                    break;
                }
            }
            if !already_present {
                list.push(entry);
                added = true;
            }
        });
        added
    }

    fn get_direct(&self, name: &String) -> Option<ScopeEntry> {
        match self.direct.get(name) {
            Option::Some(e) => Option::Some(*e),
            Option::None => Option::None,
        }
    }

    fn get_globs(&self, name: &String) -> (Option<ScopeEntry>, Option<ScopeEntry>) {
        match self.globs.get(name) {
            Option::Some(list) => {
                let g1 = if list.len() >= 1usize { Option::Some(list[0usize]) } else { Option::None };
                let g2 = if list.len() >= 2usize { Option::Some(list[1usize]) } else { Option::None };
                (g1, g2)
            }
            Option::None => (Option::None, Option::None),
        }
    }
}

/// Complete three-namespace scope and active item list for one module.
struct ModScope {
    mod_id: ModId,
    types: NsTable,
    values: NsTable,
    attrs: NsTable,
    items: Vec<ItemId>,
    inner_attrs: Vec<AttrId>,
}

impl ModScope {
    fn new(mod_id: ModId) -> ModScope {
        ModScope {
            mod_id,
            types: NsTable::new(),
            values: NsTable::new(),
            attrs: NsTable::new(),
            items: Vec::new(),
            inner_attrs: Vec::new(),
        }
    }
}

/// Exported bindings of one module inside an external dependency crate.
pub struct ExternModScope {
    pub types: HashMap<String, ScopeEntry>,
    pub type_keys: Vec<String>,
    pub values: HashMap<String, ScopeEntry>,
    pub value_keys: Vec<String>,
    pub attrs: HashMap<String, ScopeEntry>,
    pub attr_keys: Vec<String>,
}

impl ExternModScope {
    /// Creates an empty external module scope.
    pub fn new() -> ExternModScope {
        ExternModScope {
            types: HashMap::new(),
            type_keys: Vec::new(),
            values: HashMap::new(),
            value_keys: Vec::new(),
            attrs: HashMap::new(),
            attr_keys: Vec::new(),
        }
    }

    /// Inserts or updates a binding in `ns` in O(1) amortized time.
    pub fn insert(&mut self, ns: Namespace, name: String, entry: ScopeEntry) with Alloc {
        match ns {
            Namespace::Type => {
                if !self.types.contains_key(&name) {
                    self.type_keys.push(name.clone());
                }
                let _ = self.types.insert(name, entry);
            }
            Namespace::Value => {
                if !self.values.contains_key(&name) {
                    self.value_keys.push(name.clone());
                }
                let _ = self.values.insert(name, entry);
            }
            Namespace::Attr => {
                if !self.attrs.contains_key(&name) {
                    self.attr_keys.push(name.clone());
                }
                let _ = self.attrs.insert(name, entry);
            }
        }
    }

    /// Looks up `name` in `ns` in O(1) expected time.
    pub fn get(&self, ns: Namespace, name: &String) -> Option<ScopeEntry> {
        let tbl = match ns {
            Namespace::Type => &self.types,
            Namespace::Value => &self.values,
            Namespace::Attr => &self.attrs,
        };
        match tbl.get(name) {
            Option::Some(e) => Option::Some(*e),
            Option::None => Option::None,
        }
    }
}

/// O(1)-indexed export table for one external dependency crate (`lang`, `std`, `pcb`, `tactics`, ..).
/// Modules are keyed by canonical `::`-separated path (`""` for crate root, `"alloc::vec"` for
/// `dep::alloc::vec`).
pub struct ExternCrateScope {
    pub krate: CrateId,
    pub mods: HashMap<String, ExternModScope>,
}

impl ExternCrateScope {
    /// Creates a new external crate export scope with an empty root module `""`.
    pub fn new(krate: CrateId) -> ExternCrateScope with Alloc {
        let mut mods: HashMap<String, ExternModScope> = HashMap::new();
        let _ = mods.insert(String::new(), ExternModScope::new());
        ExternCrateScope { krate, mods }
    }
}

/// Resolved module prefix target: either a local `ModId` or an external `(crate_name, mod_path)`.
enum ModTarget {
    Local(ModId),
    Extern(String, String),
}

/// Infers the primary identifier `Namespace` for a `Resolution` when registering external exports.
fn infer_namespace_for_res(res: Resolution) -> Namespace {
    match res {
        Resolution::Def(kind, _) => match kind {
            DefKind::Mod
            | DefKind::Struct
            | DefKind::Enum
            | DefKind::TypeAlias
            | DefKind::PrimType
            | DefKind::Trait
            | DefKind::AssocType
            | DefKind::AssocEffect
            | DefKind::Effect
            | DefKind::EffectAlias
            | DefKind::GenericTypeParam
            | DefKind::GenericEffectParam => Namespace::Type,
            DefKind::LibraryAttr | DefKind::AttrExpander => Namespace::Attr,
            DefKind::Variant
            | DefKind::Field
            | DefKind::AssocConst
            | DefKind::EffectOp
            | DefKind::Fn
            | DefKind::AsmFn
            | DefKind::Law
            | DefKind::Const
            | DefKind::GenericConstParam => Namespace::Value,
        },
        Resolution::BuiltinAttr(_) => Namespace::Attr,
        Resolution::PrimTy(_) | Resolution::BuiltinEffect(_) | Resolution::SelfType(_) => {
            Namespace::Type
        }
        _ => Namespace::Value,
    }
}

/// Unresolved `use` item tracked during Pass 3 fixpoint resolution.
struct PendingUse {
    mod_id: ModId,
    item_id: ItemId,
    vis: VisScope,
    settled: bool,
}

/// Associated-item, trait-member, impl-member, and enum-variant index built during Pass 2.
struct AssocIndex {
    /// `(owner_def, member_name) -> (DefKind, member_def)` for traits, enums, effects, structs, impls.
    members: HashMap<(DefId, String), (DefKind, DefId)>,
    /// `enum_def -> [(variant_name, variant_def)]` for variant lookup and scrutinee fallback.
    enum_variants: HashMap<DefId, Vec<(String, DefId)>>,
    /// `item_def -> ModId` for resolving paths through modules.
    mod_defs: HashMap<DefId, ModId>,
}

impl AssocIndex {
    fn new() -> AssocIndex {
        AssocIndex {
            members: HashMap::new(),
            enum_variants: HashMap::new(),
            mod_defs: HashMap::new(),
        }
    }

    fn insert_member(&mut self, owner: DefId, name: String, kind: DefKind, def: DefId) with Alloc {
        let _ = self.members.insert((owner, name), (kind, def));
    }

    fn lookup_member(&self, owner: DefId, name: &String) -> Option<(DefKind, DefId)> with Alloc {
        match self.members.get(&(owner, name.clone())) {
            Option::Some(pair) => Option::Some(*pair),
            Option::None => Option::None,
        }
    }
}

/// Classifies built-in primitive type names resolved in `lang`.
fn classify_prim_ty(name: &str) -> Option<PrimTyName> {
    match name.as_bytes() {
        b"u8" => Option::Some(PrimTyName::U8),
        b"u16" => Option::Some(PrimTyName::U16),
        b"u32" => Option::Some(PrimTyName::U32),
        b"u64" => Option::Some(PrimTyName::U64),
        b"usize" => Option::Some(PrimTyName::Usize),
        b"i8" => Option::Some(PrimTyName::I8),
        b"i16" => Option::Some(PrimTyName::I16),
        b"i32" => Option::Some(PrimTyName::I32),
        b"i64" => Option::Some(PrimTyName::I64),
        b"isize" => Option::Some(PrimTyName::Isize),
        b"bool" => Option::Some(PrimTyName::Bool),
        b"char" => Option::Some(PrimTyName::Char),
        b"str" => Option::Some(PrimTyName::Str),
        b"Nat" => Option::Some(PrimTyName::Nat),
        b"Int" => Option::Some(PrimTyName::Int),
        b"Seq" => Option::Some(PrimTyName::Seq),
        b"Prop" => Option::Some(PrimTyName::Prop),
        _ => Option::None,
    }
}

/// Classifies built-in effects `div` and `trap`.
fn classify_builtin_effect(name: &str) -> Option<BuiltinEffectKind> {
    match name.as_bytes() {
        b"div" => Option::Some(BuiltinEffectKind::Div),
        b"trap" => Option::Some(BuiltinEffectKind::Trap),
        _ => Option::None,
    }
}

/// Classifies generated `::` item suffixes.
fn classify_generated_suffix(name: &str) -> Option<GeneratedItemKind> {
    match name.as_bytes() {
        b"eq" => Option::Some(GeneratedItemKind::Eq),
        b"induct" => Option::Some(GeneratedItemKind::Induct),
        b"body" => Option::Some(GeneratedItemKind::Body),
        b"ensures" => Option::Some(GeneratedItemKind::Ensures),
        b"ok_if" => Option::Some(GeneratedItemKind::OkIf),
        b"exits" => Option::Some(GeneratedItemKind::Exits),
        b"invariant" => Option::Some(GeneratedItemKind::StructInvariant),
        b"model" => Option::Some(GeneratedItemKind::MainModel),
        _ => Option::None,
    }
}

/// Classifies `adds(..)` expander capability names.
fn classify_adds_kind(name: &str) -> Option<AddsKind> {
    match name.as_bytes() {
        b"impls" => Option::Some(AddsKind::Impls),
        b"Drop" => Option::Some(AddsKind::Drop),
        b"laws" => Option::Some(AddsKind::Laws),
        b"consts" => Option::Some(AddsKind::Consts),
        b"items" => Option::Some(AddsKind::Items),
        _ => Option::None,
    }
}

/// Emits a structured resolver diagnostic through `effect Diag`.
fn emit_resolve_diag(
    code: &str,
    severity: DiagSeverity,
    message: &str,
    help: Option<&str>,
) with Diag + Alloc {
    let help_owned = match help {
        Option::Some(h) => Option::Some(String::from_str(h)),
        Option::None => Option::None,
    };
    Diag::report(Diagnostic {
        code: String::from_str(code),
        severity,
        message: String::from_str(message),
        span: Option::None,
        obligation: Option::None,
        help: help_owned,
    });
}

/// Stateful resolver driving multi-pass module collection, import fixpoint, inner-attribute
/// resolution, and lexical body/clause resolution.
pub struct Resolver {
    krate: CrateId,
    prelude: PreludeTable,
    tactics: TacticScope,
    cfg: CfgEnv,
    next_def: u32,
    next_local: u32,
    next_hygiene: u32,
    ribs: Vec<Rib>,
    old_ctx: OldContext,
    file_sources: HashMap<FileId, String>,
    mod_scopes: Vec<ModScope>,
    mod_child_index: HashMap<(ModId, String), ModId>,
    assoc: AssocIndex,
    /// O(1)-indexed external dependency crate exports keyed by crate name (`"lang"`, `"std"`, ..).
    pub extern_crates: HashMap<String, ExternCrateScope>,
    extern_mod_defs: HashMap<DefId, (String, String)>,
    next_extern_crate: u32,
    next_extern_mod_def: u32,
    current_hygiene: HygieneMark,
    current_self_def: Option<DefId>,
}

impl Resolver {
    /// Ghost view of the crate being resolved (for `pub` contracts over private fields).
    pub ghost fn crate_id(&self) -> CrateId {
        self.krate
    }

    /// Ghost view of the active lexical rib stack depth.
    pub ghost fn rib_count(&self) -> usize {
        self.ribs.len()
    }

    /// Ghost view of the active `old(p)` context classification.
    pub ghost fn old_context(&self) -> OldContext {
        self.old_ctx
    }

    /// Creates a new `Resolver` for `krate` with the given prelude, `[proof] tactics` scope, and `cfg`.
    pub fn new(
        krate: CrateId,
        prelude: PreludeTable,
        tactics: TacticScope,
        cfg: CfgEnv,
    ) -> (r: Resolver) with Alloc
        ensures r.crate_id() == krate && r.rib_count() == 0usize && r.old_context() == OldContext::Normal
    {
        Resolver {
            krate,
            prelude,
            tactics,
            cfg,
            next_def: 0u32,
            next_local: 0u32,
            next_hygiene: 1u32,
            ribs: Vec::new(),
            old_ctx: OldContext::Normal,
            file_sources: HashMap::new(),
            mod_scopes: Vec::new(),
            mod_child_index: HashMap::new(),
            assoc: AssocIndex::new(),
            extern_crates: HashMap::new(),
            extern_mod_defs: HashMap::new(),
            next_extern_crate: 100u32,
            next_extern_mod_def: 1u32,
            current_hygiene: HygieneMark::ROOT,
            current_self_def: Option::None,
        }
    }

    /// Registers source text for `file` so span-backed identifiers, attributes, and `#[cfg]` literals
    /// resolve against their exact UTF-8 spellings.
    pub fn register_source(&mut self, file: FileId, source: String) with Alloc {
        let _ = self.file_sources.insert(file, source);
    }

    /// Registers a public `#[tactic] fn` in the `[proof] tactics` scope.
    pub fn register_tactic(&mut self, name: String, def: DefId) with Alloc {
        let _ = self.tactics.public_tactics.insert(name, def);
    }

    /// Sets the configured default tactic from `[proof]` in `tl.toml`.
    pub fn set_default_tactic(&mut self, def: DefId) {
        self.tactics.default_tactic = Option::Some(def);
    }

    /// Looks up a bare tactic name in the `[proof] tactics` crate scope.
    pub fn lookup_tactic(&self, name: &str) -> Option<DefId> with Alloc {
        match self.tactics.public_tactics.get(&String::from_str(name)) {
            Option::Some(d) => Option::Some(*d),
            Option::None => Option::None,
        }
    }

    /// Ensures external dependency crate `crate_name` exists in `self.extern_crates` with `krate`.
    pub fn register_extern_crate(&mut self, crate_name: &str, krate: CrateId) with Alloc {
        let key = String::from_str(crate_name);
        if !self.extern_crates.contains_key(&key) {
            let _ = self.extern_crates.insert(key, ExternCrateScope::new(krate));
        }
    }

    /// Registers an external dependency module path `mod_path` (`""` for crate root, `"a::b"` for
    /// nested modules) under `crate_name`, ensuring all ancestor modules exist and are linked as
    /// `DefKind::Mod` entries in their parent external module scopes.
    pub fn register_extern_mod(&mut self, crate_name: &str, mod_path: &str) with Alloc {
        let kkey = String::from_str(crate_name);
        let ext_krate = match self.extern_crates.get(&kkey) {
            Option::Some(ec) => ec.krate,
            Option::None => {
                let id = CrateId(self.next_extern_crate);
                self.next_extern_crate = self.next_extern_crate.wrapping_add(1u32);
                let _ = self.extern_crates.insert(kkey.clone(), ExternCrateScope::new(id));
                id
            }
        };
        if mod_path.is_empty() {
            return;
        }
        let bs = mod_path.as_bytes();
        let mut seg_start = 0usize;
        let mut parent_path = String::new();
        let mut cur_path = String::new();
        let mut i = 0usize;
        while i <= bs.len()
            decreases (bs.len() + 1usize) - i
        {
            let at_end = i == bs.len();
            let at_sep = !at_end && (i + 1usize) < bs.len() && bs[i] == b':' && bs[i + 1usize] == b':';
            if at_end || at_sep {
                if i > seg_start {
                    let seg_str = match mod_path.get(seg_start, i) {
                        Option::Some(s) => String::from_str(s),
                        Option::None => String::new(),
                    };
                    if !seg_str.is_empty() {
                        if !cur_path.is_empty() {
                            cur_path.push_str("::");
                        }
                        cur_path.push_str(seg_str.as_str());
                        let child_path_key = cur_path.clone();
                        let parent_path_key = parent_path.clone();
                        let mut need_mod_def = false;
                        self.extern_crates.update(&kkey, |ec| {
                            if !ec.mods.contains_key(&child_path_key) {
                                let _ = ec.mods.insert(child_path_key.clone(), ExternModScope::new());
                                need_mod_def = true;
                            }
                        });
                        if need_mod_def {
                            let md = DefId::new(ext_krate, self.next_extern_mod_def);
                            self.next_extern_mod_def = self.next_extern_mod_def.wrapping_add(1u32);
                            let _ = self.extern_mod_defs.insert(md, (kkey.clone(), child_path_key.clone()));
                            let entry = ScopeEntry {
                                res: Resolution::Def(DefKind::Mod, md),
                                vis: VisScope::Pub,
                                origin: BindingOrigin::LocalDecl,
                                span: Span::DUMMY,
                            };
                            self.extern_crates.update(&kkey, |ec| {
                                ec.mods.update_or_insert(parent_path_key.clone(), ExternModScope::new(), |ms| {
                                    ms.insert(Namespace::Type, seg_str.clone(), entry);
                                });
                            });
                        }
                        parent_path = cur_path.clone();
                    }
                }
                if at_sep {
                    i += 2usize;
                    seg_start = i;
                } else {
                    break;
                }
            } else {
                i += 1usize;
            }
        }
    }

    /// Registers an external binding in a specific `Namespace` under `crate_name::mod_path`.
    pub fn register_extern_binding_ns(
        &mut self,
        crate_name: &str,
        mod_path: &str,
        ns: Namespace,
        item_name: &str,
        entry: ScopeEntry,
    ) with Alloc {
        self.register_extern_mod(crate_name, mod_path);
        let kkey = String::from_str(crate_name);
        let mkey = String::from_str(mod_path);
        let ikey = String::from_str(item_name);
        if let Resolution::Def(DefKind::Mod, md) = entry.res {
            let mut full_child = String::from_str(mod_path);
            if !full_child.is_empty() {
                full_child.push_str("::");
            }
            full_child.push_str(item_name);
            let _ = self.extern_mod_defs.insert(md, (kkey.clone(), full_child));
        }
        self.extern_crates.update(&kkey, |ec| {
            ec.mods.update_or_insert(mkey.clone(), ExternModScope::new(), |ms| {
                ms.insert(ns, ikey.clone(), entry);
            });
        });
    }

    /// Registers an external binding under `crate_name::mod_path`, inferring its `Namespace` from
    /// `entry.res` (`Type`, `Value`, or `Attr`).
    pub fn register_extern_binding(
        &mut self,
        crate_name: &str,
        mod_path: &str,
        item_name: &str,
        entry: ScopeEntry,
    ) with Alloc {
        let ns = infer_namespace_for_res(entry.res);
        self.register_extern_binding_ns(crate_name, mod_path, ns, item_name, entry);
    }

    /// Registers an external associated member (enum variant, trait item, effect op, inherent method).
    pub fn register_extern_assoc(
        &mut self,
        owner: DefId,
        member_name: &str,
        kind: DefKind,
        member_def: DefId,
    ) with Alloc {
        self.assoc.insert_member(owner, String::from_str(member_name), kind, member_def);
    }

    /// Bulk-imports all module paths and declarations from an already-resolved dependency crate
    /// `ResolveMap` into `self.extern_crates` in O(M + D) time, preserving `VisScope` for
    /// cross-crate `VisScope::Pub` visibility checking.
    pub fn register_crate_exports(&mut self, crate_name: &str, ext_map: &ResolveMap) with Alloc {
        self.register_extern_crate(crate_name, ext_map.mod_tree.krate);
        let mcount = ext_map.mod_tree.nodes.len();
        let mut mod_paths: Vec<String> = Vec::with_capacity(mcount);
        for mi in 0usize..mcount {
            let node = &ext_map.mod_tree.nodes[mi];
            let p = if mi == 0usize {
                String::new()
            } else {
                match node.parent {
                    Option::Some(pid) => {
                        let pidx = pid.index() as usize;
                        if pidx < mod_paths.len() && !mod_paths[pidx].is_empty() {
                            let mut s = mod_paths[pidx].clone();
                            s.push_str("::");
                            s.push_str(node.name.as_str());
                            s
                        } else {
                            node.name.clone()
                        }
                    }
                    Option::None => node.name.clone(),
                }
            };
            self.register_extern_mod(crate_name, p.as_str());
            mod_paths.push(p);
        }
        for di in 0usize..ext_map.defs.len() {
            let d = &ext_map.defs[di];
            if d.name.is_empty() {
                continue;
            }
            let midx = d.def_mod.index() as usize;
            let mpath = if midx < mod_paths.len() {
                mod_paths[midx].as_str()
            } else {
                ""
            };
            let entry = ScopeEntry {
                res: Resolution::Def(d.kind, d.id),
                vis: d.vis,
                origin: BindingOrigin::LocalDecl,
                span: d.span,
            };
            self.register_extern_binding(crate_name, mpath, d.name.as_str(), entry);
        }
    }

    /// Extracts the unescaped identifier or literal text for `sp` from registered file sources.
    fn span_text(&self, sp: Span) -> String with Alloc {
        match self.file_sources.get(&sp.file) {
            Option::Some(src) => {
                let lo = sp.lo as usize;
                let hi = sp.hi as usize;
                if lo <= hi && hi <= src.len() {
                    match src.as_str().get(lo, hi) {
                        Option::Some(slice) => match slice.strip_prefix("r#") {
                            Option::Some(raw) => String::from_str(raw),
                            Option::None => String::from_str(slice),
                        },
                        Option::None => String::new(),
                    }
                } else {
                    String::new()
                }
            }
            Option::None => String::new(),
        }
    }

    /// Extracts unquoted string literal text from a `Span` (stripping surrounding `"`).
    fn span_str_lit(&self, sp: Span) -> String with Alloc {
        let raw = self.span_text(sp);
        let s = raw.as_str();
        let after_open = match s.strip_prefix("\"") {
            Option::Some(rest) => rest,
            Option::None => s,
        };
        let inner = match after_open.strip_suffix("\"") {
            Option::Some(rest) => rest,
            Option::None => after_open,
        };
        String::from_str(inner)
    }

    fn decl_ident_text(&self, ident: DeclIdent) -> (String, Span) with Alloc {
        match ident {
            DeclIdent::Ident(sp) => (self.span_text(sp), sp),
            DeclIdent::Splice(s) => match s {
                crate::parse::SpliceAst::Ident(sp) => (self.span_text(sp), sp),
                crate::parse::SpliceAst::Expr(_, sp) => (String::new(), sp),
            },
        }
    }

    fn path_seg_text(&self, seg: PathSegKind) -> (String, Span) with Alloc {
        match seg {
            PathSegKind::Ident(sp) => (self.span_text(sp), sp),
            PathSegKind::SelfLower(sp) => (String::from_str("self"), sp),
            PathSegKind::SelfUpper(sp) => (String::from_str("Self"), sp),
            PathSegKind::Super(sp) => (String::from_str("super"), sp),
            PathSegKind::Crate(sp) => (String::from_str("crate"), sp),
            PathSegKind::Label(sp) => (self.span_text(sp), sp),
        }
    }

    fn fresh_def(&mut self) -> DefId {
        let id = DefId::new(self.krate, self.next_def);
        self.next_def = self.next_def.wrapping_add(1u32);
        id
    }

    fn fresh_local(&mut self) -> LocalId {
        let id = LocalId(self.next_local);
        self.next_local = self.next_local.wrapping_add(1u32);
        id
    }

    fn fresh_hygiene(&mut self) -> HygieneMark {
        let mark = HygieneMark(self.next_hygiene);
        self.next_hygiene = self.next_hygiene.wrapping_add(1u32);
        mark
    }

    fn push_rib(&mut self, kind: RibKind) with Alloc {
        self.ribs.push(Rib { kind, bindings: HashMap::new() });
    }

    fn pop_rib(&mut self) {
        let _ = self.ribs.pop();
    }

    fn bind_in_top_rib(
        &mut self,
        name: String,
        res: Resolution,
        is_clause_label: bool,
    ) with Diag + Alloc {
        if name.is_empty() || self.ribs.len() == 0usize {
            return;
        }
        let mark = self.current_hygiene;
        if is_clause_label {
            if self.lookup_lexical(&name, mark).is_some() {
                emit_resolve_diag(
                    "label-shadows",
                    DiagSeverity::Error,
                    "clause or assert label shadows an in-scope parameter, result, local, or enclosing label",
                    Option::Some("rename this clause label to avoid shadowing"),
                );
            }
        }
        let top = self.ribs.len() - 1usize;
        self.ribs.update(top, |rib| {
            let _ = rib.bindings.insert((name, mark), res);
        });
    }

    fn lookup_lexical(&self, name: &String, mark: HygieneMark) -> Option<Resolution> with Alloc {
        let mut i = self.ribs.len();
        while i > 0usize
            decreases i
        {
            i -= 1usize;
            let rib = &self.ribs[i];
            match rib.bindings.get(&(name.clone(), mark)) {
                Option::Some(r) => return Option::Some(*r),
                Option::None => {
                    if mark != HygieneMark::ROOT {
                        match rib.bindings.get(&(name.clone(), HygieneMark::ROOT)) {
                            Option::Some(r) => return Option::Some(*r),
                            Option::None => {}
                        }
                    }
                }
            }
        }
        Option::None
    }

    fn lookup_local_label(&self, name: &String, mark: HygieneMark) -> Option<LocalId> with Alloc {
        let mut i = self.ribs.len();
        while i > 0usize
            decreases i
        {
            i -= 1usize;
            let rib = &self.ribs[i];
            match rib.bindings.get(&(name.clone(), mark)) {
                Option::Some(Resolution::ClauseLabel(lid)) => return Option::Some(*lid),
                _ => {}
            }
        }
        Option::None
    }

    fn prelude_entry(&self, ns: Namespace, name: &String) -> Option<ScopeEntry> {
        let tbl = match ns {
            Namespace::Type => &self.prelude.types,
            Namespace::Value => &self.prelude.values,
            Namespace::Attr => &self.prelude.attrs,
        };
        match tbl.get(name) {
            Option::Some(e) => Option::Some(*e),
            Option::None => Option::None,
        }
    }

    fn lookup_in_mod(
        &self,
        mod_tree: &ModTree,
        target_mod: ModId,
        from_mod: ModId,
        ns: Namespace,
        name: &String,
    ) -> LookupOutcome {
        let idx = target_mod.index() as usize;
        if idx >= self.mod_scopes.len() {
            return LookupOutcome::NotFound;
        }
        let scope = &self.mod_scopes[idx];
        let tbl = match ns {
            Namespace::Type => &scope.types,
            Namespace::Value => &scope.values,
            Namespace::Attr => &scope.attrs,
        };
        let direct = tbl.get_direct(name);
        let (g1, g2) = tbl.get_globs(name);
        let prelude = self.prelude_entry(ns, name);
        let outcome = select_namespace_binding(direct, g1, g2, prelude);
        match outcome {
            LookupOutcome::Found(entry) => {
                if (from_mod.index() as usize) < mod_tree.len()
                    && !mod_tree.is_visible_from(entry.vis, from_mod)
                {
                    LookupOutcome::Private(entry)
                } else {
                    LookupOutcome::Found(entry)
                }
            }
            other => other,
        }
    }

    /// Declares a module-level local item in `(mod_id, ns)`, checking direct local prelude
    /// shadowing (emitting `PreludeShadowWarning` + lint diagnostic) and duplicate names.
    fn declare_local_in_mod(
        &mut self,
        mod_id: ModId,
        ns: Namespace,
        name: String,
        def_id: DefId,
        res: Resolution,
        vis: VisScope,
        span: Span,
        map: &mut ResolveMap,
    ) with Diag + Alloc {
        if name.is_empty() {
            return;
        }
        let idx = mod_id.index() as usize;
        if idx >= self.mod_scopes.len() {
            return;
        }
        if self.prelude_entry(ns, &name).is_some() {
            map.prelude_shadows.push(PreludeShadowWarning {
                namespace: ns,
                def_id,
                span,
            });
            emit_resolve_diag(
                "prelude-shadow",
                DiagSeverity::Warning,
                "local declaration directly shadows a prelude item in this namespace",
                Option::Some("rename the item or qualify prelude references if unintended"),
            );
        }
        let entry = ScopeEntry {
            res,
            vis,
            origin: BindingOrigin::LocalDecl,
            span,
        };
        let mut inserted = true;
        self.mod_scopes.update(idx, |sc| {
            inserted = match ns {
                Namespace::Type => sc.types.insert_direct(name, entry),
                Namespace::Value => sc.values.insert_direct(name, entry),
                Namespace::Attr => sc.attrs.insert_direct(name, entry),
            };
        });
        if !inserted {
            emit_resolve_diag(
                "duplicate-def",
                DiagSeverity::Error,
                "duplicate item name in the same module namespace",
                Option::Some("rename one of the conflicting declarations"),
            );
        }
    }

    /// Converts surface `VisAst` into canonical `VisScope`, refusing `pub(super)` and `pub(in ..)`.
    fn lower_vis(&self, vis: &VisAst, def_mod: ModId) -> VisScope with Diag + Alloc {
        match vis {
            VisAst::Private => VisScope::Private(def_mod),
            VisAst::Pub(_) => VisScope::Pub,
            VisAst::PubCrate(_) => VisScope::Crate(self.krate),
            VisAst::PubSuper(_) => {
                emit_resolve_diag(
                    "invalid-vis",
                    DiagSeverity::Error,
                    "`pub(super)` is not part of Tactile's three-level visibility model",
                    Option::Some("use `pub(crate)`, `pub`, or module-private visibility"),
                );
                VisScope::Crate(self.krate)
            }
            VisAst::PubIn(_, _) => {
                emit_resolve_diag(
                    "invalid-vis",
                    DiagSeverity::Error,
                    "`pub(in ..)` is not part of Tactile's three-level visibility model",
                    Option::Some("use `pub(crate)`, `pub`, or module-private visibility"),
                );
                VisScope::Crate(self.krate)
            }
        }
    }

    /// Converts surface `OpenAst` into `OpenScope`, enforcing `open_within_vis` and ghost defaults.
    fn lower_open(
        &self,
        open_ast: OpenAst,
        is_ghost_fn: bool,
        is_law: bool,
        vis: VisScope,
        def_mod: ModId,
    ) -> OpenScope with Diag + Alloc {
        let scope = match open_ast {
            OpenAst::None => {
                if is_law {
                    OpenScope::Closed
                } else {
                    default_open_scope(is_ghost_fn, def_mod)
                }
            }
            OpenAst::Bare(_) => {
                if is_law {
                    emit_resolve_diag(
                        "open-law",
                        DiagSeverity::Error,
                        "laws are always closed and cannot carry `open`",
                        Option::Some("remove `open` from the `law` item"),
                    );
                    OpenScope::Closed
                } else if is_ghost_fn {
                    emit_resolve_diag(
                        "open-ghost-fn",
                        DiagSeverity::Error,
                        "`ghost fn` is already module-open by default",
                        Option::Some("delete bare `open`, or widen to `open(crate)` or `open(pub)`"),
                    );
                    OpenScope::Mod(def_mod)
                } else {
                    OpenScope::Mod(def_mod)
                }
            }
            OpenAst::Crate(_) => OpenScope::Crate(self.krate),
            OpenAst::Pub(_) => OpenScope::Pub,
        };
        if !open_within_vis(scope, vis) {
            emit_resolve_diag(
                "open-exceeds-vis",
                DiagSeverity::Error,
                "`open` transparency scope cannot be wider than item visibility",
                Option::Some("widen item visibility or narrow `open(..)`"),
            );
        }
        scope
    }

    /// Evaluates a `#[cfg(..)]` predicate expression bounded by `limit`.
    fn eval_cfg_expr(&self, arena: &AstArena, expr_id: ExprId, limit: u32) -> bool with Diag + Alloc
        decreases limit
    {
        if limit == 0u32 {
            return false;
        }
        match arena.exprs.get(expr_id) {
            Option::None => false,
            Option::Some(expr) => match &expr.kind {
                ExprKind::Path(tp) => {
                    if tp.segs.len() == 1usize {
                        let (name, _) = self.path_seg_text(tp.segs[0usize].kind);
                        if name.as_str() == "test" {
                            return self.cfg.is_test;
                        }
                    }
                    false
                }
                ExprKind::Call { callee, args } => {
                    let head_name = match arena.exprs.get(*callee) {
                        Option::Some(ce) => match &ce.kind {
                            ExprKind::Path(tp) => {
                                if tp.segs.len() == 1usize {
                                    let (n, _) = self.path_seg_text(tp.segs[0usize].kind);
                                    n
                                } else {
                                    String::new()
                                }
                            }
                            _ => String::new(),
                        },
                        Option::None => String::new(),
                    };
                    match head_name.as_bytes() {
                        b"all" => {
                            for i in 0usize..args.len() {
                                if !self.eval_cfg_expr(arena, args[i].expr, limit - 1u32) {
                                    return false;
                                }
                            }
                            true
                        }
                        b"any" => {
                            for i in 0usize..args.len() {
                                if self.eval_cfg_expr(arena, args[i].expr, limit - 1u32) {
                                    return true;
                                }
                            }
                            false
                        }
                        b"not" => {
                            if args.len() == 1usize {
                                !self.eval_cfg_expr(arena, args[0usize].expr, limit - 1u32)
                            } else {
                                emit_resolve_diag(
                                    "cfg-arity",
                                    DiagSeverity::Error,
                                    "`cfg(not(..))` takes exactly one predicate",
                                    Option::None,
                                );
                                false
                            }
                        }
                        _ => false,
                    }
                }
                ExprKind::Binary { op: crate::parse::BinOp::Eq, lhs, rhs } => {
                    let key = match arena.exprs.get(*lhs) {
                        Option::Some(le) => match &le.kind {
                            ExprKind::Path(tp) => {
                                if tp.segs.len() == 1usize {
                                    let (n, _) = self.path_seg_text(tp.segs[0usize].kind);
                                    n
                                } else {
                                    String::new()
                                }
                            }
                            _ => String::new(),
                        },
                        Option::None => String::new(),
                    };
                    let val = match arena.exprs.get(*rhs) {
                        Option::Some(re) => match &re.kind {
                            ExprKind::Lit(LitAst::Str(sp)) => self.span_str_lit(*sp),
                            _ => String::new(),
                        },
                        Option::None => String::new(),
                    };
                    match key.as_bytes() {
                        b"target_arch" => val.as_str() == self.cfg.target_arch.as_str(),
                        b"target_os" => val.as_str() == self.cfg.target_os.as_str(),
                        _ => false,
                    }
                }
                _ => false,
            },
        }
    }

    /// Evaluates a `#[cfg(..)]` attribute against `self.cfg`.
    pub fn eval_cfg(
        &self,
        arena: &AstArena,
        attr: AttrId,
    ) -> (active: bool) with Diag + Alloc
        ensures active || !active
    {
        match arena.attrs.get(attr) {
            Option::None => true,
            Option::Some(a) => match &a.args {
                Option::None => {
                    emit_resolve_diag(
                        "cfg-empty",
                        DiagSeverity::Error,
                        "`#[cfg(..)]` requires a configuration predicate",
                        Option::Some("write `#[cfg(test)]`, `#[cfg(target_arch = \"aarch64\")]`, or `#[cfg(target_os = \"linux\")]`"),
                    );
                    false
                }
                Option::Some(args) => {
                    if args.len() == 0usize {
                        return false;
                    }
                    for i in 0usize..args.len() {
                        let ok = match &args[i] {
                            AttrArgAst::Pos(eid) => self.eval_cfg_expr(arena, *eid, 16u32),
                            AttrArgAst::Named { name, value, span: _ } => {
                                let k = self.span_text(*name);
                                let v = match arena.exprs.get(*value) {
                                    Option::Some(ve) => match &ve.kind {
                                        ExprKind::Lit(LitAst::Str(sp)) => self.span_str_lit(*sp),
                                        _ => String::new(),
                                    },
                                    Option::None => String::new(),
                                };
                                match k.as_bytes() {
                                    b"target_arch" => v.as_str() == self.cfg.target_arch.as_str(),
                                    b"target_os" => v.as_str() == self.cfg.target_os.as_str(),
                                    _ => {
                                        emit_resolve_diag(
                                            "cfg-unknown-key",
                                            DiagSeverity::Error,
                                            "unknown `#[cfg(..)]` key (only `target_arch`, `target_os`, and `test` are valid)",
                                            Option::None,
                                        );
                                        false
                                    }
                                }
                            }
                        };
                        if !ok {
                            return false;
                        }
                    }
                    true
                }
            },
        }
    }

    /// Checks whether all `#[cfg(..)]` attributes in `attrs` evaluate to `true`.
    fn item_cfg_active(&self, arena: &AstArena, attrs: IdRange<AttrAst>) -> bool with Diag + Alloc {
        for i in 0u32..attrs.len() {
            let aid = attrs.at(i);
            match arena.attrs.get(aid) {
                Option::Some(a) => {
                    if a.path.segs.len() == 1usize {
                        let (seg, _) = self.path_seg_text(a.path.segs[0usize]);
                        if seg.as_str() == "cfg" && !self.eval_cfg(arena, aid) {
                            return false;
                        }
                    }
                }
                Option::None => {}
            }
        }
        true
    }

    /// Pass 1 helper: collects items and builds module subtrees for `mod_id`.
    fn collect_mod_tree(
        &mut self,
        mod_id: ModId,
        item_range: IdRange<crate::parse::Item>,
        inner_attrs: IdRange<AttrAst>,
        files: &[AstFile],
        next_file_idx: &mut usize,
        arena: &AstArena,
        map: &mut ResolveMap,
        limit: u32,
    ) with Diag + Alloc
        decreases limit
    {
        if limit == 0u32 {
            return;
        }
        let midx = mod_id.index() as usize;
        if midx < self.mod_scopes.len() {
            self.mod_scopes.update(midx, |sc| {
                for a in 0u32..inner_attrs.len() {
                    sc.inner_attrs.push(inner_attrs.at(a));
                }
            });
        }
        for i in 0u32..item_range.len() {
            let iid = item_range.at(i);
            match arena.items.get(iid) {
                Option::None => {}
                Option::Some(it) => {
                    if !self.item_cfg_active(arena, it.meta.attrs) {
                        continue;
                    }
                    if midx < self.mod_scopes.len() {
                        self.mod_scopes.update(midx, |sc| {
                            sc.items.push(iid);
                        });
                    }
                    match &it.kind {
                        ItemKind::Mod(m) => {
                            let (mname, mspan) = self.decl_ident_text(m.name);
                            if mname.as_str() == "mod" {
                                emit_resolve_diag(
                                    "mod-tl-layout",
                                    DiagSeverity::Error,
                                    "module file layout `m/mod.tl` is forbidden in Tactile",
                                    Option::Some("place module `m` at `m.tl` with children under `m/`"),
                                );
                            }
                            let vis = self.lower_vis(&it.mods.vis, mod_id);
                            let (child_file, is_inline) = match &m.inline_body {
                                Option::Some(_) => (map.mod_tree.nodes[midx].file, true),
                                Option::None => {
                                    if *next_file_idx < files.len() {
                                        let f = files[*next_file_idx].file;
                                        *next_file_idx += 1usize;
                                        (f, false)
                                    } else {
                                        (map.mod_tree.nodes[midx].file, false)
                                    }
                                }
                            };
                            let child_mod = map.mod_tree.add_child(
                                mod_id,
                                mname.clone(),
                                child_file,
                                is_inline,
                                vis,
                            );
                            let _ = self.mod_child_index.insert((mod_id, mname.clone()), child_mod);
                            self.mod_scopes.push(ModScope::new(child_mod));
                            let mod_def = self.fresh_def();
                            let _ = map.item_defs.insert(iid, mod_def);
                            let _ = self.assoc.mod_defs.insert(mod_def, child_mod);
                            map.defs.push(DefInfo {
                                id: mod_def,
                                kind: DefKind::Mod,
                                def_mod: mod_id,
                                name: mname.clone(),
                                vis,
                                open_scope: OpenScope::Closed,
                                is_ghost: false,
                                is_linear: false,
                                span: mspan,
                                expander_adds: Vec::new(),
                                lang_key: Option::None,
                            });
                            self.declare_local_in_mod(
                                mod_id,
                                Namespace::Type,
                                mname,
                                mod_def,
                                Resolution::Def(DefKind::Mod, mod_def),
                                vis,
                                mspan,
                                map,
                            );
                            match &m.inline_body {
                                Option::Some(body) => {
                                    self.collect_mod_tree(
                                        child_mod,
                                        body.items,
                                        body.inner_attrs,
                                        files,
                                        next_file_idx,
                                        arena,
                                        map,
                                        limit - 1u32,
                                    );
                                }
                                Option::None => {
                                    if *next_file_idx > 0usize && (*next_file_idx - 1usize) < files.len() {
                                        let fi = *next_file_idx - 1usize;
                                        if files[fi].file == child_file && fi > 0usize {
                                            self.collect_mod_tree(
                                                child_mod,
                                                files[fi].items,
                                                files[fi].inner_attrs,
                                                files,
                                                next_file_idx,
                                                arena,
                                                map,
                                                limit - 1u32,
                                            );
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
    }

    /// Extracts `#[lang("key")]`, `#[attribute(name, adds(..))]`, and `#[tactic]` metadata on an item.
    fn inspect_item_attrs(
        &self,
        arena: &AstArena,
        attrs: IdRange<AttrAst>,
    ) -> (Option<String>, Option<(String, Vec<AddsKind>)>, bool) with Diag + Alloc {
        let mut lang_key: Option<String> = Option::None;
        let mut attr_decl: Option<(String, Vec<AddsKind>)> = Option::None;
        let mut is_tactic = false;
        for i in 0u32..attrs.len() {
            let aid = attrs.at(i);
            match arena.attrs.get(aid) {
                Option::None => {}
                Option::Some(a) => {
                    if a.path.segs.len() != 1usize {
                        continue;
                    }
                    let (aname, _) = self.path_seg_text(a.path.segs[0usize]);
                    match classify_builtin_attr(aname.as_bytes()) {
                        Option::Some(BuiltinAttr::Lang) => {
                            match &a.args {
                                Option::Some(args) => {
                                    if args.len() >= 1usize {
                                        match &args[0usize] {
                                            AttrArgAst::Pos(eid) => match arena.exprs.get(*eid) {
                                                Option::Some(e) => match &e.kind {
                                                    ExprKind::Lit(LitAst::Str(sp)) => {
                                                        let key = self.span_str_lit(*sp);
                                                        if !lang_attr_allowed_in_crate(
                                                            self.krate,
                                                            key.as_bytes(),
                                                        ) {
                                                            emit_resolve_diag(
                                                                "lang-crate",
                                                                DiagSeverity::Error,
                                                                "`#[lang(..)]` item declared outside its permitted crate (`lang` or `door`)",
                                                                Option::None,
                                                            );
                                                        }
                                                        lang_key = Option::Some(key);
                                                    }
                                                    _ => {}
                                                },
                                                Option::None => {}
                                            },
                                            _ => {}
                                        }
                                    }
                                }
                                Option::None => {}
                            }
                        }
                        Option::Some(BuiltinAttr::Tactic) => {
                            is_tactic = true;
                        }
                        Option::Some(BuiltinAttr::Attribute) => {
                            match &a.args {
                                Option::Some(args) => {
                                    if args.len() >= 1usize {
                                        let mut declared_name = String::new();
                                        let mut adds: Vec<AddsKind> = Vec::new();
                                        match &args[0usize] {
                                            AttrArgAst::Pos(eid) => match arena.exprs.get(*eid) {
                                                Option::Some(e) => match &e.kind {
                                                    ExprKind::Path(tp) => {
                                                        if tp.segs.len() == 1usize {
                                                            let (n, _) = self.path_seg_text(tp.segs[0usize].kind);
                                                            declared_name = n;
                                                        }
                                                    }
                                                    _ => {}
                                                },
                                                Option::None => {}
                                            },
                                            _ => {}
                                        }
                                        for j in 1usize..args.len() {
                                            match &args[j] {
                                                AttrArgAst::Pos(eid) => match arena.exprs.get(*eid) {
                                                    Option::Some(e) => match &e.kind {
                                                        ExprKind::Call { callee: _, args: add_args } => {
                                                            for k in 0usize..add_args.len() {
                                                                match arena.exprs.get(add_args[k].expr) {
                                                                    Option::Some(ae) => match &ae.kind {
                                                                        ExprKind::Path(tp) => {
                                                                            if tp.segs.len() == 1usize {
                                                                                let (ak, _) = self.path_seg_text(tp.segs[0usize].kind);
                                                                                match classify_adds_kind(ak.as_str()) {
                                                                                    Option::Some(kind) => adds.push(kind),
                                                                                    Option::None => {}
                                                                                }
                                                                            }
                                                                        }
                                                                        _ => {}
                                                                    },
                                                                    Option::None => {}
                                                                }
                                                            }
                                                        }
                                                        _ => {}
                                                    },
                                                    Option::None => {}
                                                },
                                                _ => {}
                                            }
                                        }
                                        if !declared_name.is_empty() {
                                            attr_decl = Option::Some((declared_name, adds));
                                        }
                                    }
                                }
                                Option::None => {}
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
        (lang_key, attr_decl, is_tactic)
    }

    /// Pass 2: collects all module-level declarations, enum variants, trait/effect/impl members,
    /// `#[lang(..)]` entries, library `#[attribute(..)]` entries, and pending `use` items.
    fn collect_declarations(
        &mut self,
        arena: &AstArena,
        map: &mut ResolveMap,
        pending_uses: &mut Vec<PendingUse>,
    ) with Diag + Alloc {
        let mod_count = self.mod_scopes.len();
        for midx in 0usize..mod_count {
            let mod_id = self.mod_scopes[midx].mod_id;
            let mut items_copy: Vec<ItemId> = Vec::with_capacity(self.mod_scopes[midx].items.len());
            for j in 0usize..self.mod_scopes[midx].items.len() {
                items_copy.push(self.mod_scopes[midx].items[j]);
            }
            for j in 0usize..items_copy.len() {
                let iid = items_copy[j];
                match arena.items.get(iid) {
                    Option::None => {}
                    Option::Some(it) => {
                        let vis = self.lower_vis(&it.mods.vis, mod_id);
                        let is_ghost = it.mods.ghost_span.is_some();
                        let is_linear = it.mods.linear_span.is_some();
                        let (lang_key, attr_decl, is_tactic) = self.inspect_item_attrs(arena, it.meta.attrs);
                        match &it.kind {
                            ItemKind::Mod(_) => {}
                            ItemKind::Use(_) => {
                                pending_uses.push(PendingUse {
                                    mod_id,
                                    item_id: iid,
                                    vis,
                                    settled: false,
                                });
                            }
                            ItemKind::Fn(f) => {
                                let (name, sp) = self.decl_ident_text(f.name);
                                let open_scope = self.lower_open(it.mods.open_mod, is_ghost, false, vis, mod_id);
                                let def_id = self.fresh_def();
                                let _ = map.item_defs.insert(iid, def_id);
                                let (kind, adds) = match &attr_decl {
                                    Option::Some((_, a)) => (DefKind::AttrExpander, a.clone()),
                                    Option::None => (DefKind::Fn, Vec::new()),
                                };
                                if is_tactic && vis == VisScope::Pub && !name.is_empty() {
                                    let _ = self.tactics.public_tactics.insert(name.clone(), def_id);
                                }
                                match &lang_key {
                                    Option::Some(lk) => {
                                        let _ = map.lang_items.insert(lk.clone(), def_id);
                                    }
                                    Option::None => {}
                                }
                                map.defs.push(DefInfo {
                                    id: def_id,
                                    kind,
                                    def_mod: mod_id,
                                    name: name.clone(),
                                    vis,
                                    open_scope,
                                    is_ghost,
                                    is_linear,
                                    span: sp,
                                    expander_adds: adds,
                                    lang_key,
                                });
                                self.declare_local_in_mod(
                                    mod_id,
                                    Namespace::Value,
                                    name,
                                    def_id,
                                    Resolution::Def(kind, def_id),
                                    vis,
                                    sp,
                                    map,
                                );
                                match attr_decl {
                                    Option::Some((aname, _)) => {
                                        self.declare_local_in_mod(
                                            mod_id,
                                            Namespace::Attr,
                                            aname,
                                            def_id,
                                            Resolution::Def(DefKind::AttrExpander, def_id),
                                            vis,
                                            sp,
                                            map,
                                        );
                                    }
                                    Option::None => {}
                                }
                            }
                            ItemKind::AsmFn(f) => {
                                let (name, sp) = self.decl_ident_text(f.name);
                                let def_id = self.fresh_def();
                                let _ = map.item_defs.insert(iid, def_id);
                                map.defs.push(DefInfo {
                                    id: def_id,
                                    kind: DefKind::AsmFn,
                                    def_mod: mod_id,
                                    name: name.clone(),
                                    vis,
                                    open_scope: OpenScope::Closed,
                                    is_ghost: false,
                                    is_linear: false,
                                    span: sp,
                                    expander_adds: Vec::new(),
                                    lang_key,
                                });
                                self.declare_local_in_mod(
                                    mod_id,
                                    Namespace::Value,
                                    name,
                                    def_id,
                                    Resolution::Def(DefKind::AsmFn, def_id),
                                    vis,
                                    sp,
                                    map,
                                );
                            }
                            ItemKind::Law(l) => {
                                let (name, sp) = self.decl_ident_text(l.name);
                                let open_scope = self.lower_open(it.mods.open_mod, true, true, vis, mod_id);
                                let def_id = self.fresh_def();
                                let _ = map.item_defs.insert(iid, def_id);
                                map.defs.push(DefInfo {
                                    id: def_id,
                                    kind: DefKind::Law,
                                    def_mod: mod_id,
                                    name: name.clone(),
                                    vis,
                                    open_scope,
                                    is_ghost: true,
                                    is_linear: false,
                                    span: sp,
                                    expander_adds: Vec::new(),
                                    lang_key,
                                });
                                self.declare_local_in_mod(
                                    mod_id,
                                    Namespace::Value,
                                    name,
                                    def_id,
                                    Resolution::Def(DefKind::Law, def_id),
                                    vis,
                                    sp,
                                    map,
                                );
                            }
                            ItemKind::Struct(s) => {
                                let (name, sp) = self.decl_ident_text(s.name);
                                let def_id = self.fresh_def();
                                let _ = map.item_defs.insert(iid, def_id);
                                let def_kind = match &attr_decl {
                                    Option::Some(_) => DefKind::LibraryAttr,
                                    Option::None => DefKind::Struct,
                                };
                                match &lang_key {
                                    Option::Some(lk) => {
                                        let _ = map.lang_items.insert(lk.clone(), def_id);
                                    }
                                    Option::None => {}
                                }
                                map.defs.push(DefInfo {
                                    id: def_id,
                                    kind: def_kind,
                                    def_mod: mod_id,
                                    name: name.clone(),
                                    vis,
                                    open_scope: OpenScope::Closed,
                                    is_ghost,
                                    is_linear,
                                    span: sp,
                                    expander_adds: Vec::new(),
                                    lang_key,
                                });
                                self.declare_local_in_mod(
                                    mod_id,
                                    Namespace::Type,
                                    name.clone(),
                                    def_id,
                                    Resolution::Def(def_kind, def_id),
                                    vis,
                                    sp,
                                    map,
                                );
                                match &s.body {
                                    StructBodyAst::Unit | StructBodyAst::Tuple(_) => {
                                        self.declare_local_in_mod(
                                            mod_id,
                                            Namespace::Value,
                                            name,
                                            def_id,
                                            Resolution::Def(def_kind, def_id),
                                            vis,
                                            sp,
                                            map,
                                        );
                                    }
                                    StructBodyAst::Record(fields) => {
                                        for fi in 0usize..fields.len() {
                                            match &fields[fi] {
                                                FieldDeclAst::Field {
                                                    meta: _,
                                                    vis: fvis,
                                                    is_ghost: fg,
                                                    name: fname,
                                                    ty: _,
                                                    span: fsp,
                                                } => {
                                                    let (fnm, _) = self.decl_ident_text(*fname);
                                                    let fid = self.fresh_def();
                                                    let fv = self.lower_vis(fvis, mod_id);
                                                    map.defs.push(DefInfo {
                                                        id: fid,
                                                        kind: DefKind::Field,
                                                        def_mod: mod_id,
                                                        name: fnm.clone(),
                                                        vis: fv,
                                                        open_scope: OpenScope::Closed,
                                                        is_ghost: *fg,
                                                        is_linear: false,
                                                        span: *fsp,
                                                        expander_adds: Vec::new(),
                                                        lang_key: Option::None,
                                                    });
                                                    self.assoc.insert_member(def_id, fnm, DefKind::Field, fid);
                                                }
                                                FieldDeclAst::Splice(_) => {}
                                            }
                                        }
                                    }
                                }
                                match attr_decl {
                                    Option::Some((aname, _)) => {
                                        self.declare_local_in_mod(
                                            mod_id,
                                            Namespace::Attr,
                                            aname,
                                            def_id,
                                            Resolution::Def(DefKind::LibraryAttr, def_id),
                                            vis,
                                            sp,
                                            map,
                                        );
                                    }
                                    Option::None => {}
                                }
                            }
                            ItemKind::Enum(en) => {
                                let (name, sp) = self.decl_ident_text(en.name);
                                let def_id = self.fresh_def();
                                let _ = map.item_defs.insert(iid, def_id);
                                match &lang_key {
                                    Option::Some(lk) => {
                                        let _ = map.lang_items.insert(lk.clone(), def_id);
                                    }
                                    Option::None => {}
                                }
                                map.defs.push(DefInfo {
                                    id: def_id,
                                    kind: DefKind::Enum,
                                    def_mod: mod_id,
                                    name: name.clone(),
                                    vis,
                                    open_scope: OpenScope::Closed,
                                    is_ghost,
                                    is_linear,
                                    span: sp,
                                    expander_adds: Vec::new(),
                                    lang_key,
                                });
                                self.declare_local_in_mod(
                                    mod_id,
                                    Namespace::Type,
                                    name,
                                    def_id,
                                    Resolution::Def(DefKind::Enum, def_id),
                                    vis,
                                    sp,
                                    map,
                                );
                                let mut vlist: Vec<(String, DefId)> = Vec::with_capacity(en.variants.len());
                                for vi in 0usize..en.variants.len() {
                                    let v = &en.variants[vi];
                                    let (vname, vsp) = self.decl_ident_text(v.name);
                                    let vid = self.fresh_def();
                                    map.defs.push(DefInfo {
                                        id: vid,
                                        kind: DefKind::Variant,
                                        def_mod: mod_id,
                                        name: vname.clone(),
                                        vis,
                                        open_scope: OpenScope::Closed,
                                        is_ghost,
                                        is_linear,
                                        span: vsp,
                                        expander_adds: Vec::new(),
                                        lang_key: Option::None,
                                    });
                                    self.assoc.insert_member(def_id, vname.clone(), DefKind::Variant, vid);
                                    vlist.push((vname, vid));
                                }
                                let _ = self.assoc.enum_variants.insert(def_id, vlist);
                            }
                            ItemKind::TypeAlias(ta) => {
                                let (name, sp) = self.decl_ident_text(ta.name);
                                let def_id = self.fresh_def();
                                let _ = map.item_defs.insert(iid, def_id);
                                let dk = match ta.aliased {
                                    Option::Some(_) => DefKind::TypeAlias,
                                    Option::None => DefKind::PrimType,
                                };
                                match &lang_key {
                                    Option::Some(lk) => {
                                        let _ = map.lang_items.insert(lk.clone(), def_id);
                                    }
                                    Option::None => {}
                                }
                                map.defs.push(DefInfo {
                                    id: def_id,
                                    kind: dk,
                                    def_mod: mod_id,
                                    name: name.clone(),
                                    vis,
                                    open_scope: OpenScope::Closed,
                                    is_ghost,
                                    is_linear,
                                    span: sp,
                                    expander_adds: Vec::new(),
                                    lang_key,
                                });
                                self.declare_local_in_mod(
                                    mod_id,
                                    Namespace::Type,
                                    name,
                                    def_id,
                                    Resolution::Def(dk, def_id),
                                    vis,
                                    sp,
                                    map,
                                );
                            }
                            ItemKind::Trait(tr) => {
                                let (name, sp) = self.decl_ident_text(tr.name);
                                let def_id = self.fresh_def();
                                let _ = map.item_defs.insert(iid, def_id);
                                match &lang_key {
                                    Option::Some(lk) => {
                                        let _ = map.lang_items.insert(lk.clone(), def_id);
                                    }
                                    Option::None => {}
                                }
                                map.defs.push(DefInfo {
                                    id: def_id,
                                    kind: DefKind::Trait,
                                    def_mod: mod_id,
                                    name: name.clone(),
                                    vis,
                                    open_scope: OpenScope::Closed,
                                    is_ghost,
                                    is_linear: false,
                                    span: sp,
                                    expander_adds: Vec::new(),
                                    lang_key,
                                });
                                self.declare_local_in_mod(
                                    mod_id,
                                    Namespace::Type,
                                    name,
                                    def_id,
                                    Resolution::Def(DefKind::Trait, def_id),
                                    vis,
                                    sp,
                                    map,
                                );
                                for mi in 0usize..tr.members.len() {
                                    let mem = &tr.members[mi];
                                    let (mname, msp, mkind, mghost) = match &mem.kind {
                                        TraitMemberKind::Fn(f) => {
                                            let (n, s) = self.decl_ident_text(f.name);
                                            (n, s, DefKind::Fn, mem.mods.ghost_span.is_some())
                                        }
                                        TraitMemberKind::Law(l) => {
                                            let (n, s) = self.decl_ident_text(l.name);
                                            (n, s, DefKind::Law, true)
                                        }
                                        TraitMemberKind::AssocType { name: an, .. } => {
                                            let (n, s) = self.decl_ident_text(*an);
                                            (n, s, DefKind::AssocType, mem.mods.ghost_span.is_some())
                                        }
                                        TraitMemberKind::AssocConst { name: an, .. } => {
                                            let (n, s) = self.decl_ident_text(*an);
                                            (n, s, DefKind::AssocConst, mem.mods.ghost_span.is_some())
                                        }
                                        TraitMemberKind::AssocEffect { name: an } => {
                                            let (n, s) = self.decl_ident_text(*an);
                                            (n, s, DefKind::AssocEffect, false)
                                        }
                                    };
                                    let mid = self.fresh_def();
                                    map.defs.push(DefInfo {
                                        id: mid,
                                        kind: mkind,
                                        def_mod: mod_id,
                                        name: mname.clone(),
                                        vis,
                                        open_scope: OpenScope::Closed,
                                        is_ghost: mghost,
                                        is_linear: false,
                                        span: msp,
                                        expander_adds: Vec::new(),
                                        lang_key: Option::None,
                                    });
                                    self.assoc.insert_member(def_id, mname, mkind, mid);
                                }
                            }
                            ItemKind::Effect(ef) => {
                                let (name, sp) = self.decl_ident_text(ef.name);
                                let def_id = self.fresh_def();
                                let _ = map.item_defs.insert(iid, def_id);
                                match &lang_key {
                                    Option::Some(lk) => {
                                        let _ = map.lang_items.insert(lk.clone(), def_id);
                                    }
                                    Option::None => {}
                                }
                                map.defs.push(DefInfo {
                                    id: def_id,
                                    kind: DefKind::Effect,
                                    def_mod: mod_id,
                                    name: name.clone(),
                                    vis,
                                    open_scope: OpenScope::Closed,
                                    is_ghost: false,
                                    is_linear: false,
                                    span: sp,
                                    expander_adds: Vec::new(),
                                    lang_key,
                                });
                                self.declare_local_in_mod(
                                    mod_id,
                                    Namespace::Type,
                                    name,
                                    def_id,
                                    Resolution::Def(DefKind::Effect, def_id),
                                    vis,
                                    sp,
                                    map,
                                );
                                for mi in 0usize..ef.members.len() {
                                    match &ef.members[mi].kind {
                                        EffectMemberKind::Op(op) => {
                                            if op.generics.len() > 0usize {
                                                emit_resolve_diag(
                                                    "generic-effect-op",
                                                    DiagSeverity::Error,
                                                    "effect operations cannot declare generic parameters",
                                                    Option::Some("parameterize the enclosing `effect` or wrap in a generic `fn`"),
                                                );
                                            }
                                            let (oname, osp) = self.decl_ident_text(op.name);
                                            let oid = self.fresh_def();
                                            map.defs.push(DefInfo {
                                                id: oid,
                                                kind: DefKind::EffectOp,
                                                def_mod: mod_id,
                                                name: oname.clone(),
                                                vis,
                                                open_scope: OpenScope::Closed,
                                                is_ghost: false,
                                                is_linear: false,
                                                span: osp,
                                                expander_adds: Vec::new(),
                                                lang_key: Option::None,
                                            });
                                            self.assoc.insert_member(def_id, oname, DefKind::EffectOp, oid);
                                        }
                                        EffectMemberKind::GhostFn { vis: _, open_mod, func } => {
                                            let (gname, gsp) = self.decl_ident_text(func.name);
                                            let gid = self.fresh_def();
                                            let os = self.lower_open(*open_mod, true, false, vis, mod_id);
                                            map.defs.push(DefInfo {
                                                id: gid,
                                                kind: DefKind::Fn,
                                                def_mod: mod_id,
                                                name: gname.clone(),
                                                vis,
                                                open_scope: os,
                                                is_ghost: true,
                                                is_linear: false,
                                                span: gsp,
                                                expander_adds: Vec::new(),
                                                lang_key: Option::None,
                                            });
                                            self.assoc.insert_member(def_id, gname, DefKind::Fn, gid);
                                        }
                                    }
                                }
                            }
                            ItemKind::EffectAlias(ea) => {
                                let (name, sp) = self.decl_ident_text(ea.name);
                                let def_id = self.fresh_def();
                                let _ = map.item_defs.insert(iid, def_id);
                                map.defs.push(DefInfo {
                                    id: def_id,
                                    kind: DefKind::EffectAlias,
                                    def_mod: mod_id,
                                    name: name.clone(),
                                    vis,
                                    open_scope: OpenScope::Closed,
                                    is_ghost: false,
                                    is_linear: false,
                                    span: sp,
                                    expander_adds: Vec::new(),
                                    lang_key,
                                });
                                self.declare_local_in_mod(
                                    mod_id,
                                    Namespace::Type,
                                    name,
                                    def_id,
                                    Resolution::Def(DefKind::EffectAlias, def_id),
                                    vis,
                                    sp,
                                    map,
                                );
                            }
                            ItemKind::Const(c) => {
                                let (name, sp) = self.decl_ident_text(c.name);
                                let def_id = self.fresh_def();
                                let _ = map.item_defs.insert(iid, def_id);
                                map.defs.push(DefInfo {
                                    id: def_id,
                                    kind: DefKind::Const,
                                    def_mod: mod_id,
                                    name: name.clone(),
                                    vis,
                                    open_scope: OpenScope::Closed,
                                    is_ghost,
                                    is_linear: false,
                                    span: sp,
                                    expander_adds: Vec::new(),
                                    lang_key,
                                });
                                self.declare_local_in_mod(
                                    mod_id,
                                    Namespace::Value,
                                    name,
                                    def_id,
                                    Resolution::Def(DefKind::Const, def_id),
                                    vis,
                                    sp,
                                    map,
                                );
                            }
                            ItemKind::Impl(_) | ItemKind::Comptime(_) | ItemKind::Splice(_) | ItemKind::Error => {}
                        }
                    }
                }
            }
        }
    }

    /// Looks up a child module of `parent` in O(1) using `self.mod_child_index`, falling back to
    /// `mod_tree.find_child`.
    fn find_mod_child(&self, mod_tree: &ModTree, parent: ModId, seg_name: &String) -> Option<ModId> with Alloc {
        match self.mod_child_index.get(&(parent, seg_name.clone())) {
            Option::Some(cid) => Option::Some(*cid),
            Option::None => mod_tree.find_child(parent, seg_name.as_str()),
        }
    }

    /// Walks module segments `segs[0..end]` starting from `from_mod`, resolving both local crate
    /// modules and registered external dependency crate modules (`dep::mod::sub`) in O(end) time.
    fn resolve_mod_target(
        &self,
        mod_tree: &ModTree,
        from_mod: ModId,
        segs: &[PathSegKind],
        end: usize,
    ) -> Option<ModTarget> with Alloc {
        if end == 0usize {
            return Option::Some(ModTarget::Local(from_mod));
        }
        let mut cur_mod = from_mod;
        let mut cur_ext: Option<(String, String)> = Option::None;
        for i in 0usize..end {
            match &cur_ext {
                Option::Some((kname, mpath)) => match segs[i] {
                    PathSegKind::Ident(sp) => {
                        let seg_name = self.span_text(sp);
                        let mut next_path = mpath.clone();
                        if !next_path.is_empty() {
                            next_path.push_str("::");
                        }
                        next_path.push_str(seg_name.as_str());
                        match self.extern_crates.get(kname) {
                            Option::Some(ec) => {
                                if ec.mods.contains_key(&next_path) {
                                    cur_ext = Option::Some((kname.clone(), next_path));
                                } else {
                                    return Option::None;
                                }
                            }
                            Option::None => return Option::None,
                        }
                    }
                    _ => return Option::None,
                },
                Option::None => match segs[i] {
                    PathSegKind::Crate(_) => {
                        cur_mod = ModId::ROOT;
                    }
                    PathSegKind::SelfLower(_) => {}
                    PathSegKind::Super(_) => {
                        let cidx = cur_mod.index() as usize;
                        if cidx < mod_tree.nodes.len() {
                            match mod_tree.nodes[cidx].parent {
                                Option::Some(p) => {
                                    cur_mod = p;
                                }
                                Option::None => return Option::None,
                            }
                        } else {
                            return Option::None;
                        }
                    }
                    PathSegKind::Ident(sp) => {
                        if (cur_mod.index() as usize) >= mod_tree.len() {
                            return Option::None;
                        }
                        let seg_name = self.span_text(sp);
                        match self.find_mod_child(mod_tree, cur_mod, &seg_name) {
                            Option::Some(child) => {
                                cur_mod = child;
                            }
                            Option::None => match self.lookup_in_mod(
                                mod_tree,
                                cur_mod,
                                from_mod,
                                Namespace::Type,
                                &seg_name,
                            ) {
                                LookupOutcome::Found(entry) => match entry.res {
                                    Resolution::Def(DefKind::Mod, did) => {
                                        match self.assoc.mod_defs.get(&did) {
                                            Option::Some(m) => {
                                                cur_mod = *m;
                                            }
                                            Option::None => match self.extern_mod_defs.get(&did) {
                                                Option::Some((ek, ep)) => {
                                                    cur_ext = Option::Some((ek.clone(), ep.clone()));
                                                }
                                                Option::None => return Option::None,
                                            },
                                        }
                                    }
                                    _ => return Option::None,
                                },
                                _ => {
                                    if i == 0usize && self.extern_crates.contains_key(&seg_name) {
                                        cur_ext = Option::Some((seg_name, String::new()));
                                    } else {
                                        return Option::None;
                                    }
                                }
                            },
                        }
                    }
                    PathSegKind::SelfUpper(_) | PathSegKind::Label(_) => return Option::None,
                },
            }
        }
        match cur_ext {
            Option::Some((kname, mpath)) => Option::Some(ModTarget::Extern(kname, mpath)),
            Option::None => Option::Some(ModTarget::Local(cur_mod)),
        }
    }

    /// Looks up `name` in `ns` inside `target`, enforcing `VisScope::Pub` for cross-crate targets.
    fn lookup_in_target(
        &self,
        mod_tree: &ModTree,
        target: &ModTarget,
        from_mod: ModId,
        ns: Namespace,
        name: &String,
    ) -> LookupOutcome {
        match target {
            ModTarget::Local(mid) => self.lookup_in_mod(mod_tree, *mid, from_mod, ns, name),
            ModTarget::Extern(kname, mpath) => match self.extern_crates.get(kname) {
                Option::None => LookupOutcome::NotFound,
                Option::Some(ec) => match ec.mods.get(mpath) {
                    Option::None => LookupOutcome::NotFound,
                    Option::Some(ms) => match ms.get(ns, name) {
                        Option::None => LookupOutcome::NotFound,
                        Option::Some(entry) => {
                            if entry.vis == VisScope::Pub {
                                LookupOutcome::Found(entry)
                            } else {
                                LookupOutcome::Private(entry)
                            }
                        }
                    },
                },
            },
        }
    }

    /// Walks local module segments `segs[0..end]` starting from `from_mod`.
    fn resolve_mod_prefix(
        &self,
        mod_tree: &ModTree,
        from_mod: ModId,
        segs: &[PathSegKind],
        end: usize,
    ) -> Option<ModId> with Alloc {
        match self.resolve_mod_target(mod_tree, from_mod, segs, end) {
            Option::Some(ModTarget::Local(m)) => Option::Some(m),
            _ => Option::None,
        }
    }

    /// Resolves one `UseTree` against local `mod_scopes` and registered `extern_crates`, inserting
    /// direct or glob bindings while enforcing visibility (`VisScope::Pub` across crates).
    fn apply_use_tree(
        &mut self,
        mod_tree: &ModTree,
        mod_id: ModId,
        vis: VisScope,
        prefix: &[PathSegKind],
        tree: &UseTree,
        limit: u32,
    ) -> (bool, bool) with Diag + Alloc
        decreases limit
    {
        if limit == 0u32 {
            return (false, false);
        }
        let mut full: Vec<PathSegKind> = Vec::with_capacity(prefix.len() + tree.prefix.segs.len());
        for i in 0usize..prefix.len() {
            full.push(prefix[i]);
        }
        for i in 0usize..tree.prefix.segs.len() {
            full.push(tree.prefix.segs[i]);
        }
        match &tree.kind {
            UseTreeKind::Group(children) => {
                let mut any_changed = false;
                let mut all_ok = true;
                for i in 0usize..children.len() {
                    let (ch, ok) = self.apply_use_tree(
                        mod_tree,
                        mod_id,
                        vis,
                        full.as_slice(),
                        &children[i],
                        limit - 1u32,
                    );
                    if ch {
                        any_changed = true;
                    }
                    if !ok {
                        all_ok = false;
                    }
                }
                (any_changed, all_ok)
            }
            UseTreeKind::Glob => {
                match self.resolve_mod_target(mod_tree, mod_id, full.as_slice(), full.len()) {
                    Option::None => (false, false),
                    Option::Some(ModTarget::Local(target_mod)) => {
                        let tidx = target_mod.index() as usize;
                        let midx = mod_id.index() as usize;
                        if tidx >= self.mod_scopes.len() || midx >= self.mod_scopes.len() {
                            return (false, false);
                        }
                        let mut to_add_t: Vec<(String, ScopeEntry)> = Vec::new();
                        let mut to_add_v: Vec<(String, ScopeEntry)> = Vec::new();
                        let mut to_add_a: Vec<(String, ScopeEntry)> = Vec::new();
                        let tscope = &self.mod_scopes[tidx];
                        for i in 0usize..tscope.types.direct_keys.len() {
                            let k = &tscope.types.direct_keys[i];
                            match tscope.types.get_direct(k) {
                                Option::Some(e) => {
                                    if mod_tree.is_visible_from(e.vis, mod_id) {
                                        to_add_t.push((
                                            k.clone(),
                                            ScopeEntry {
                                                res: e.res,
                                                vis,
                                                origin: BindingOrigin::GlobUse,
                                                span: tree.span,
                                            },
                                        ));
                                    }
                                }
                                Option::None => {}
                            }
                        }
                        for i in 0usize..tscope.values.direct_keys.len() {
                            let k = &tscope.values.direct_keys[i];
                            match tscope.values.get_direct(k) {
                                Option::Some(e) => {
                                    if mod_tree.is_visible_from(e.vis, mod_id) {
                                        to_add_v.push((
                                            k.clone(),
                                            ScopeEntry {
                                                res: e.res,
                                                vis,
                                                origin: BindingOrigin::GlobUse,
                                                span: tree.span,
                                            },
                                        ));
                                    }
                                }
                                Option::None => {}
                            }
                        }
                        for i in 0usize..tscope.attrs.direct_keys.len() {
                            let k = &tscope.attrs.direct_keys[i];
                            match tscope.attrs.get_direct(k) {
                                Option::Some(e) => {
                                    if mod_tree.is_visible_from(e.vis, mod_id) {
                                        to_add_a.push((
                                            k.clone(),
                                            ScopeEntry {
                                                res: e.res,
                                                vis,
                                                origin: BindingOrigin::GlobUse,
                                                span: tree.span,
                                            },
                                        ));
                                    }
                                }
                                Option::None => {}
                            }
                        }
                        let mut changed = false;
                        self.mod_scopes.update(midx, |sc| {
                            for i in 0usize..to_add_t.len() {
                                if sc.types.insert_glob(to_add_t[i].0.clone(), to_add_t[i].1) {
                                    changed = true;
                                }
                            }
                            for i in 0usize..to_add_v.len() {
                                if sc.values.insert_glob(to_add_v[i].0.clone(), to_add_v[i].1) {
                                    changed = true;
                                }
                            }
                            for i in 0usize..to_add_a.len() {
                                if sc.attrs.insert_glob(to_add_a[i].0.clone(), to_add_a[i].1) {
                                    changed = true;
                                }
                            }
                        });
                        (changed, true)
                    }
                    Option::Some(ModTarget::Extern(kname, mpath)) => {
                        let midx = mod_id.index() as usize;
                        if midx >= self.mod_scopes.len() {
                            return (false, false);
                        }
                        let mut to_add_t: Vec<(String, ScopeEntry)> = Vec::new();
                        let mut to_add_v: Vec<(String, ScopeEntry)> = Vec::new();
                        let mut to_add_a: Vec<(String, ScopeEntry)> = Vec::new();
                        match self.extern_crates.get(&kname) {
                            Option::Some(ec) => match ec.mods.get(&mpath) {
                                Option::Some(ms) => {
                                    for i in 0usize..ms.type_keys.len() {
                                        let k = &ms.type_keys[i];
                                        if let Option::Some(e) = ms.get(Namespace::Type, k) {
                                            if e.vis == VisScope::Pub {
                                                to_add_t.push((
                                                    k.clone(),
                                                    ScopeEntry {
                                                        res: e.res,
                                                        vis,
                                                        origin: BindingOrigin::GlobUse,
                                                        span: tree.span,
                                                    },
                                                ));
                                            }
                                        }
                                    }
                                    for i in 0usize..ms.value_keys.len() {
                                        let k = &ms.value_keys[i];
                                        if let Option::Some(e) = ms.get(Namespace::Value, k) {
                                            if e.vis == VisScope::Pub {
                                                to_add_v.push((
                                                    k.clone(),
                                                    ScopeEntry {
                                                        res: e.res,
                                                        vis,
                                                        origin: BindingOrigin::GlobUse,
                                                        span: tree.span,
                                                    },
                                                ));
                                            }
                                        }
                                    }
                                    for i in 0usize..ms.attr_keys.len() {
                                        let k = &ms.attr_keys[i];
                                        if let Option::Some(e) = ms.get(Namespace::Attr, k) {
                                            if e.vis == VisScope::Pub {
                                                to_add_a.push((
                                                    k.clone(),
                                                    ScopeEntry {
                                                        res: e.res,
                                                        vis,
                                                        origin: BindingOrigin::GlobUse,
                                                        span: tree.span,
                                                    },
                                                ));
                                            }
                                        }
                                    }
                                }
                                Option::None => return (false, false),
                            },
                            Option::None => return (false, false),
                        }
                        let mut changed = false;
                        self.mod_scopes.update(midx, |sc| {
                            for i in 0usize..to_add_t.len() {
                                if sc.types.insert_glob(to_add_t[i].0.clone(), to_add_t[i].1) {
                                    changed = true;
                                }
                            }
                            for i in 0usize..to_add_v.len() {
                                if sc.values.insert_glob(to_add_v[i].0.clone(), to_add_v[i].1) {
                                    changed = true;
                                }
                            }
                            for i in 0usize..to_add_a.len() {
                                if sc.attrs.insert_glob(to_add_a[i].0.clone(), to_add_a[i].1) {
                                    changed = true;
                                }
                            }
                        });
                        (changed, true)
                    }
                }
            }
            UseTreeKind::Simple | UseTreeKind::Alias { .. } => {
                if full.len() == 0usize {
                    return (false, false);
                }
                let last_idx = full.len() - 1usize;
                let (orig_name, last_sp) = self.path_seg_text(full[last_idx]);
                let bind_name = match &tree.kind {
                    UseTreeKind::Alias { alias, is_underscore } => {
                        if *is_underscore {
                            return (false, true);
                        }
                        self.span_text(*alias)
                    }
                    _ => orig_name.clone(),
                };
                let target = match self.resolve_mod_target(mod_tree, mod_id, full.as_slice(), last_idx) {
                    Option::Some(t) => t,
                    Option::None => return (false, false),
                };
                let t_out = self.lookup_in_target(mod_tree, &target, mod_id, Namespace::Type, &orig_name);
                let v_out = self.lookup_in_target(mod_tree, &target, mod_id, Namespace::Value, &orig_name);
                let a_out = self.lookup_in_target(mod_tree, &target, mod_id, Namespace::Attr, &orig_name);
                let midx = mod_id.index() as usize;
                let mut changed = false;
                let mut matched = false;
                let mut saw_private = false;
                match t_out {
                    LookupOutcome::Found(e) => {
                        matched = true;
                        let imp = ScopeEntry {
                            res: e.res,
                            vis,
                            origin: BindingOrigin::ExplicitUse,
                            span: last_sp,
                        };
                        self.mod_scopes.update(midx, |sc| {
                            if sc.types.insert_direct(bind_name.clone(), imp) {
                                changed = true;
                            }
                        });
                    }
                    LookupOutcome::Private(_) => {
                        saw_private = true;
                    }
                    _ => {}
                }
                match v_out {
                    LookupOutcome::Found(e) => {
                        matched = true;
                        let imp = ScopeEntry {
                            res: e.res,
                            vis,
                            origin: BindingOrigin::ExplicitUse,
                            span: last_sp,
                        };
                        self.mod_scopes.update(midx, |sc| {
                            if sc.values.insert_direct(bind_name.clone(), imp) {
                                changed = true;
                            }
                        });
                    }
                    LookupOutcome::Private(_) => {
                        saw_private = true;
                    }
                    _ => {}
                }
                match a_out {
                    LookupOutcome::Found(e) => {
                        matched = true;
                        let imp = ScopeEntry {
                            res: e.res,
                            vis,
                            origin: BindingOrigin::ExplicitUse,
                            span: last_sp,
                        };
                        self.mod_scopes.update(midx, |sc| {
                            if sc.attrs.insert_direct(bind_name.clone(), imp) {
                                changed = true;
                            }
                        });
                    }
                    LookupOutcome::Private(_) => {
                        saw_private = true;
                    }
                    _ => {}
                }
                if !matched && saw_private {
                    emit_resolve_diag(
                        "private-item",
                        DiagSeverity::Error,
                        "imported item is private and not visible across this module or crate boundary",
                        Option::Some("mark the target item `pub` (or `pub(crate)` within the same crate)"),
                    );
                    return (false, true);
                }
                (changed, matched)
            }
        }
    }

    /// Pass 3: resolves `use` trees across all modules to a deterministic fixpoint using an
    /// active-set worklist so settled imports are never re-scanned on subsequent rounds.
    fn resolve_imports_fixpoint(
        &mut self,
        mod_tree: &ModTree,
        arena: &AstArena,
        pending_uses: &mut Vec<PendingUse>,
    ) with Diag + Alloc {
        let mut active: Vec<usize> = Vec::with_capacity(pending_uses.len());
        for i in 0usize..pending_uses.len() {
            if !pending_uses[i].settled {
                active.push(i);
            }
        }
        let max_rounds = active.len() + 2usize;
        let empty_prefix: Vec<PathSegKind> = Vec::new();
        for _ in 0usize..max_rounds {
            if active.is_empty() {
                break;
            }
            let mut progress = false;
            let mut next_active: Vec<usize> = Vec::new();
            for ai in 0usize..active.len() {
                let i = active[ai];
                let mid = pending_uses[i].mod_id;
                let iid = pending_uses[i].item_id;
                let vis = pending_uses[i].vis;
                let mut settled = false;
                match arena.items.get(iid) {
                    Option::Some(it) => match &it.kind {
                        ItemKind::Use(ut) => {
                            let (changed, ok) = self.apply_use_tree(
                                mod_tree,
                                mid,
                                vis,
                                empty_prefix.as_slice(),
                                ut,
                                16u32,
                            );
                            if changed {
                                progress = true;
                            }
                            if ok {
                                pending_uses.update(i, |pu| {
                                    pu.settled = true;
                                });
                                settled = true;
                            }
                        }
                        _ => {
                            settled = true;
                        }
                    },
                    Option::None => {
                        settled = true;
                    }
                }
                if !settled {
                    next_active.push(i);
                }
            }
            active = next_active;
            if !progress || active.is_empty() {
                break;
            }
        }
    }

    /// Resolves a `UsePath` in `Namespace::Attr` (closed 11 built-ins + library attributes/expanders).
    fn resolve_attr_id(
        &self,
        mod_tree: &ModTree,
        mod_id: ModId,
        arena: &AstArena,
        aid: AttrId,
        map: &mut ResolveMap,
    ) with Diag + Alloc {
        match arena.attrs.get(aid) {
            Option::None => {}
            Option::Some(a) => {
                if a.path.segs.len() == 1usize {
                    let (name, _) = self.path_seg_text(a.path.segs[0usize]);
                    match classify_builtin_attr(name.as_bytes()) {
                        Option::Some(bi) => {
                            let _ = map.attr_res.insert(aid, Resolution::BuiltinAttr(bi));
                            return;
                        }
                        Option::None => {}
                    }
                    match self.lookup_in_mod(mod_tree, mod_id, mod_id, Namespace::Attr, &name) {
                        LookupOutcome::Found(entry) => {
                            let _ = map.attr_res.insert(aid, entry.res);
                        }
                        LookupOutcome::GlobAmbiguity { .. } => {
                            emit_resolve_diag(
                                "glob-ambiguity",
                                DiagSeverity::Error,
                                "ambiguous attribute name from overlapping glob imports",
                                Option::Some("add an explicit `use` for the attribute"),
                            );
                            let _ = map.attr_res.insert(aid, Resolution::Err);
                        }
                        LookupOutcome::Private(_) => {
                            emit_resolve_diag(
                                "private-item",
                                DiagSeverity::Error,
                                "attribute is private and not visible from this module",
                                Option::None,
                            );
                            let _ = map.attr_res.insert(aid, Resolution::Err);
                        }
                        LookupOutcome::NotFound => {
                            let _ = map.attr_res.insert(aid, Resolution::Err);
                        }
                    }
                } else {
                    let last = a.path.segs.len() - 1usize;
                    let (name, _) = self.path_seg_text(a.path.segs[last]);
                    match self.resolve_mod_target(mod_tree, mod_id, a.path.segs.as_slice(), last) {
                        Option::Some(target) => {
                            match self.lookup_in_target(mod_tree, &target, mod_id, Namespace::Attr, &name) {
                                LookupOutcome::Found(e) => {
                                    let _ = map.attr_res.insert(aid, e.res);
                                }
                                LookupOutcome::Private(_) => {
                                    emit_resolve_diag(
                                        "private-item",
                                        DiagSeverity::Error,
                                        "attribute is private and not visible from this module",
                                        Option::None,
                                    );
                                    let _ = map.attr_res.insert(aid, Resolution::Err);
                                }
                                _ => {
                                    let _ = map.attr_res.insert(aid, Resolution::Err);
                                }
                            }
                        }
                        Option::None => {
                            let _ = map.attr_res.insert(aid, Resolution::Err);
                        }
                    }
                }
                // Resolve positional path args (e.g. `#[derive(Copy, Eq)]`) in type namespace.
                if let Option::Some(args) = &a.args {
                    for gi in 0usize..args.len() {
                        if let AttrArgAst::Pos(eid) = &args[gi] {
                            if let Option::Some(ex) = arena.exprs.get(*eid) {
                                if let ExprKind::Path(p) = &ex.kind {
                                    if p.segs.len() == 1usize {
                                        let (tname, _) = self.path_seg_text(p.segs[0usize].kind);
                                        if let LookupOutcome::Found(e) =
                                            self.lookup_in_mod(mod_tree, mod_id, mod_id, Namespace::Type, &tname)
                                        {
                                            let _ = map.expr_res.insert(*eid, e.res);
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

    /// Resolves a `TypePathAst` in `ns` (`Type` or `Value`), handling lexical ribs, `Self`,
    /// primitive types, built-in effects, associated items, enum variants, and generated `::` items.
    fn resolve_type_path(
        &self,
        mod_tree: &ModTree,
        mod_id: ModId,
        tp: &TypePathAst,
        ns: Namespace,
    ) -> Resolution with Diag + Alloc
        decreases tp.segs.len()
    {
        if tp.segs.len() == 0usize {
            return Resolution::Err;
        }
        if tp.segs.len() == 1usize {
            match tp.segs[0usize].kind {
                PathSegKind::SelfUpper(_) => match self.current_self_def {
                    Option::Some(d) => return Resolution::SelfType(d),
                    Option::None => return Resolution::Err,
                },
                PathSegKind::SelfLower(_) => {
                    let sname = String::from_str("self");
                    match self.lookup_lexical(&sname, self.current_hygiene) {
                        Option::Some(r) => return r,
                        Option::None => return Resolution::Err,
                    }
                }
                _ => {}
            }
            let (name, _) = self.path_seg_text(tp.segs[0usize].kind);
            if ns == Namespace::Value && name.as_str() == "old" {
                match self.old_ctx {
                    OldContext::Allowed => return Resolution::PreStateOld,
                    OldContext::RefusedRequires => {
                        emit_resolve_diag(
                            "invalid-old-param",
                            DiagSeverity::Error,
                            "`old(p)` is not allowed inside `requires` (parameters already denote entry values)",
                            Option::Some("replace `old(p)` with `p`"),
                        );
                        return Resolution::PreStateOld;
                    }
                    OldContext::RefusedFnDecreases => {
                        emit_resolve_diag(
                            "invalid-old-param",
                            DiagSeverity::Error,
                            "`old(p)` is not allowed inside a function's `decreases` clause",
                            Option::Some("replace `old(p)` with `p`"),
                        );
                        return Resolution::PreStateOld;
                    }
                    OldContext::RefusedLaw => {
                        emit_resolve_diag(
                            "invalid-old-param",
                            DiagSeverity::Error,
                            "`old(p)` is not allowed inside a `law` (laws take no `&mut` parameters)",
                            Option::None,
                        );
                        return Resolution::PreStateOld;
                    }
                    OldContext::Normal => {}
                }
            }
            match self.lookup_lexical(&name, self.current_hygiene) {
                Option::Some(r) => return r,
                Option::None => {}
            }
            match self.lookup_in_mod(mod_tree, mod_id, mod_id, ns, &name) {
                LookupOutcome::Found(entry) => return entry.res,
                LookupOutcome::GlobAmbiguity { .. } => {
                    emit_resolve_diag(
                        "glob-ambiguity",
                        DiagSeverity::Error,
                        "ambiguous name from overlapping glob imports in this namespace",
                        Option::Some("add an explicit `use` to disambiguate"),
                    );
                    return Resolution::Err;
                }
                LookupOutcome::Private(_) => {
                    emit_resolve_diag(
                        "private-item",
                        DiagSeverity::Error,
                        "referenced item is private",
                        Option::None,
                    );
                    return Resolution::Err;
                }
                LookupOutcome::NotFound => {}
            }
            if ns == Namespace::Type {
                match classify_prim_ty(name.as_str()) {
                    Option::Some(p) => return Resolution::PrimTy(p),
                    Option::None => {}
                }
                match classify_builtin_effect(name.as_str()) {
                    Option::Some(ef) => return Resolution::BuiltinEffect(ef),
                    Option::None => {}
                }
            }
            return Resolution::Err;
        }
        // Multi-segment path: resolve leading module prefix, then walk type/associated/generated segments.
        let mut kind_segs: Vec<PathSegKind> = Vec::with_capacity(tp.segs.len());
        for i in 0usize..tp.segs.len() {
            kind_segs.push(tp.segs[i].kind);
        }
        // Check trailing generated `::` item (`f::eq`, `f::body`, `f::ensures`, `S::invariant`, `f::'l`).
        let last_idx = tp.segs.len() - 1usize;
        match tp.segs[last_idx].kind {
            PathSegKind::Label(lbl_sp) => {
                let mut base_segs: Vec<crate::parse::GenericPathSeg> = Vec::with_capacity(last_idx);
                for i in 0usize..last_idx {
                    base_segs.push(crate::parse::GenericPathSeg {
                        kind: tp.segs[i].kind,
                        args: Option::None,
                        span: tp.segs[i].span,
                    });
                }
                let base_tp = TypePathAst { segs: base_segs, span: tp.span };
                match self.resolve_type_path(mod_tree, mod_id, &base_tp, Namespace::Value) {
                    Resolution::Def(_, did) => {
                        return Resolution::Generated(did, GeneratedItemKind::LoopModel(lbl_sp));
                    }
                    _ => return Resolution::Err,
                }
            }
            _ => {}
        }
        // Try module prefix of length `last_idx` first (`a::b::Item` or `dep::m::Item`).
        let (last_name, _) = self.path_seg_text(tp.segs[last_idx].kind);
        match self.resolve_mod_target(mod_tree, mod_id, kind_segs.as_slice(), last_idx) {
            Option::Some(target) => {
                match self.lookup_in_target(mod_tree, &target, mod_id, ns, &last_name) {
                    LookupOutcome::Found(entry) => return entry.res,
                    LookupOutcome::Private(_) => {
                        emit_resolve_diag(
                            "private-item",
                            DiagSeverity::Error,
                            "referenced item is private and not visible from this module or crate",
                            Option::None,
                        );
                        return Resolution::Err;
                    }
                    LookupOutcome::GlobAmbiguity { .. } => {
                        emit_resolve_diag(
                            "glob-ambiguity",
                            DiagSeverity::Error,
                            "ambiguous path segment from overlapping glob imports",
                            Option::Some("add an explicit `use` to disambiguate"),
                        );
                        return Resolution::Err;
                    }
                    _ => {}
                }
            }
            Option::None => {}
        }
        // Otherwise resolve owner item on `segs[0..last_idx]` (Enum::Variant, Trait::Assoc, Effect::Op, Self::Assoc, f::eq).
        let mut owner_res = Resolution::Err;
        if last_idx == 1usize {
            match tp.segs[0usize].kind {
                PathSegKind::SelfUpper(_) => match self.current_self_def {
                    Option::Some(d) => {
                        owner_res = Resolution::SelfType(d);
                    }
                    Option::None => {}
                },
                _ => {
                    let (first_name, _) = self.path_seg_text(tp.segs[0usize].kind);
                    match self.lookup_in_mod(mod_tree, mod_id, mod_id, Namespace::Type, &first_name) {
                        LookupOutcome::Found(e) => {
                            owner_res = e.res;
                        }
                        _ => match self.lookup_in_mod(mod_tree, mod_id, mod_id, Namespace::Value, &first_name) {
                            LookupOutcome::Found(e) => {
                                owner_res = e.res;
                            }
                            _ => {}
                        },
                    }
                }
            }
        } else {
            let (owner_name, _) = self.path_seg_text(tp.segs[last_idx - 1usize].kind);
            match self.resolve_mod_target(mod_tree, mod_id, kind_segs.as_slice(), last_idx - 1usize) {
                Option::Some(otarget) => {
                    match self.lookup_in_target(mod_tree, &otarget, mod_id, Namespace::Type, &owner_name) {
                        LookupOutcome::Found(e) => {
                            owner_res = e.res;
                        }
                        _ => match self.lookup_in_target(mod_tree, &otarget, mod_id, Namespace::Value, &owner_name) {
                            LookupOutcome::Found(e) => {
                                owner_res = e.res;
                            }
                            _ => {}
                        },
                    }
                }
                Option::None => {}
            }
        }
        match owner_res {
            Resolution::Def(_, owner_did) | Resolution::SelfType(owner_did) => {
                match self.assoc.lookup_member(owner_did, &last_name) {
                    Option::Some((mk, md)) => return Resolution::Def(mk, md),
                    Option::None => {}
                }
                match classify_generated_suffix(last_name.as_str()) {
                    Option::Some(gk) => return Resolution::Generated(owner_did, gk),
                    Option::None => {}
                }
                Resolution::Err
            }
            _ => Resolution::Err,
        }
    }

    /// Resolves a `by CallJ` head using `resolve_by_head_rule`.
    fn resolve_by_call(
        &mut self,
        mod_tree: &ModTree,
        mod_id: ModId,
        arena: &AstArena,
        cj: &CallJ,
        map: &mut ResolveMap,
        limit: u32,
    ) -> ByHeadOutcome with Diag + Alloc
        decreases limit
    {
        if limit == 0u32 {
            return ByHeadOutcome::NotFound;
        }
        let outcome = if cj.head.segs.len() == 1usize {
            let (name, _) = self.path_seg_text(cj.head.segs[0usize].kind);
            let local_label = self.lookup_local_label(&name, self.current_hygiene);
            let mod_item = match self.lookup_in_mod(mod_tree, mod_id, mod_id, Namespace::Value, &name) {
                LookupOutcome::Found(e) => match e.res {
                    Resolution::Def(dk, did) => Option::Some((dk, did)),
                    _ => Option::None,
                },
                _ => Option::None,
            };
            let tactic_fn = self.lookup_tactic(name.as_str());
            resolve_by_head_rule(local_label, mod_item, tactic_fn)
        } else {
            match self.resolve_type_path(mod_tree, mod_id, &cj.head, Namespace::Value) {
                Resolution::Def(dk, did) => ByHeadOutcome::ModuleItem(dk, did),
                Resolution::Generated(did, _) => ByHeadOutcome::ModuleItem(DefKind::Law, did),
                _ => ByHeadOutcome::NotFound,
            }
        };
        match outcome {
            ByHeadOutcome::AmbiguousHint { .. } => {
                emit_resolve_diag(
                    "ambiguous-hint",
                    DiagSeverity::Error,
                    "`by` head matches both a local clause/assert label and a module item",
                    Option::Some("write `self::name` to refer to the module item"),
                );
            }
            _ => {}
        }
        match &cj.args {
            Option::Some(args) => {
                for i in 0usize..args.len() {
                    match args[i] {
                        JArgAst::Expr(eid) => {
                            self.resolve_expr(mod_tree, mod_id, arena, eid, map, limit - 1u32);
                        }
                        JArgAst::Hole(_) => {}
                    }
                }
            }
            Option::None => {}
        }
        outcome
    }

    fn resolve_type(
        &mut self,
        mod_tree: &ModTree,
        mod_id: ModId,
        arena: &AstArena,
        tid: TypeId,
        map: &mut ResolveMap,
        limit: u32,
    ) with Diag + Alloc
        decreases limit
    {
        if limit == 0u32 {
            return;
        }
        match arena.types.get(tid) {
            Option::None => {}
            Option::Some(ty) => match &ty.kind {
                TypeKind::Path { path, index_expr } => {
                    let res = self.resolve_type_path(mod_tree, mod_id, path, Namespace::Type);
                    let _ = map.type_res.insert(tid, res);
                    for i in 0usize..path.segs.len() {
                        match &path.segs[i].args {
                            Option::Some(args) => {
                                self.resolve_generic_args(mod_tree, mod_id, arena, args.as_slice(), map, limit - 1u32);
                            }
                            Option::None => {}
                        }
                    }
                    match index_expr {
                        Option::Some(eid) => {
                            self.resolve_expr(mod_tree, mod_id, arena, *eid, map, limit - 1u32);
                        }
                        Option::None => {}
                    }
                }
                TypeKind::QualPath(qp) => {
                    self.resolve_type(mod_tree, mod_id, arena, qp.self_ty, map, limit - 1u32);
                    let res = self.resolve_qual_path(mod_tree, mod_id, arena, qp, Namespace::Type, map, limit - 1u32);
                    let _ = map.type_res.insert(tid, res);
                }
                TypeKind::Ref { inner, .. }
                | TypeKind::RawPtr { inner, .. }
                | TypeKind::Slice(inner) => {
                    self.resolve_type(mod_tree, mod_id, arena, *inner, map, limit - 1u32);
                }
                TypeKind::Array(elem, len_expr) => {
                    self.resolve_type(mod_tree, mod_id, arena, *elem, map, limit - 1u32);
                    self.resolve_expr(mod_tree, mod_id, arena, *len_expr, map, limit - 1u32);
                }
                TypeKind::Tuple(ts) => {
                    for i in 0usize..ts.len() {
                        self.resolve_type(mod_tree, mod_id, arena, ts[i], map, limit - 1u32);
                    }
                }
                TypeKind::ImplTrait(bounds) => {
                    self.resolve_bounds(mod_tree, mod_id, arena, bounds.as_slice(), map, limit - 1u32);
                }
                TypeKind::GhostFn { params, ret } => {
                    for i in 0usize..params.len() {
                        self.resolve_type(mod_tree, mod_id, arena, params[i], map, limit - 1u32);
                    }
                    self.resolve_type(mod_tree, mod_id, arena, *ret, map, limit - 1u32);
                }
                TypeKind::Never | TypeKind::Infer | TypeKind::Splice(_) | TypeKind::Error => {}
            },
        }
    }

    fn resolve_qual_path(
        &mut self,
        mod_tree: &ModTree,
        mod_id: ModId,
        arena: &AstArena,
        qp: &QualPathAst,
        ns: Namespace,
        map: &mut ResolveMap,
        limit: u32,
    ) -> Resolution with Diag + Alloc
        decreases limit
    {
        if limit == 0u32 {
            return Resolution::Err;
        }
        self.resolve_type(mod_tree, mod_id, arena, qp.self_ty, map, limit - 1u32);
        let owner_res = match &qp.as_trait {
            Option::Some(tr_path) => self.resolve_type_path(mod_tree, mod_id, tr_path, Namespace::Type),
            Option::None => match map.type_res.get(&qp.self_ty) {
                Option::Some(r) => *r,
                Option::None => Resolution::Err,
            },
        };
        if qp.segs.len() == 0usize {
            return owner_res;
        }
        let (mname, _) = self.path_seg_text(qp.segs[0usize].kind);
        let _ = ns;
        match owner_res {
            Resolution::Def(_, did) | Resolution::SelfType(did) => {
                match self.assoc.lookup_member(did, &mname) {
                    Option::Some((mk, md)) => Resolution::Def(mk, md),
                    Option::None => Resolution::Err,
                }
            }
            _ => Resolution::Err,
        }
    }

    fn resolve_generic_args(
        &mut self,
        mod_tree: &ModTree,
        mod_id: ModId,
        arena: &AstArena,
        args: &[GenericArgAst],
        map: &mut ResolveMap,
        limit: u32,
    ) with Diag + Alloc
        decreases limit
    {
        if limit == 0u32 {
            return;
        }
        for i in 0usize..args.len() {
            match &args[i] {
                GenericArgAst::Assoc { rhs, .. } => {
                    for j in 0usize..rhs.len() {
                        self.resolve_type(mod_tree, mod_id, arena, rhs[j], map, limit - 1u32);
                    }
                }
                GenericArgAst::TypeOrRow(ts, _) => {
                    for j in 0usize..ts.len() {
                        self.resolve_type(mod_tree, mod_id, arena, ts[j], map, limit - 1u32);
                    }
                }
                GenericArgAst::Const(ConstArgAst::Block(eid, _)) => {
                    self.resolve_expr(mod_tree, mod_id, arena, *eid, map, limit - 1u32);
                }
                GenericArgAst::Const(_) | GenericArgAst::Label(_) => {}
            }
        }
    }

    fn resolve_bounds(
        &mut self,
        mod_tree: &ModTree,
        mod_id: ModId,
        arena: &AstArena,
        bounds: &[BoundAst],
        map: &mut ResolveMap,
        limit: u32,
    ) with Diag + Alloc
        decreases limit
    {
        if limit == 0u32 {
            return;
        }
        for i in 0usize..bounds.len() {
            match &bounds[i] {
                BoundAst::Relaxed(tp, _) => {
                    let _ = self.resolve_type_path(mod_tree, mod_id, tp, Namespace::Type);
                }
                BoundAst::Trait { path, fn_sugar, .. } => {
                    let _ = self.resolve_type_path(mod_tree, mod_id, path, Namespace::Type);
                    match fn_sugar {
                        Option::Some(fs) => {
                            for j in 0usize..fs.params.len() {
                                self.resolve_type(mod_tree, mod_id, arena, fs.params[j], map, limit - 1u32);
                            }
                            match fs.ret {
                                Option::Some(rt) => {
                                    self.resolve_type(mod_tree, mod_id, arena, rt, map, limit - 1u32);
                                }
                                Option::None => {}
                            }
                            match &fs.row {
                                Option::Some(r) => {
                                    self.resolve_row(mod_tree, mod_id, arena, r, map, limit - 1u32);
                                }
                                Option::None => {}
                            }
                        }
                        Option::None => {}
                    }
                }
                BoundAst::Label(_) => {}
            }
        }
    }

    fn resolve_row(
        &mut self,
        mod_tree: &ModTree,
        mod_id: ModId,
        arena: &AstArena,
        row: &RowAst,
        map: &mut ResolveMap,
        limit: u32,
    ) with Diag + Alloc
        decreases limit
    {
        if limit == 0u32 {
            return;
        }
        for i in 0usize..row.effects.len() {
            match &row.effects[i] {
                EffectRefAst::Path(tp) => {
                    let _ = self.resolve_type_path(mod_tree, mod_id, tp, Namespace::Type);
                }
                EffectRefAst::QualPath(qp) => {
                    let _ = self.resolve_qual_path(mod_tree, mod_id, arena, qp, Namespace::Type, map, limit - 1u32);
                }
            }
        }
    }

    fn bind_generic_params(
        &mut self,
        mod_tree: &ModTree,
        mod_id: ModId,
        arena: &AstArena,
        params: &[GenericParamAst],
        map: &mut ResolveMap,
        limit: u32,
    ) with Diag + Alloc
        decreases limit
    {
        if limit == 0u32 {
            return;
        }
        for i in 0usize..params.len() {
            match &params[i] {
                GenericParamAst::Type { name, bounds, default_ty, span } => {
                    let nm = self.span_text(*name);
                    let gid = self.fresh_def();
                    map.defs.push(DefInfo {
                        id: gid,
                        kind: DefKind::GenericTypeParam,
                        def_mod: mod_id,
                        name: nm.clone(),
                        vis: VisScope::Private(mod_id),
                        open_scope: OpenScope::Closed,
                        is_ghost: false,
                        is_linear: false,
                        span: *span,
                        expander_adds: Vec::new(),
                        lang_key: Option::None,
                    });
                    self.bind_in_top_rib(nm, Resolution::Def(DefKind::GenericTypeParam, gid), false);
                    self.resolve_bounds(mod_tree, mod_id, arena, bounds.as_slice(), map, limit - 1u32);
                    match default_ty {
                        Option::Some(dt) => {
                            self.resolve_type(mod_tree, mod_id, arena, *dt, map, limit - 1u32);
                        }
                        Option::None => {}
                    }
                }
                GenericParamAst::Const { name, ty, default_val: _, span } => {
                    let nm = self.span_text(*name);
                    let gid = self.fresh_def();
                    map.defs.push(DefInfo {
                        id: gid,
                        kind: DefKind::GenericConstParam,
                        def_mod: mod_id,
                        name: nm.clone(),
                        vis: VisScope::Private(mod_id),
                        open_scope: OpenScope::Closed,
                        is_ghost: false,
                        is_linear: false,
                        span: *span,
                        expander_adds: Vec::new(),
                        lang_key: Option::None,
                    });
                    self.bind_in_top_rib(nm, Resolution::Def(DefKind::GenericConstParam, gid), false);
                    self.resolve_type(mod_tree, mod_id, arena, *ty, map, limit - 1u32);
                }
                GenericParamAst::Effect { name, span } => {
                    let nm = self.span_text(*name);
                    let gid = self.fresh_def();
                    map.defs.push(DefInfo {
                        id: gid,
                        kind: DefKind::GenericEffectParam,
                        def_mod: mod_id,
                        name: nm.clone(),
                        vis: VisScope::Private(mod_id),
                        open_scope: OpenScope::Closed,
                        is_ghost: false,
                        is_linear: false,
                        span: *span,
                        expander_adds: Vec::new(),
                        lang_key: Option::None,
                    });
                    self.bind_in_top_rib(nm, Resolution::Def(DefKind::GenericEffectParam, gid), false);
                }
                GenericParamAst::Label(_) | GenericParamAst::Splice(_) => {}
            }
        }
    }

    /// Resolves a pattern, supporting value-namespace constants/variants, scrutinee-enum
    /// fallback (`Resolution::ScrutineeVariantPending`), and local binders.
    fn resolve_pat(
        &mut self,
        mod_tree: &ModTree,
        mod_id: ModId,
        arena: &AstArena,
        pat_id: PatId,
        allow_scrutinee_fallback: bool,
        map: &mut ResolveMap,
        limit: u32,
    ) with Diag + Alloc
        decreases limit
    {
        if limit == 0u32 {
            return;
        }
        match arena.pats.get(pat_id) {
            Option::None => {}
            Option::Some(pat) => match &pat.kind {
                PatKind::Wild | PatKind::Lit(_) | PatKind::Splice(_) | PatKind::Error => {}
                PatKind::Range { lo, hi, .. } => {
                    match lo {
                        Option::Some(RangeEndAst::Path(tp)) => {
                            let _ = self.resolve_type_path(mod_tree, mod_id, tp, Namespace::Value);
                        }
                        Option::Some(RangeEndAst::QualPath(qp)) => {
                            let _ = self.resolve_qual_path(mod_tree, mod_id, arena, qp, Namespace::Value, map, limit - 1u32);
                        }
                        _ => {}
                    }
                    match hi {
                        Option::Some(RangeEndAst::Path(tp)) => {
                            let _ = self.resolve_type_path(mod_tree, mod_id, tp, Namespace::Value);
                        }
                        Option::Some(RangeEndAst::QualPath(qp)) => {
                            let _ = self.resolve_qual_path(mod_tree, mod_id, arena, qp, Namespace::Value, map, limit - 1u32);
                        }
                        _ => {}
                    }
                }
                PatKind::Ident { is_mut, name, subpat } => {
                    let nm = self.span_text(*name);
                    if !(*is_mut) && subpat.is_none() {
                        match self.lookup_in_mod(mod_tree, mod_id, mod_id, Namespace::Value, &nm) {
                            LookupOutcome::Found(entry) => match entry.res {
                                Resolution::Def(DefKind::Const | DefKind::Variant | DefKind::Struct, _) => {
                                    let _ = map.pat_res.insert(pat_id, entry.res);
                                    return;
                                }
                                _ => {}
                            },
                            _ => {}
                        }
                        if allow_scrutinee_fallback && nm.len() > 0usize {
                            let b0 = nm.as_bytes()[0usize];
                            if b0 >= b'A' && b0 <= b'Z' {
                                let _ = map.pat_res.insert(pat_id, Resolution::ScrutineeVariantPending(*name));
                                return;
                            }
                        }
                    }
                    let lid = self.fresh_local();
                    let res = Resolution::Local(lid);
                    self.bind_in_top_rib(nm, res, false);
                    let _ = map.pat_res.insert(pat_id, res);
                    match subpat {
                        Option::Some(sp_id) => {
                            self.resolve_pat(mod_tree, mod_id, arena, *sp_id, allow_scrutinee_fallback, map, limit - 1u32);
                        }
                        Option::None => {}
                    }
                }
                PatKind::Ref { inner, .. } => {
                    self.resolve_pat(mod_tree, mod_id, arena, *inner, allow_scrutinee_fallback, map, limit - 1u32);
                }
                PatKind::Tuple(elems) | PatKind::Slice(elems) => {
                    for i in 0usize..elems.len() {
                        match &elems[i] {
                            PatElem::Pat { pat: ep, .. } => {
                                self.resolve_pat(mod_tree, mod_id, arena, *ep, allow_scrutinee_fallback, map, limit - 1u32);
                            }
                            PatElem::Rest { binding, .. } => match binding {
                                Option::Some(bsp) => {
                                    let nm = self.span_text(*bsp);
                                    let lid = self.fresh_local();
                                    self.bind_in_top_rib(nm, Resolution::Local(lid), false);
                                }
                                Option::None => {}
                            },
                        }
                    }
                }
                PatKind::Struct { path, fields, .. } => {
                    let res = match path {
                        ExprPathOrQual::Path(tp) => self.resolve_type_path(mod_tree, mod_id, tp, Namespace::Type),
                        ExprPathOrQual::Qual(qp) => {
                            self.resolve_qual_path(mod_tree, mod_id, arena, qp, Namespace::Type, map, limit - 1u32)
                        }
                    };
                    let _ = map.pat_res.insert(pat_id, res);
                    for i in 0usize..fields.len() {
                        match &fields[i] {
                            FieldPatAst::Field { field_name, pat: fpat, .. } => match fpat {
                                Option::Some(fp) => {
                                    self.resolve_pat(mod_tree, mod_id, arena, *fp, allow_scrutinee_fallback, map, limit - 1u32);
                                }
                                Option::None => {
                                    let nm = self.span_text(*field_name);
                                    let lid = self.fresh_local();
                                    self.bind_in_top_rib(nm, Resolution::Local(lid), false);
                                }
                            },
                            FieldPatAst::Splice(_) => {}
                        }
                    }
                }
                PatKind::TupleStruct { path, elems } => {
                    let res = match path {
                        ExprPathOrQual::Path(tp) => {
                            let r = self.resolve_type_path(mod_tree, mod_id, tp, Namespace::Value);
                            match r {
                                Resolution::Err => {
                                    if allow_scrutinee_fallback && tp.segs.len() == 1usize {
                                        Resolution::ScrutineeVariantPending(tp.span)
                                    } else {
                                        self.resolve_type_path(mod_tree, mod_id, tp, Namespace::Type)
                                    }
                                }
                                ok => ok,
                            }
                        }
                        ExprPathOrQual::Qual(qp) => {
                            self.resolve_qual_path(mod_tree, mod_id, arena, qp, Namespace::Value, map, limit - 1u32)
                        }
                    };
                    let _ = map.pat_res.insert(pat_id, res);
                    for i in 0usize..elems.len() {
                        match &elems[i] {
                            PatElem::Pat { pat: ep, .. } => {
                                self.resolve_pat(mod_tree, mod_id, arena, *ep, allow_scrutinee_fallback, map, limit - 1u32);
                            }
                            PatElem::Rest { .. } => {}
                        }
                    }
                }
                PatKind::Path(pq) => {
                    let res = match pq {
                        ExprPathOrQual::Path(tp) => {
                            let r = self.resolve_type_path(mod_tree, mod_id, tp, Namespace::Value);
                            match r {
                                Resolution::Err => {
                                    if allow_scrutinee_fallback && tp.segs.len() == 1usize {
                                        Resolution::ScrutineeVariantPending(tp.span)
                                    } else {
                                        Resolution::Err
                                    }
                                }
                                ok => ok,
                            }
                        }
                        ExprPathOrQual::Qual(qp) => {
                            self.resolve_qual_path(mod_tree, mod_id, arena, qp, Namespace::Value, map, limit - 1u32)
                        }
                    };
                    let _ = map.pat_res.insert(pat_id, res);
                }
                PatKind::Or(alts) => {
                    for i in 0usize..alts.len() {
                        self.resolve_pat(mod_tree, mod_id, arena, alts[i], allow_scrutinee_fallback, map, limit - 1u32);
                    }
                }
            },
        }
    }

    fn resolve_clauses(
        &mut self,
        mod_tree: &ModTree,
        mod_id: ModId,
        arena: &AstArena,
        clauses: IdRange<crate::parse::Clause>,
        is_law: bool,
        is_loop: bool,
        map: &mut ResolveMap,
        limit: u32,
    ) with Diag + Alloc
        decreases limit
    {
        if limit == 0u32 {
            return;
        }
        let saved_old = self.old_ctx;
        for i in 0u32..clauses.len() {
            let cid = clauses.at(i);
            match arena.clauses.get(cid) {
                Option::None => {}
                Option::Some(cl) => {
                    self.old_ctx = if is_law {
                        OldContext::RefusedLaw
                    } else {
                        match cl.kind {
                            ClauseKind::Requires => OldContext::RefusedRequires,
                            ClauseKind::Decreases => {
                                if is_loop {
                                    OldContext::Allowed
                                } else {
                                    OldContext::RefusedFnDecreases
                                }
                            }
                            ClauseKind::OkIf
                            | ClauseKind::Ensures
                            | ClauseKind::Exits
                            | ClauseKind::Invariant => OldContext::Allowed,
                        }
                    };
                    self.resolve_expr(mod_tree, mod_id, arena, cl.expr, map, limit - 1u32);
                    match &cl.by_call {
                        Option::Some(cj) => {
                            let outcome = self.resolve_by_call(mod_tree, mod_id, arena, cj, map, limit - 1u32);
                            let _ = map.clause_by_res.insert(cid, outcome);
                        }
                        Option::None => {}
                    }
                    match cl.label {
                        Option::Some(lsp) => {
                            let lname = self.span_text(lsp);
                            let lid = self.fresh_local();
                            self.bind_in_top_rib(lname, Resolution::ClauseLabel(lid), true);
                        }
                        Option::None => {}
                    }
                }
            }
        }
        self.old_ctx = saved_old;
    }

    fn resolve_block(
        &mut self,
        mod_tree: &ModTree,
        mod_id: ModId,
        arena: &AstArena,
        bid: BlockId,
        map: &mut ResolveMap,
        limit: u32,
    ) with Diag + Alloc
        decreases limit
    {
        if limit == 0u32 {
            return;
        }
        self.push_rib(RibKind::NormalBlock);
        match arena.blocks.get(bid) {
            Option::None => {}
            Option::Some(blk) => {
                for i in 0u32..blk.stmts.len() {
                    self.resolve_stmt(mod_tree, mod_id, arena, blk.stmts.at(i), map, limit - 1u32);
                }
                match blk.tail {
                    Option::Some(te) => {
                        self.resolve_expr(mod_tree, mod_id, arena, te, map, limit - 1u32);
                    }
                    Option::None => {}
                }
            }
        }
        self.pop_rib();
    }

    fn resolve_stmt(
        &mut self,
        mod_tree: &ModTree,
        mod_id: ModId,
        arena: &AstArena,
        sid: StmtId,
        map: &mut ResolveMap,
        limit: u32,
    ) with Diag + Alloc
        decreases limit
    {
        if limit == 0u32 {
            return;
        }
        match arena.stmts.get(sid) {
            Option::None => {}
            Option::Some(st) => match &st.kind {
                StmtKind::Empty => {}
                StmtKind::LocalItem(iid) => {
                    self.resolve_item_body(mod_tree, mod_id, arena, *iid, map, limit - 1u32);
                }
                StmtKind::Let { pat, ty, init, else_block, .. } => {
                    self.resolve_expr(mod_tree, mod_id, arena, *init, map, limit - 1u32);
                    match ty {
                        Option::Some(tid) => {
                            self.resolve_type(mod_tree, mod_id, arena, *tid, map, limit - 1u32);
                        }
                        Option::None => {}
                    }
                    self.resolve_pat(mod_tree, mod_id, arena, *pat, else_block.is_some(), map, limit - 1u32);
                    match else_block {
                        Option::Some(eb) => {
                            self.resolve_block(mod_tree, mod_id, arena, *eb, map, limit - 1u32);
                        }
                        Option::None => {}
                    }
                }
                StmtKind::GhostBlock(eid) => {
                    let saved = self.old_ctx;
                    if saved == OldContext::Normal {
                        self.old_ctx = OldContext::Allowed;
                    }
                    self.resolve_expr(mod_tree, mod_id, arena, *eid, map, limit - 1u32);
                    self.old_ctx = saved;
                }
                StmtKind::GhostAssign { lhs, rhs, .. } | StmtKind::Assign { lhs, rhs, .. } => {
                    self.resolve_expr(mod_tree, mod_id, arena, *lhs, map, limit - 1u32);
                    self.resolve_expr(mod_tree, mod_id, arena, *rhs, map, limit - 1u32);
                }
                StmtKind::GhostExpr { expr, by_just } => {
                    let saved = self.old_ctx;
                    if saved == OldContext::Normal {
                        self.old_ctx = OldContext::Allowed;
                    }
                    self.resolve_expr(mod_tree, mod_id, arena, *expr, map, limit - 1u32);
                    match by_just {
                        Option::Some(GhostBy::Call(cj)) => {
                            let _ = self.resolve_by_call(mod_tree, mod_id, arena, cj, map, limit - 1u32);
                        }
                        Option::Some(GhostBy::Block(bid)) => {
                            self.resolve_block(mod_tree, mod_id, arena, *bid, map, limit - 1u32);
                        }
                        Option::None => {}
                    }
                    self.old_ctx = saved;
                }
                StmtKind::Assert { label, pred, by_just } => {
                    let saved = self.old_ctx;
                    if saved == OldContext::Normal {
                        self.old_ctx = OldContext::Allowed;
                    }
                    self.resolve_expr(mod_tree, mod_id, arena, *pred, map, limit - 1u32);
                    match by_just {
                        Option::Some(AssertBy::Call(cj)) => {
                            let _ = self.resolve_by_call(mod_tree, mod_id, arena, cj, map, limit - 1u32);
                        }
                        Option::Some(AssertBy::Block(bid)) => {
                            self.resolve_block(mod_tree, mod_id, arena, *bid, map, limit - 1u32);
                        }
                        Option::Some(AssertBy::Calc(eid)) | Option::Some(AssertBy::Quant(eid)) => {
                            self.resolve_expr(mod_tree, mod_id, arena, *eid, map, limit - 1u32);
                        }
                        Option::None => {}
                    }
                    self.old_ctx = saved;
                    match label {
                        Option::Some(lsp) => {
                            let lname = self.span_text(*lsp);
                            let lid = self.fresh_local();
                            self.bind_in_top_rib(lname, Resolution::ClauseLabel(lid), true);
                        }
                        Option::None => {}
                    }
                }
                StmtKind::Defer(bid) => {
                    self.resolve_block(mod_tree, mod_id, arena, *bid, map, limit - 1u32);
                }
                StmtKind::Expr { expr, by_just, .. } => {
                    self.resolve_expr(mod_tree, mod_id, arena, *expr, map, limit - 1u32);
                    match by_just {
                        Option::Some(GhostBy::Call(cj)) => {
                            let _ = self.resolve_by_call(mod_tree, mod_id, arena, cj, map, limit - 1u32);
                        }
                        Option::Some(GhostBy::Block(bid)) => {
                            self.resolve_block(mod_tree, mod_id, arena, *bid, map, limit - 1u32);
                        }
                        Option::None => {}
                    }
                }
            },
        }
    }

    fn resolve_expr(
        &mut self,
        mod_tree: &ModTree,
        mod_id: ModId,
        arena: &AstArena,
        eid: ExprId,
        map: &mut ResolveMap,
        limit: u32,
    ) with Diag + Alloc
        decreases limit
    {
        if limit == 0u32 {
            return;
        }
        match arena.exprs.get(eid) {
            Option::None => {}
            Option::Some(expr) => match &expr.kind {
                ExprKind::Lit(_) | ExprKind::Continue { .. } | ExprKind::Splice(_) | ExprKind::Error => {}
                ExprKind::Path(tp) => {
                    let res = self.resolve_type_path(mod_tree, mod_id, tp, Namespace::Value);
                    let _ = map.expr_res.insert(eid, res);
                    for i in 0usize..tp.segs.len() {
                        match &tp.segs[i].args {
                            Option::Some(args) => {
                                self.resolve_generic_args(mod_tree, mod_id, arena, args.as_slice(), map, limit - 1u32);
                            }
                            Option::None => {}
                        }
                    }
                }
                ExprKind::QualPath(qp) => {
                    let res = self.resolve_qual_path(mod_tree, mod_id, arena, qp, Namespace::Value, map, limit - 1u32);
                    let _ = map.expr_res.insert(eid, res);
                }
                ExprKind::Tuple(args) => {
                    for i in 0usize..args.len() {
                        self.resolve_expr(mod_tree, mod_id, arena, args[i].expr, map, limit - 1u32);
                    }
                }
                ExprKind::Array(es) => {
                    for i in 0usize..es.len() {
                        self.resolve_expr(mod_tree, mod_id, arena, es[i], map, limit - 1u32);
                    }
                }
                ExprKind::Repeat { elem, count } => {
                    self.resolve_expr(mod_tree, mod_id, arena, *elem, map, limit - 1u32);
                    self.resolve_expr(mod_tree, mod_id, arena, *count, map, limit - 1u32);
                }
                ExprKind::StructLit { path, fields, base } => {
                    let res = self.resolve_type_path(mod_tree, mod_id, path, Namespace::Type);
                    let _ = map.expr_res.insert(eid, res);
                    for i in 0usize..fields.len() {
                        match &fields[i] {
                            FieldInitAst::Field { name, value, .. } => match value {
                                Option::Some(ve) => {
                                    self.resolve_expr(mod_tree, mod_id, arena, *ve, map, limit - 1u32);
                                }
                                Option::None => {
                                    let nm = self.span_text(*name);
                                    let _ = self.lookup_lexical(&nm, self.current_hygiene);
                                }
                            },
                            FieldInitAst::Splice(_) => {}
                        }
                    }
                    match base {
                        Option::Some(be) => {
                            self.resolve_expr(mod_tree, mod_id, arena, *be, map, limit - 1u32);
                        }
                        Option::None => {}
                    }
                }
                ExprKind::Field { base, .. }
                | ExprKind::TupleIndex { base, .. }
                | ExprKind::Try(base)
                | ExprKind::Unary { operand: base, .. }
                | ExprKind::Labeled { body: base, .. } => {
                    self.resolve_expr(mod_tree, mod_id, arena, *base, map, limit - 1u32);
                }
                ExprKind::Call { callee, args } => {
                    self.resolve_expr(mod_tree, mod_id, arena, *callee, map, limit - 1u32);
                    for i in 0usize..args.len() {
                        self.resolve_expr(mod_tree, mod_id, arena, args[i].expr, map, limit - 1u32);
                    }
                }
                ExprKind::MethodCall { receiver, turbofish, args, .. } => {
                    self.resolve_expr(mod_tree, mod_id, arena, *receiver, map, limit - 1u32);
                    match turbofish {
                        Option::Some(tf) => {
                            self.resolve_generic_args(mod_tree, mod_id, arena, tf.as_slice(), map, limit - 1u32);
                        }
                        Option::None => {}
                    }
                    for i in 0usize..args.len() {
                        self.resolve_expr(mod_tree, mod_id, arena, args[i].expr, map, limit - 1u32);
                    }
                }
                ExprKind::Index { base, index } => {
                    self.resolve_expr(mod_tree, mod_id, arena, *base, map, limit - 1u32);
                    self.resolve_expr(mod_tree, mod_id, arena, *index, map, limit - 1u32);
                }
                ExprKind::Binary { lhs, rhs, .. } => {
                    self.resolve_expr(mod_tree, mod_id, arena, *lhs, map, limit - 1u32);
                    self.resolve_expr(mod_tree, mod_id, arena, *rhs, map, limit - 1u32);
                }
                ExprKind::Cast { expr: inner, target } => {
                    self.resolve_expr(mod_tree, mod_id, arena, *inner, map, limit - 1u32);
                    if target.segs.len() == 1usize {
                        let (tn, _) = self.path_seg_text(target.segs[0usize]);
                        match classify_prim_ty(tn.as_str()) {
                            Option::Some(p) => {
                                let _ = map.expr_res.insert(eid, Resolution::PrimTy(p));
                            }
                            Option::None => {}
                        }
                    }
                }
                ExprKind::Range { lo, hi, .. } => {
                    match lo {
                        Option::Some(le) => self.resolve_expr(mod_tree, mod_id, arena, *le, map, limit - 1u32),
                        Option::None => {}
                    }
                    match hi {
                        Option::Some(he) => self.resolve_expr(mod_tree, mod_id, arena, *he, map, limit - 1u32),
                        Option::None => {}
                    }
                }
                ExprKind::Return(val) | ExprKind::Break { value: val, .. } | ExprKind::Resume(val) => {
                    match val {
                        Option::Some(ve) => self.resolve_expr(mod_tree, mod_id, arena, *ve, map, limit - 1u32),
                        Option::None => {}
                    }
                }
                ExprKind::Closure { params, body, .. } => {
                    self.push_rib(RibKind::FnParams);
                    for i in 0usize..params.len() {
                        match params[i].ty {
                            Option::Some(tid) => {
                                self.resolve_type(mod_tree, mod_id, arena, tid, map, limit - 1u32);
                            }
                            Option::None => {}
                        }
                        self.resolve_pat(mod_tree, mod_id, arena, params[i].pat, false, map, limit - 1u32);
                    }
                    match body {
                        ClosureBody::TypedBlock { ret, row, clauses, body: bid } => {
                            self.resolve_ret_type(mod_tree, mod_id, arena, ret, map, limit - 1u32);
                            match row {
                                Option::Some(r) => self.resolve_row(mod_tree, mod_id, arena, r, map, limit - 1u32),
                                Option::None => {}
                            }
                            self.push_rib(RibKind::ClauseLabels);
                            self.resolve_clauses(mod_tree, mod_id, arena, *clauses, false, false, map, limit - 1u32);
                            self.resolve_block(mod_tree, mod_id, arena, *bid, map, limit - 1u32);
                            self.pop_rib();
                        }
                        ClosureBody::Expr(be) => {
                            self.resolve_expr(mod_tree, mod_id, arena, *be, map, limit - 1u32);
                        }
                        ClosureBody::Assign { lhs, rhs, .. } => {
                            self.resolve_expr(mod_tree, mod_id, arena, *lhs, map, limit - 1u32);
                            self.resolve_expr(mod_tree, mod_id, arena, *rhs, map, limit - 1u32);
                        }
                    }
                    self.pop_rib();
                }
                ExprKind::Block(bid) => {
                    self.resolve_block(mod_tree, mod_id, arena, *bid, map, limit - 1u32);
                }
                ExprKind::If { cond, then_block, else_expr } => {
                    self.push_rib(RibKind::MatchArm);
                    self.resolve_expr(mod_tree, mod_id, arena, *cond, map, limit - 1u32);
                    self.resolve_block(mod_tree, mod_id, arena, *then_block, map, limit - 1u32);
                    self.pop_rib();
                    match else_expr {
                        Option::Some(ee) => {
                            self.resolve_expr(mod_tree, mod_id, arena, *ee, map, limit - 1u32);
                        }
                        Option::None => {}
                    }
                }
                ExprKind::CondLet { pat, scrutinee } => {
                    self.resolve_expr(mod_tree, mod_id, arena, *scrutinee, map, limit - 1u32);
                    self.resolve_pat(mod_tree, mod_id, arena, *pat, true, map, limit - 1u32);
                }
                ExprKind::Match { scrutinee, arms } => {
                    self.resolve_expr(mod_tree, mod_id, arena, *scrutinee, map, limit - 1u32);
                    for i in 0u32..arms.len() {
                        match arena.arms.get(arms.at(i)) {
                            Option::Some(MatchArm::Arm { pat, guard, body, .. }) => {
                                self.push_rib(RibKind::MatchArm);
                                self.resolve_pat(mod_tree, mod_id, arena, *pat, true, map, limit - 1u32);
                                match guard {
                                    Option::Some(ge) => {
                                        self.resolve_expr(mod_tree, mod_id, arena, *ge, map, limit - 1u32);
                                    }
                                    Option::None => {}
                                }
                                match body {
                                    ArmBody::Expr(be) => {
                                        self.resolve_expr(mod_tree, mod_id, arena, *be, map, limit - 1u32);
                                    }
                                    ArmBody::Assign { lhs, rhs, .. } => {
                                        self.resolve_expr(mod_tree, mod_id, arena, *lhs, map, limit - 1u32);
                                        self.resolve_expr(mod_tree, mod_id, arena, *rhs, map, limit - 1u32);
                                    }
                                }
                                self.pop_rib();
                            }
                            _ => {}
                        }
                    }
                }
                ExprKind::Loop { clauses, body } => {
                    self.push_rib(RibKind::LoopHead);
                    self.resolve_clauses(mod_tree, mod_id, arena, *clauses, false, true, map, limit - 1u32);
                    self.resolve_block(mod_tree, mod_id, arena, *body, map, limit - 1u32);
                    self.pop_rib();
                }
                ExprKind::While { cond, clauses, body } => {
                    self.push_rib(RibKind::LoopHead);
                    self.resolve_expr(mod_tree, mod_id, arena, *cond, map, limit - 1u32);
                    self.resolve_clauses(mod_tree, mod_id, arena, *clauses, false, true, map, limit - 1u32);
                    self.resolve_block(mod_tree, mod_id, arena, *body, map, limit - 1u32);
                    self.pop_rib();
                }
                ExprKind::For { pat, iter_name, iter_expr, clauses, body } => {
                    self.resolve_expr(mod_tree, mod_id, arena, *iter_expr, map, limit - 1u32);
                    self.push_rib(RibKind::LoopHead);
                    match iter_name {
                        Option::Some(isp) => {
                            let iname = self.span_text(*isp);
                            let ilid = self.fresh_local();
                            self.bind_in_top_rib(iname, Resolution::Local(ilid), false);
                        }
                        Option::None => {}
                    }
                    self.resolve_pat(mod_tree, mod_id, arena, *pat, false, map, limit - 1u32);
                    self.resolve_clauses(mod_tree, mod_id, arena, *clauses, false, true, map, limit - 1u32);
                    self.resolve_block(mod_tree, mod_id, arena, *body, map, limit - 1u32);
                    self.pop_rib();
                }
                ExprKind::Handle { scrutinee, invariants, arms } => {
                    self.resolve_expr(mod_tree, mod_id, arena, *scrutinee, map, limit - 1u32);
                    self.push_rib(RibKind::ClauseLabels);
                    self.resolve_clauses(mod_tree, mod_id, arena, *invariants, false, true, map, limit - 1u32);
                    for i in 0u32..arms.len() {
                        match arena.handler_arms.get(arms.at(i)) {
                            Option::Some(arm) => {
                                let _ = self.resolve_type_path(mod_tree, mod_id, &arm.op_path, Namespace::Value);
                                self.push_rib(RibKind::HandlerArm);
                                for p in 0usize..arm.params.len() {
                                    self.resolve_pat(mod_tree, mod_id, arena, arm.params[p], false, map, limit - 1u32);
                                }
                                match &arm.body {
                                    ArmBody::Expr(be) => {
                                        self.resolve_expr(mod_tree, mod_id, arena, *be, map, limit - 1u32);
                                    }
                                    ArmBody::Assign { lhs, rhs, .. } => {
                                        self.resolve_expr(mod_tree, mod_id, arena, *lhs, map, limit - 1u32);
                                        self.resolve_expr(mod_tree, mod_id, arena, *rhs, map, limit - 1u32);
                                    }
                                }
                                self.pop_rib();
                            }
                            Option::None => {}
                        }
                    }
                    self.pop_rib();
                }
                ExprKind::Quant { binders, body, .. } => {
                    self.push_rib(RibKind::QuantBinders);
                    for i in 0usize..binders.len() {
                        match &binders[i] {
                            QuantBinder::Bounded { pat, domain, .. } => {
                                self.resolve_expr(mod_tree, mod_id, arena, *domain, map, limit - 1u32);
                                self.resolve_pat(mod_tree, mod_id, arena, *pat, false, map, limit - 1u32);
                            }
                            QuantBinder::Typed { pat, ty, .. } => {
                                self.resolve_type(mod_tree, mod_id, arena, *ty, map, limit - 1u32);
                                self.resolve_pat(mod_tree, mod_id, arena, *pat, false, map, limit - 1u32);
                            }
                        }
                    }
                    self.resolve_block(mod_tree, mod_id, arena, *body, map, limit - 1u32);
                    self.pop_rib();
                }
                ExprKind::Calc { start, steps } => {
                    self.resolve_expr(mod_tree, mod_id, arena, *start, map, limit - 1u32);
                    for i in 0usize..steps.len() {
                        self.resolve_expr(mod_tree, mod_id, arena, steps[i].rhs, map, limit - 1u32);
                        match &steps[i].by_just {
                            Option::Some(GhostBy::Call(cj)) => {
                                let _ = self.resolve_by_call(mod_tree, mod_id, arena, cj, map, limit - 1u32);
                            }
                            Option::Some(GhostBy::Block(bid)) => {
                                self.resolve_block(mod_tree, mod_id, arena, *bid, map, limit - 1u32);
                            }
                            Option::None => {}
                        }
                    }
                }
                ExprKind::Induction { principle, arms, .. } => {
                    let pres = self.resolve_type_path(mod_tree, mod_id, principle, Namespace::Value);
                    let _ = map.expr_res.insert(eid, pres);
                    for i in 0u32..arms.len() {
                        match arena.ind_arms.get(arms.at(i)) {
                            Option::Some(arm) => {
                                self.push_rib(RibKind::MatchArm);
                                for p in 0usize..arm.params.len() {
                                    self.resolve_pat(mod_tree, mod_id, arena, arm.params[p], false, map, limit - 1u32);
                                }
                                match &arm.body {
                                    ArmBody::Expr(be) => {
                                        self.resolve_expr(mod_tree, mod_id, arena, *be, map, limit - 1u32);
                                    }
                                    ArmBody::Assign { lhs, rhs, .. } => {
                                        self.resolve_expr(mod_tree, mod_id, arena, *lhs, map, limit - 1u32);
                                        self.resolve_expr(mod_tree, mod_id, arena, *rhs, map, limit - 1u32);
                                    }
                                }
                                self.pop_rib();
                            }
                            Option::None => {}
                        }
                    }
                }
                ExprKind::Quote { payload, .. } => {
                    let saved_hyg = self.current_hygiene;
                    let fresh_m = self.fresh_hygiene();
                    self.current_hygiene = fresh_m;
                    self.push_rib(RibKind::QuoteHygiene(fresh_m));
                    match payload {
                        QuotePayload::Expr(qe) => {
                            self.resolve_expr(mod_tree, mod_id, arena, *qe, map, limit - 1u32);
                        }
                        QuotePayload::Type(qt) => {
                            self.resolve_type(mod_tree, mod_id, arena, *qt, map, limit - 1u32);
                        }
                        QuotePayload::Pat(qp) => {
                            self.resolve_pat(mod_tree, mod_id, arena, *qp, false, map, limit - 1u32);
                        }
                        QuotePayload::Items(items) => {
                            for i in 0u32..items.len() {
                                self.resolve_item_body(mod_tree, mod_id, arena, items.at(i), map, limit - 1u32);
                            }
                        }
                        QuotePayload::Arm(_) => {}
                    }
                    self.pop_rib();
                    self.current_hygiene = saved_hyg;
                }
                ExprKind::ByExpr(cj) => {
                    let _ = self.resolve_by_call(mod_tree, mod_id, arena, cj, map, limit - 1u32);
                }
            },
        }
    }

    fn resolve_ret_type(
        &mut self,
        mod_tree: &ModTree,
        mod_id: ModId,
        arena: &AstArena,
        ret: &RetTypeAst,
        map: &mut ResolveMap,
        limit: u32,
    ) with Diag + Alloc
        decreases limit
    {
        if limit == 0u32 {
            return;
        }
        match ret {
            RetTypeAst::Unnamed(tid) => {
                self.resolve_type(mod_tree, mod_id, arena, *tid, map, limit - 1u32);
            }
            RetTypeAst::Named(parts, _) => {
                for i in 0usize..parts.len() {
                    self.resolve_type(mod_tree, mod_id, arena, parts[i].ty, map, limit - 1u32);
                }
            }
        }
    }

    fn resolve_params(
        &mut self,
        mod_tree: &ModTree,
        mod_id: ModId,
        arena: &AstArena,
        params: &ParamsAst,
        map: &mut ResolveMap,
        limit: u32,
    ) with Diag + Alloc
        decreases limit
    {
        if limit == 0u32 {
            return;
        }
        if params.self_param.is_some() {
            let sid = self.fresh_local();
            self.bind_in_top_rib(String::from_str("self"), Resolution::Local(sid), false);
        }
        for i in 0usize..params.params.len() {
            self.resolve_type(mod_tree, mod_id, arena, params.params[i].ty, map, limit - 1u32);
            self.resolve_pat(mod_tree, mod_id, arena, params.params[i].pat, false, map, limit - 1u32);
        }
    }

    fn resolve_fn_tail_and_body(
        &mut self,
        mod_tree: &ModTree,
        mod_id: ModId,
        arena: &AstArena,
        tail: &FnTail,
        body: Option<BlockId>,
        map: &mut ResolveMap,
        limit: u32,
    ) with Diag + Alloc
        decreases limit
    {
        if limit == 0u32 {
            return;
        }
        match &tail.ret {
            Option::Some(r) => self.resolve_ret_type(mod_tree, mod_id, arena, r, map, limit - 1u32),
            Option::None => {}
        }
        match &tail.row {
            Option::Some(r) => self.resolve_row(mod_tree, mod_id, arena, r, map, limit - 1u32),
            Option::None => {}
        }
        for i in 0usize..tail.where_preds.len() {
            match &tail.where_preds[i] {
                WherePredAst::Bound { subject, bounds, .. } => {
                    self.resolve_type(mod_tree, mod_id, arena, *subject, map, limit - 1u32);
                    self.resolve_bounds(mod_tree, mod_id, arena, bounds.as_slice(), map, limit - 1u32);
                }
                WherePredAst::Splice(_) => {}
            }
        }
        self.push_rib(RibKind::ClauseLabels);
        // Bind named result binders only while resolving ensures clauses; keep them visible in clauses.
        self.push_rib(RibKind::NamedResults);
        match &tail.ret {
            Option::Some(RetTypeAst::Named(parts, _)) => {
                for i in 0usize..parts.len() {
                    let rname = self.span_text(parts[i].name);
                    let rlid = self.fresh_local();
                    self.bind_in_top_rib(rname, Resolution::Local(rlid), false);
                }
            }
            _ => {}
        }
        self.resolve_clauses(mod_tree, mod_id, arena, tail.clauses, false, false, map, limit - 1u32);
        self.pop_rib();
        match body {
            Option::Some(bid) => {
                self.resolve_block(mod_tree, mod_id, arena, bid, map, limit - 1u32);
            }
            Option::None => {}
        }
        self.pop_rib();
    }

    fn resolve_fn_item(
        &mut self,
        mod_tree: &ModTree,
        mod_id: ModId,
        arena: &AstArena,
        f: &FnItem,
        map: &mut ResolveMap,
        limit: u32,
    ) with Diag + Alloc
        decreases limit
    {
        if limit == 0u32 {
            return;
        }
        self.push_rib(RibKind::FnParams);
        self.bind_generic_params(mod_tree, mod_id, arena, f.generics.as_slice(), map, limit - 1u32);
        self.resolve_params(mod_tree, mod_id, arena, &f.params, map, limit - 1u32);
        self.resolve_fn_tail_and_body(mod_tree, mod_id, arena, &f.tail, f.body, map, limit - 1u32);
        self.pop_rib();
    }

    fn resolve_law_item(
        &mut self,
        mod_tree: &ModTree,
        mod_id: ModId,
        arena: &AstArena,
        l: &LawItem,
        map: &mut ResolveMap,
        limit: u32,
    ) with Diag + Alloc
        decreases limit
    {
        if limit == 0u32 {
            return;
        }
        self.push_rib(RibKind::FnParams);
        self.bind_generic_params(mod_tree, mod_id, arena, l.generics.as_slice(), map, limit - 1u32);
        self.resolve_params(mod_tree, mod_id, arena, &l.params, map, limit - 1u32);
        match &l.row {
            Option::Some(r) => self.resolve_row(mod_tree, mod_id, arena, r, map, limit - 1u32),
            Option::None => {}
        }
        self.push_rib(RibKind::ClauseLabels);
        self.resolve_clauses(mod_tree, mod_id, arena, l.clauses, true, false, map, limit - 1u32);
        match &l.body {
            LawBody::None => {}
            LawBody::Block(bid) => {
                let saved = self.old_ctx;
                self.old_ctx = OldContext::RefusedLaw;
                self.resolve_block(mod_tree, mod_id, arena, *bid, map, limit - 1u32);
                self.old_ctx = saved;
            }
            LawBody::ByCall(cj) => {
                let _ = self.resolve_by_call(mod_tree, mod_id, arena, cj, map, limit - 1u32);
            }
        }
        self.pop_rib();
        self.pop_rib();
    }

    fn resolve_item_body(
        &mut self,
        mod_tree: &ModTree,
        mod_id: ModId,
        arena: &AstArena,
        iid: ItemId,
        map: &mut ResolveMap,
        limit: u32,
    ) with Diag + Alloc
        decreases limit
    {
        if limit == 0u32 {
            return;
        }
        match arena.items.get(iid) {
            Option::None => {}
            Option::Some(it) => {
                for a in 0u32..it.meta.attrs.len() {
                    self.resolve_attr_id(mod_tree, mod_id, arena, it.meta.attrs.at(a), map);
                }
                match &it.kind {
                    ItemKind::Fn(f) => {
                        self.resolve_fn_item(mod_tree, mod_id, arena, f, map, limit - 1u32);
                    }
                    ItemKind::AsmFn(f) => {
                        self.push_rib(RibKind::FnParams);
                        self.resolve_params(mod_tree, mod_id, arena, &f.params, map, limit - 1u32);
                        self.resolve_fn_tail_and_body(mod_tree, mod_id, arena, &f.tail, Option::None, map, limit - 1u32);
                        self.pop_rib();
                    }
                    ItemKind::Law(l) => {
                        self.resolve_law_item(mod_tree, mod_id, arena, l, map, limit - 1u32);
                    }
                    ItemKind::Struct(s) => {
                        let saved_self = self.current_self_def;
                        self.current_self_def = map.def_for_item(iid);
                        self.push_rib(RibKind::FnParams);
                        self.bind_generic_params(mod_tree, mod_id, arena, s.generics.as_slice(), map, limit - 1u32);
                        match &s.body {
                            StructBodyAst::Record(fs) => {
                                for i in 0usize..fs.len() {
                                    match &fs[i] {
                                        FieldDeclAst::Field { ty, .. } => {
                                            self.resolve_type(mod_tree, mod_id, arena, *ty, map, limit - 1u32);
                                        }
                                        FieldDeclAst::Splice(_) => {}
                                    }
                                }
                            }
                            StructBodyAst::Tuple(fs) => {
                                for i in 0usize..fs.len() {
                                    self.resolve_type(mod_tree, mod_id, arena, fs[i].ty, map, limit - 1u32);
                                }
                            }
                            StructBodyAst::Unit => {}
                        }
                        if s.invariants.len() > 0usize {
                            let sid = self.fresh_local();
                            self.bind_in_top_rib(String::from_str("self"), Resolution::Local(sid), false);
                            for i in 0usize..s.invariants.len() {
                                self.resolve_block(mod_tree, mod_id, arena, s.invariants[i].body, map, limit - 1u32);
                            }
                        }
                        self.pop_rib();
                        self.current_self_def = saved_self;
                    }
                    ItemKind::Enum(en) => {
                        let saved_self = self.current_self_def;
                        self.current_self_def = map.def_for_item(iid);
                        self.push_rib(RibKind::FnParams);
                        self.bind_generic_params(mod_tree, mod_id, arena, en.generics.as_slice(), map, limit - 1u32);
                        for vi in 0usize..en.variants.len() {
                            match &en.variants[vi].body {
                                StructBodyAst::Record(fs) => {
                                    for i in 0usize..fs.len() {
                                        match &fs[i] {
                                            FieldDeclAst::Field { ty, .. } => {
                                                self.resolve_type(mod_tree, mod_id, arena, *ty, map, limit - 1u32);
                                            }
                                            FieldDeclAst::Splice(_) => {}
                                        }
                                    }
                                }
                                StructBodyAst::Tuple(fs) => {
                                    for i in 0usize..fs.len() {
                                        self.resolve_type(mod_tree, mod_id, arena, fs[i].ty, map, limit - 1u32);
                                    }
                                }
                                StructBodyAst::Unit => {}
                            }
                            match en.variants[vi].discr {
                                Option::Some(de) => {
                                    self.resolve_expr(mod_tree, mod_id, arena, de, map, limit - 1u32);
                                }
                                Option::None => {}
                            }
                        }
                        self.pop_rib();
                        self.current_self_def = saved_self;
                    }
                    ItemKind::TypeAlias(ta) => {
                        self.push_rib(RibKind::FnParams);
                        self.bind_generic_params(mod_tree, mod_id, arena, ta.generics.as_slice(), map, limit - 1u32);
                        match ta.aliased {
                            Option::Some(t) => self.resolve_type(mod_tree, mod_id, arena, t, map, limit - 1u32),
                            Option::None => {}
                        }
                        self.pop_rib();
                    }
                    ItemKind::Trait(tr) => {
                        let saved_self = self.current_self_def;
                        self.current_self_def = map.def_for_item(iid);
                        self.push_rib(RibKind::FnParams);
                        self.bind_generic_params(mod_tree, mod_id, arena, tr.generics.as_slice(), map, limit - 1u32);
                        self.resolve_bounds(mod_tree, mod_id, arena, tr.supertraits.as_slice(), map, limit - 1u32);
                        for i in 0usize..tr.members.len() {
                            match &tr.members[i].kind {
                                TraitMemberKind::Fn(f) => {
                                    self.resolve_fn_item(mod_tree, mod_id, arena, f, map, limit - 1u32);
                                }
                                TraitMemberKind::Law(l) => {
                                    self.resolve_law_item(mod_tree, mod_id, arena, l, map, limit - 1u32);
                                }
                                TraitMemberKind::AssocType { bounds, default_ty, .. } => {
                                    self.resolve_bounds(mod_tree, mod_id, arena, bounds.as_slice(), map, limit - 1u32);
                                    match default_ty {
                                        Option::Some(dt) => {
                                            self.resolve_type(mod_tree, mod_id, arena, *dt, map, limit - 1u32);
                                        }
                                        Option::None => {}
                                    }
                                }
                                TraitMemberKind::AssocConst { ty, default_val, .. } => {
                                    self.resolve_type(mod_tree, mod_id, arena, *ty, map, limit - 1u32);
                                    match default_val {
                                        Option::Some(dv) => {
                                            self.resolve_expr(mod_tree, mod_id, arena, *dv, map, limit - 1u32);
                                        }
                                        Option::None => {}
                                    }
                                }
                                TraitMemberKind::AssocEffect { .. } => {}
                            }
                        }
                        self.pop_rib();
                        self.current_self_def = saved_self;
                    }
                    ItemKind::Impl(im) => {
                        let saved_self = self.current_self_def;
                        self.push_rib(RibKind::FnParams);
                        self.bind_generic_params(mod_tree, mod_id, arena, im.generics.as_slice(), map, limit - 1u32);
                        self.resolve_type(mod_tree, mod_id, arena, im.self_ty, map, limit - 1u32);
                        match map.type_res.get(&im.self_ty) {
                            Option::Some(Resolution::Def(_, sd)) => {
                                self.current_self_def = Option::Some(*sd);
                            }
                            _ => {}
                        }
                        match im.trait_ty {
                            Option::Some(tt) => {
                                self.resolve_type(mod_tree, mod_id, arena, tt, map, limit - 1u32);
                            }
                            Option::None => {}
                        }
                        // Register inherent & trait impl members in `self.assoc` for Self::member resolution.
                        for i in 0usize..im.members.len() {
                            match &im.members[i].kind {
                                ImplMemberKind::Fn(f) => {
                                    let (mn, msp) = self.decl_ident_text(f.name);
                                    match self.current_self_def {
                                        Option::Some(sd) => {
                                            let md = self.fresh_def();
                                            map.defs.push(DefInfo {
                                                id: md,
                                                kind: DefKind::Fn,
                                                def_mod: mod_id,
                                                name: mn.clone(),
                                                vis: self.lower_vis(&im.members[i].mods.vis, mod_id),
                                                open_scope: OpenScope::Closed,
                                                is_ghost: im.members[i].mods.ghost_span.is_some(),
                                                is_linear: false,
                                                span: msp,
                                                expander_adds: Vec::new(),
                                                lang_key: Option::None,
                                            });
                                            self.assoc.insert_member(sd, mn, DefKind::Fn, md);
                                        }
                                        Option::None => {}
                                    }
                                    self.resolve_fn_item(mod_tree, mod_id, arena, f, map, limit - 1u32);
                                }
                                ImplMemberKind::Law(l) => {
                                    self.resolve_law_item(mod_tree, mod_id, arena, l, map, limit - 1u32);
                                }
                                ImplMemberKind::AssocTyDef { ty, .. } => {
                                    self.resolve_type(mod_tree, mod_id, arena, *ty, map, limit - 1u32);
                                }
                                ImplMemberKind::AssocConstDef { ty, value, .. } => {
                                    self.resolve_type(mod_tree, mod_id, arena, *ty, map, limit - 1u32);
                                    self.resolve_expr(mod_tree, mod_id, arena, *value, map, limit - 1u32);
                                }
                                ImplMemberKind::AssocEffDef { effects, .. } => {
                                    for j in 0usize..effects.len() {
                                        match &effects[j] {
                                            EffectRefAst::Path(tp) => {
                                                let _ = self.resolve_type_path(mod_tree, mod_id, tp, Namespace::Type);
                                            }
                                            EffectRefAst::QualPath(qp) => {
                                                let _ = self.resolve_qual_path(
                                                    mod_tree,
                                                    mod_id,
                                                    arena,
                                                    qp,
                                                    Namespace::Type,
                                                    map,
                                                    limit - 1u32,
                                                );
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        self.pop_rib();
                        self.current_self_def = saved_self;
                    }
                    ItemKind::Effect(ef) => {
                        self.push_rib(RibKind::FnParams);
                        self.bind_generic_params(mod_tree, mod_id, arena, ef.generics.as_slice(), map, limit - 1u32);
                        for i in 0usize..ef.members.len() {
                            match &ef.members[i].kind {
                                EffectMemberKind::Op(op) => {
                                    self.push_rib(RibKind::FnParams);
                                    self.resolve_params(mod_tree, mod_id, arena, &op.params, map, limit - 1u32);
                                    match &op.ret {
                                        Option::Some(rt) => {
                                            self.resolve_ret_type(mod_tree, mod_id, arena, rt, map, limit - 1u32);
                                        }
                                        Option::None => {}
                                    }
                                    self.push_rib(RibKind::ClauseLabels);
                                    self.resolve_clauses(mod_tree, mod_id, arena, op.clauses, false, false, map, limit - 1u32);
                                    self.pop_rib();
                                    self.pop_rib();
                                }
                                EffectMemberKind::GhostFn { func, .. } => {
                                    self.resolve_fn_item(mod_tree, mod_id, arena, func, map, limit - 1u32);
                                }
                            }
                        }
                        self.pop_rib();
                    }
                    ItemKind::EffectAlias(ea) => {
                        self.push_rib(RibKind::FnParams);
                        self.bind_generic_params(mod_tree, mod_id, arena, ea.generics.as_slice(), map, limit - 1u32);
                        for i in 0usize..ea.effects.len() {
                            match &ea.effects[i] {
                                EffectRefAst::Path(tp) => {
                                    let _ = self.resolve_type_path(mod_tree, mod_id, tp, Namespace::Type);
                                }
                                EffectRefAst::QualPath(qp) => {
                                    let _ = self.resolve_qual_path(
                                        mod_tree,
                                        mod_id,
                                        arena,
                                        qp,
                                        Namespace::Type,
                                        map,
                                        limit - 1u32,
                                    );
                                }
                            }
                        }
                        self.pop_rib();
                    }
                    ItemKind::Const(c) => {
                        self.resolve_type(mod_tree, mod_id, arena, c.ty, map, limit - 1u32);
                        self.resolve_expr(mod_tree, mod_id, arena, c.value, map, limit - 1u32);
                    }
                    ItemKind::Comptime(ct) => {
                        let _ = self.resolve_type_path(mod_tree, mod_id, &ct.callee, Namespace::Value);
                        for i in 0usize..ct.args.len() {
                            self.resolve_expr(mod_tree, mod_id, arena, ct.args[i], map, limit - 1u32);
                        }
                    }
                    ItemKind::Mod(_) | ItemKind::Use(_) | ItemKind::Splice(_) | ItemKind::Error => {}
                }
            }
        }
    }

    /// Resolves all parsed files of a crate:
    /// 1. Builds `ModTree` (`m.tl` + `m/`, rejecting `mod.tl`) and filters `#[cfg(..)]` items;
    /// 2. Collects module-level declarations into `(Type, Value, Attr)` namespaces;
    /// 3. Resolves `use` trees to fixpoint with per-namespace prelude shadowing & glob checks;
    /// 4. Resolves inner attributes `#![..]` after `use` collection;
    /// 5. Resolves all item signatures, contracts, `by` heads, patterns, and bodies.
    pub fn resolve_crate(
        &mut self,
        files: &[AstFile],
        arena: &AstArena,
    ) -> (map: ResolveMap) with Diag + Alloc
        requires files.len() > 0usize
        ensures map.mod_tree.krate == self.crate_id() && map.mod_tree.is_well_formed()
    {
        self.mod_scopes.clear();
        self.mod_child_index.clear();
        self.ribs.clear();
        self.old_ctx = OldContext::Normal;
        self.current_hygiene = HygieneMark::ROOT;
        self.current_self_def = Option::None;

        let mut nodes: Vec<ModNode> = Vec::with_capacity(files.len());
        nodes.push(ModNode {
            id: ModId::ROOT,
            krate: self.krate,
            parent: Option::None,
            name: String::new(),
            file: files[0usize].file,
            is_inline: false,
            vis: VisScope::Pub,
            children: Vec::new(),
        });
        self.mod_scopes.push(ModScope::new(ModId::ROOT));

        let mut map = ResolveMap {
            mod_tree: ModTree { krate: self.krate, nodes },
            defs: Vec::new(),
            item_defs: HashMap::new(),
            expr_res: HashMap::new(),
            type_res: HashMap::new(),
            pat_res: HashMap::new(),
            attr_res: HashMap::new(),
            clause_by_res: HashMap::new(),
            prelude_shadows: Vec::new(),
            lang_items: HashMap::new(),
        };

        // Pass 1: Build module tree & filter `#[cfg(..)]` items.
        let mut next_file_idx = 1usize;
        self.collect_mod_tree(
            ModId::ROOT,
            files[0usize].items,
            files[0usize].inner_attrs,
            files,
            &mut next_file_idx,
            arena,
            &mut map,
            64u32,
        );

        // Pass 2: Collect module-level declarations into `(Type, Value, Attr)` namespaces.
        let mut pending_uses: Vec<PendingUse> = Vec::new();
        self.collect_declarations(arena, &mut map, &mut pending_uses);

        // Pass 3: Resolve `use` trees to fixpoint.
        self.resolve_imports_fixpoint(&map.mod_tree, arena, &mut pending_uses);

        // Pass 4: Resolve inner attributes `#![..]` after `use` collection.
        let mod_count = self.mod_scopes.len();
        for midx in 0usize..mod_count {
            let mod_id = self.mod_scopes[midx].mod_id;
            let mut inner_copy: Vec<AttrId> = Vec::with_capacity(self.mod_scopes[midx].inner_attrs.len());
            for a in 0usize..self.mod_scopes[midx].inner_attrs.len() {
                inner_copy.push(self.mod_scopes[midx].inner_attrs[a]);
            }
            for a in 0usize..inner_copy.len() {
                self.resolve_attr_id(&map.mod_tree, mod_id, arena, inner_copy[a], &mut map);
            }
        }

        // Pass 5: Resolve item signatures, traits/impls, contracts, `by` heads, patterns, and bodies.
        for midx in 0usize..mod_count {
            let mod_id = self.mod_scopes[midx].mod_id;
            let mut items_copy: Vec<ItemId> = Vec::with_capacity(self.mod_scopes[midx].items.len());
            for j in 0usize..self.mod_scopes[midx].items.len() {
                items_copy.push(self.mod_scopes[midx].items[j]);
            }
            for j in 0usize..items_copy.len() {
                self.resolve_item_body(&map.mod_tree, mod_id, arena, items_copy[j], &mut map, 64u32);
            }
        }

        map
    }
}

// ---- Laws -------------------------------------------------------------------------------------------

/// A direct local declaration or explicit `use` always shadows a prelude entry in its namespace.
#[simp]
pub law direct_shadows_prelude(direct: ScopeEntry, prelude: ScopeEntry)
    ensures select_namespace_binding(
        Option::Some(direct),
        Option::None,
        Option::None,
        Option::Some(prelude),
    ) == LookupOutcome::Found(direct)
    by simp([select_namespace_binding]);

/// A glob overlapping a distinct prelude binding in the same namespace is always reported as
/// `GlobAmbiguity` until settled by an explicit `use`.
pub law glob_clashes_with_distinct_prelude(glob_entry: ScopeEntry, prelude: ScopeEntry)
    requires glob_entry.res != prelude.res
    ensures select_namespace_binding(
        Option::None,
        Option::Some(glob_entry),
        Option::None,
        Option::Some(prelude),
    ) == (LookupOutcome::GlobAmbiguity { first: glob_entry.span, second: prelude.span })
    by crush([select_namespace_binding]);

/// A local clause/assert label always takes precedence over an unimported `[proof] tactics` fn.
#[simp]
pub law local_label_beats_tactic_crate(lbl: LocalId, tid: DefId)
    ensures resolve_by_head_rule(Option::Some(lbl), Option::None, Option::Some(tid))
        == ByHeadOutcome::LocalLabel(lbl)
    by simp([resolve_by_head_rule]);

/// `open(pub)` is valid only on `pub` items.
#[simp]
pub law open_pub_requires_pub_vis(vis: VisScope)
    ensures open_within_vis(OpenScope::Pub, vis) <==> (vis == VisScope::Pub)
    by crush([open_within_vis]);

/// `#[lang("goal")]` is permitted only in `CrateId::DOOR`.
#[simp]
pub law door_lang_key_restricted_to_door(k: CrateId)
    ensures lang_attr_allowed_in_crate(k, b"goal") <==> (k == CrateId::DOOR)
    by simp([lang_attr_allowed_in_crate, is_door_lang_key]);
