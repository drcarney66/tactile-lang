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
    GenericArgAst, GenericParamAst, GhostBy, ImplItem, ImplMemberKind, Item, ItemId, ItemKind, JArgAst,
    LawBody, LawItem, LitAst, MatchArm, OpenAst, ParamsAst, PatElem, PatId, PatKind, PathSegKind,
    QualPathAst, QuantBinder, QuotePayload, RangeEndAst, RetTypeAst, RowAst, StmtId, StmtKind, UnOp,
    StructBodyAst, StructItem, TraitItem, TraitMemberKind, TypeId, TypeKind, TypePathAst, UsePath,
    UseTree, UseTreeKind, VisAst, WherePredAst,
};
use derive::copy::derive;
use door::types::{DiagSeverity, Diagnostic, SourceSpan};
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
use std::tools::blake3::Digest;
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

// ---- Attributes Nothing Reads -----------------------------------------------------------------------
// An attribute that is silently ignored drops whatever it was written to say, so each one is
// refused unless its name is known and something reads it where it is written, with its arguments.

/// The kind of thing an attribute is written on.
#[derive(Copy, Eq)]
enum SiteKind {
    Inner,
    Fn,
    AsmFn,
    Law,
    Struct,
    Enum,
    TypeAlias,
    Trait,
    Impl,
    Effect,
    EffectAlias,
    Const,
    Other,
}

#[derive(Copy, Eq)]
struct AttrSite {
    kind: SiteKind,
    /// A `trait`, `impl` or `effect` member.
    member: bool,
    is_ghost: bool,
    body: bool,
}

fn attr_site(kind: SiteKind, member: bool, is_ghost: bool, body: bool) -> AttrSite {
    AttrSite { kind, member, is_ghost, body }
}

fn item_site(it: &crate::parse::Item) -> AttrSite {
    let is_ghost = it.mods.ghost_span.is_some();
    let (kind, body) = match &it.kind {
        ItemKind::Fn(f) => (SiteKind::Fn, f.body.is_some()),
        ItemKind::AsmFn(_) => (SiteKind::AsmFn, true),
        ItemKind::Law(_) => (SiteKind::Law, true),
        ItemKind::Struct(_) => (SiteKind::Struct, false),
        ItemKind::Enum(_) => (SiteKind::Enum, false),
        ItemKind::TypeAlias(_) => (SiteKind::TypeAlias, false),
        ItemKind::Trait(_) => (SiteKind::Trait, false),
        ItemKind::Impl(_) => (SiteKind::Impl, false),
        ItemKind::Effect(_) => (SiteKind::Effect, false),
        ItemKind::EffectAlias(_) => (SiteKind::EffectAlias, false),
        ItemKind::Const(_) => (SiteKind::Const, false),
        _ => (SiteKind::Other, false),
    };
    attr_site(kind, false, is_ghost, body)
}

/// Attributes the shipped libraries declare.  A file checked on its own does not load them.
fn is_library_attr(name: &[u8]) -> bool {
    match name {
        b"test" | b"doc" | b"inline" | b"cold" | b"must_use" | b"dispatch_by" | b"repr" | b"simp"
        | b"ext" | b"elim" | b"auto" | b"rule" | b"derive" | b"deriver" | b"quote_of" | b"lint"
        | b"metric" | b"allow" | b"warn" | b"deny" | b"oracle" | b"run" => true,
        _ => false,
    }
}

/// Refuses `ghost` and `linear` where nothing reads them: `ghost` on `mod` or `use`, and `linear`
/// on anything but a type.
fn refuse_ignored_modifiers(it: &Item) with Diag + Alloc {
    let import = match &it.kind {
        ItemKind::Mod(_) | ItemKind::Use(_) => true,
        _ => false,
    };
    let ty = match &it.kind {
        ItemKind::Struct(_) | ItemKind::Enum(_) | ItemKind::TypeAlias(_) => true,
        _ => false,
    };
    if import {
        if let Option::Some(sp) = it.mods.ghost_span {
            emit_resolve_error_at("misplaced-modifier", "nothing reads `ghost` here", sp);
        }
    }
    if !ty {
        if let Option::Some(sp) = it.mods.linear_span {
            emit_resolve_error_at("misplaced-modifier", "nothing reads `linear` here", sp);
        }
    }
}

/// Traits `#[derive(..)]` implements itself; any other name must be a library deriver.
fn is_builtin_derive(name: &[u8]) -> bool {
    match name {
        b"Eq" | b"Ord" | b"Clone" | b"Copy" | b"Hash" | b"Default" | b"Debug" => true,
        _ => false,
    }
}

/// Words of the contract clauses: a contract written as an attribute would be dropped.
fn is_clause_word(name: &[u8]) -> bool {
    match name {
        b"requires" | b"ensures" | b"invariant" | b"decreases" | b"ok_if" | b"exits" | b"returns"
        | b"recommends" | b"assert" | b"assume" => true,
        _ => false,
    }
}

/// Whether anything reads the attribute `name` (built-in or library) written at `site`.
fn attr_read_at(name: &[u8], site: AttrSite) -> bool {
    let k = site.kind;
    if k == SiteKind::Inner {
        return match name {
            b"oracle" | b"run" | b"auto" | b"allow" | b"warn" | b"deny" => true,
            _ => false,
        };
    }
    let func = k == SiteKind::Fn;
    let ty = k == SiteKind::Struct || k == SiteKind::Enum || k == SiteKind::TypeAlias;
    if site.member {
        match name {
            b"attribute" | b"dict" | b"tactic" | b"target" | b"derive" | b"repr" | b"quote_of"
            | b"dispatch_by" => return false,
            _ => {}
        }
    }
    match name {
        b"prim" => (func && !site.body) || k == SiteKind::TypeAlias,
        b"kernel" => k == SiteKind::Law || (func && (!site.body || site.is_ghost))
            || (site.is_ghost && (ty || k == SiteKind::Trait || k == SiteKind::Const)),
        b"ext_op" => func && !site.body && !site.is_ghost,
        // Every item kind `collect_declarations` records a key for, and `fn` members.
        b"lang" => func || ty || match k {
            SiteKind::AsmFn | SiteKind::Law | SiteKind::Trait | SiteKind::Effect | SiteKind::EffectAlias
            | SiteKind::Const => true,
            _ => false,
        },
        b"ffi" => func || k == SiteKind::AsmFn,
        // The back ends replace the body with the system call.
        b"syscall" => func && !site.is_ghost && !site.body,
        b"target" => k == SiteKind::AsmFn,
        b"attribute" => func || k == SiteKind::Struct,
        b"dict" | b"tactic" | b"test" | b"cold" | b"inline" | b"lint" | b"metric" | b"deriver" => func,
        // The parser applies `cfg`, or refuses it.
        b"cfg" | b"doc" | b"allow" | b"warn" | b"deny" => true,
        b"must_use" => func || ty,
        b"dispatch_by" => k == SiteKind::Effect,
        b"repr" | b"quote_of" => k == SiteKind::Struct || k == SiteKind::Enum,
        b"derive" => k == SiteKind::Struct || k == SiteKind::Enum || k == SiteKind::Effect,
        b"simp" | b"ext" | b"elim" | b"rule" => k == SiteKind::Law,
        b"auto" | b"oracle" | b"run" => false,
        // Declared by the program: its expander sees items.
        _ => !site.member && k != SiteKind::Other,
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
#[derive(Clone)]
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
#[derive(Clone)]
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
    /// Reference types written `&'static`; any other lifetime label borrows.
    pub static_refs: HashMap<TypeId, bool>,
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
    /// Local named by a shorthand struct-literal field (`S { x }`), or bound by a shorthand struct
    /// pattern field, keyed by the name's span.
    pub shorthand_res: HashMap<(u32, u32, u32), LocalId>,
    /// The operation each handler arm names, by the span of its path.
    pub arm_ops: HashMap<(u32, u32, u32), DefId>,
    /// The trait each bound's path names, by its span; `None` where two differ.
    pub bound_res: HashMap<(u32, u32, u32), Option<DefId>>,
    /// Functions of a later `impl` named by a path. They stay unresolved in `expr_res` (the front
    /// end treats forward references by name); arity checking reads them here.
    pub late_fn_res: HashMap<ExprId, Resolution>,
    /// Value paths whose first segment names nothing: calling one is an error.
    pub unknown_roots: HashMap<ExprId, bool>,
    /// Value paths whose first segment is a generic parameter in scope. Nothing outside the generic
    /// may be looked up by their names, whatever else is so called.
    pub generic_heads: HashMap<ExprId, bool>,
    /// Unresolved value paths with every segment in lower case: a `fn` of another unit, not a
    /// constructor or an effect operation.
    pub external_fns: HashMap<ExprId, bool>,
    /// `break 'l` / `continue 'l` -> the `'l: ..` expression it names.
    pub label_targets: HashMap<ExprId, ExprId>,
    /// Items declared in a function body whose name also means something else. A use of one is
    /// not resolved to it, so it would take the other meaning: lowering refuses them.
    pub shadowing_items: HashMap<ItemId, String>,
    /// The local `self` names in the method with this body, whether or not the body mentions it.
    pub self_locals: HashMap<BlockId, LocalId>,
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

/// Where the imports that would bring a missing name into a module lead.
enum ImportEnd {
    /// Out of the unit, or to a module whose names cannot be listed.
    Elsewhere,
    /// To a module that has no such name.
    Nothing,
    /// Back to where they started: they only name each other.
    Cycle,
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

/// Whether a user's `name` would be read as a primitive. `Seq` is left to the library type of that
/// name: a specification's bare `Seq` is refused where it is unclear.
fn is_primitive_name(name: &str) -> bool {
    match name.as_bytes() {
        b"Seq" => false,
        _ => classify_prim_ty(name).is_some(),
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

/// A resolver error at `sp`, with the file and offset encoded as the type checker does.
fn emit_resolve_error_at(code: &str, message: &str, sp: Span) with Diag + Alloc {
    let len = if sp.hi >= sp.lo { sp.hi - sp.lo } else { 0u32 };
    let line = if sp.file.index() < u32::MAX { sp.file.index() + 1u32 } else { u32::MAX };
    let col = if sp.lo < u32::MAX { sp.lo + 1u32 } else { u32::MAX };
    Diag::report(Diagnostic {
        code: String::from_str(code),
        severity: DiagSeverity::Error,
        message: String::from_str(message),
        span: Option::Some(SourceSpan { file: Digest::ZERO, line, col, len }),
        obligation: Option::None,
        help: Option::None,
    });
}

/// Refuses an attribute nothing declares, whose meaning would be dropped.
fn refuse_unknown_attr(name: &str, sp: Span) with Diag + Alloc {
    let mut msg = String::new();
    if is_clause_word(name.as_bytes()) {
        msg.push_str("`");
        msg.push_str(name);
        msg.push_str("` is a clause of the signature, not an attribute");
    } else {
        msg.push_str("unknown attribute `");
        msg.push_str(name);
        msg.push_str("`");
    }
    emit_resolve_error_at("unknown-attribute", msg.as_str(), sp);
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
    /// Associated-member paths that did not resolve when first seen (the member may be declared
    /// by a later `impl`): `(expr, module, Self)`.
    deferred_members: Vec<(ExprId, ModId, Option<DefId>)>,
    /// Names bound by any `use` (whether or not its target is loaded), with the name each imports:
    /// what an aliased attribute is checked as.
    imported_names: HashMap<String, String>,
    /// The names each module `use`s, whether or not their targets are loaded: what an unresolved
    /// name there may still refer to.
    mod_imports: HashMap<(ModId, String), bool>,
    /// Modules with a glob import whose names cannot be listed (an unresolved glob, or one over a
    /// partly loaded library), so an unresolved name there may be one of them.
    open_mods: HashMap<ModId, bool>,
    /// The local modules each module glob-imports, whose names it sees as well.
    glob_sources: HashMap<ModId, Vec<ModId>>,
    /// Whether the extern crates hold only some of their exports (a file checked on its own).
    partial_externs: bool,
    /// Whether an item generates others (`comptime`, a splice), which no pass here sees.
    has_expansions: bool,
    /// Modules declared without a body whose file was not given.
    stub_mods: HashMap<ModId, bool>,
    /// Set while resolving a pattern that has to match every value (a parameter, a plain `let`,
    /// a `for` or quantifier binder), where a constant or variant name would not bind.
    irrefutable: bool,
    /// Set while resolving the arguments of a `by` call.
    in_tactic_args: bool,
    /// Binders no rib holds that contracts and proofs name: results of closures and effect
    /// operations, and the variables of an asserted `forall` inside its `by`.
    soft_names: Vec<String>,
    /// Variant names of this crate's enums, which a bare constructor may be written as.
    variant_names: HashMap<String, bool>,
    /// The aliases without parameters and what each names, for `as` through them.
    alias_targets: HashMap<DefId, (ModId, TypeId)>,
    /// Set while resolving a `ghost { .. }` block.
    in_ghost_code: bool,
    /// The callee of a lemma call being resolved: a name nothing declares proves nothing there.
    lemma_callee: Option<ExprId>,
    /// The module path of the file at the root of the tree, when it is not the crate root: a
    /// `crate::` path through it names this file's own items.
    root_mod_path: String,
    /// The name of the crate being resolved in `extern_crates`, or empty.
    own_crate: String,
    /// The `'l: ..` expressions enclosing the one being resolved, innermost last.
    labels: Vec<(String, ExprId)>,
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

    /// Creates a new `Resolver` for `krate` with the given prelude and `[proof] tactics` scope.
    pub fn new(
        krate: CrateId,
        prelude: PreludeTable,
        tactics: TacticScope,
    ) -> (r: Resolver) with Alloc
        ensures r.crate_id() == krate && r.rib_count() == 0usize && r.old_context() == OldContext::Normal
    {
        Resolver {
            krate,
            prelude,
            tactics,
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
            root_mod_path: String::new(),
            own_crate: String::new(),
            labels: Vec::new(),
            current_hygiene: HygieneMark::ROOT,
            current_self_def: Option::None,
            deferred_members: Vec::new(),
            imported_names: HashMap::new(),
            mod_imports: HashMap::new(),
            open_mods: HashMap::new(),
            glob_sources: HashMap::new(),
            partial_externs: false,
            has_expansions: false,
            stub_mods: HashMap::new(),
            irrefutable: false,
            in_tactic_args: false,
            soft_names: Vec::new(),
            variant_names: HashMap::new(),
            alias_targets: HashMap::new(),
            in_ghost_code: false,
            lemma_callee: Option::None,
        }
    }

    /// Records that the extern crates registered here hold only some of their exports.
    pub fn mark_externs_partial(&mut self) {
        self.partial_externs = true;
    }

    /// Whether the first segment of the value path `tp` names nothing at all: not a local, an item,
    /// an import, a built-in or a library crate.
    fn is_unknown_root(&self, mod_tree: &ModTree, mod_id: ModId, tp: &TypePathAst) -> bool with Alloc {
        // Names in quoted code are resolved where the quotation is expanded.
        if self.current_hygiene != HygieneMark::ROOT || tp.segs.len() == 0usize {
            return false;
        }
        let PathSegKind::Ident(sp) = tp.segs[0usize].kind else { return false; };
        let name = self.span_text(sp);
        if self.soft_names.len() > 0usize {
            for i in 0usize..self.soft_names.len() {
                if self.soft_names[i].as_str() == name.as_str() {
                    return false;
                }
            }
        }
        if name.is_empty()
            || self.lookup_lexical(&name, self.current_hygiene).is_some()
            || classify_prim_ty(name.as_str()).is_some()
            || classify_builtin_effect(name.as_str()).is_some()
        {
            return false;
        }
        if tp.segs.len() >= 2usize {
            let s = name.as_str();
            if s == "lang" || s == "std" || self.extern_crates.contains_key(&name) {
                return false;
            }
        }
        !self.in_scope(mod_tree, mod_id, &name)
    }

    /// Whether `name` may mean something in `mod_id`: a declaration, a binding of the prelude or
    /// an import, or a name a glob brings in that cannot be listed.
    fn in_scope(&self, mod_tree: &ModTree, mod_id: ModId, name: &String) -> bool with Alloc {
        let mods = self.glob_closure(mod_id);
        for i in 0usize..mods.len() {
            let m = mods[i];
            if self.open_mods.contains_key(&m) || self.mod_imports.contains_key(&(m, name.clone())) {
                return true;
            }
            match self.lookup_in_mod(mod_tree, m, mod_id, Namespace::Value, name) {
                LookupOutcome::NotFound => {}
                _ => return true,
            }
            match self.lookup_in_mod(mod_tree, m, mod_id, Namespace::Type, name) {
                LookupOutcome::NotFound => {}
                _ => return true,
            }
        }
        false
    }

    /// `mod_id` and every local module whose names it sees through glob imports.
    fn glob_closure(&self, mod_id: ModId) -> Vec<ModId> with Alloc {
        let mut out: Vec<ModId> = Vec::new();
        out.push(mod_id);
        let mut i = 0usize;
        while i < out.len() && out.len() < 4096usize decreases 4096usize - i {
            if let Option::Some(srcs) = self.glob_sources.get(&out[i]) {
                for k in 0usize..srcs.len() {
                    let s = srcs[k];
                    let mut seen = false;
                    for j in 0usize..out.len() {
                        if out[j] == s {
                            seen = true;
                            break;
                        }
                    }
                    if !seen {
                        out.push(s);
                    }
                }
            }
            i += 1usize;
        }
        out
    }

    fn is_open(&self, mod_id: ModId) -> bool with Alloc {
        let mods = self.glob_closure(mod_id);
        for i in 0usize..mods.len() {
            if self.open_mods.contains_key(&mods[i]) {
                return true;
            }
        }
        false
    }

    fn imports_name(&self, mod_id: ModId, name: &String) -> bool with Alloc {
        let mods = self.glob_closure(mod_id);
        for i in 0usize..mods.len() {
            if self.mod_imports.contains_key(&(mods[i], name.clone())) {
                return true;
            }
        }
        false
    }

    /// Reports a value path whose first segment names nothing in scope. A bare name that nothing
    /// imports is otherwise bound by name, to whichever item of that name comes first.
    fn check_unknown_value(&self, mod_tree: &ModTree, mod_id: ModId, tp: &TypePathAst, sp: Span) with Diag + Alloc {
        if self.has_expansions || self.in_tactic_args || !self.is_unknown_root(mod_tree, mod_id, tp) {
            return;
        }
        let PathSegKind::Ident(first) = tp.segs[0usize].kind else { return; };
        let name = self.span_text(first);
        // `lang` variants are bare, `todo` is built in, and the specification elaborator knows the
        // ghost collections by name.
        let n = name.as_str();
        if n == "Some" || n == "None" || n == "Ok" || n == "Err" || n == "todo" || n == "Map" || n == "Set" {
            return;
        }
        // Like the prelude: `drop` means the libraries' unless this crate declares one.
        if n == "drop" && tp.segs.len() == 1usize && !self.declares(&name) {
            return;
        }
        // A bare constructor is left to the checkers, which refuse it, and an item of an enclosing
        // module is in scope.
        if tp.segs.len() == 1usize
            && (self.enclosing_declares(mod_tree, mod_id, &name)
                || (self.variant_names.contains_key(&name) && !self.declares(&name)))
        {
            return;
        }
        self.report_unknown_value(tp, sp);
    }

    /// Whether a module enclosing `mod_id` declares the value `name`.
    fn enclosing_declares(&self, mod_tree: &ModTree, mod_id: ModId, name: &String) -> bool with Alloc {
        let mut m = mod_id;
        for _ in 0usize..mod_tree.nodes.len() {
            let i = m.index() as usize;
            if i >= mod_tree.nodes.len() {
                return false;
            }
            let Option::Some(p) = mod_tree.nodes[i].parent else { return false; };
            m = p;
            let pi = p.index() as usize;
            if pi < self.mod_scopes.len() {
                if let Option::Some(e) = self.mod_scopes[pi].values.get_direct(name) {
                    if e.origin == BindingOrigin::LocalDecl {
                        return true;
                    }
                }
            }
        }
        false
    }

    /// Marks the callee of `eid` when it is a lemma call: a statement of ghost code.
    fn note_lemma_call(&mut self, arena: &AstArena, eid: ExprId) {
        if let Option::Some(e) = arena.exprs.get(eid) {
            if let ExprKind::Call { callee, args: _ } = &e.kind {
                self.lemma_callee = Option::Some(*callee);
            }
        }
    }

    /// Whether the unknown `tp` at `eid` is a lemma call of a name no module declares, which binds
    /// nothing and so proves nothing (a build strips the laws but not the calls to them).
    fn is_dangling_lemma(&self, eid: ExprId, tp: &TypePathAst) -> bool with Alloc {
        let Option::Some(callee) = self.lemma_callee else { return false; };
        if callee != eid || tp.segs.len() != 1usize {
            return false;
        }
        let PathSegKind::Ident(sp) = tp.segs[0usize].kind else { return false; };
        !self.declares(&self.span_text(sp))
    }

    /// Adds to `soft_names` the items declared in the block `bid`, which are in scope in all of it,
    /// and records those whose name would otherwise mean something.
    fn push_local_items(&mut self, mod_tree: &ModTree, mod_id: ModId, arena: &AstArena, bid: BlockId, map: &mut ResolveMap) with Alloc {
        let Option::Some(blk) = arena.blocks.get(bid) else { return; };
        let mut names: Vec<String> = Vec::new();
        for i in 0u32..blk.stmts.len() {
            let Option::Some(st) = arena.stmts.get(blk.stmts.at(i)) else { continue; };
            let StmtKind::LocalItem(iid) = &st.kind else { continue; };
            let Option::Some(it) = arena.items.get(*iid) else { continue; };
            let name = match &it.kind {
                ItemKind::Fn(f) => Option::Some(f.name),
                ItemKind::Const(c) => Option::Some(c.name),
                ItemKind::Struct(s) => Option::Some(s.name),
                ItemKind::Enum(en) => Option::Some(en.name),
                ItemKind::TypeAlias(ta) => Option::Some(ta.name),
                ItemKind::Law(l) => Option::Some(l.name),
                _ => Option::None,
            };
            if let Option::Some(n) = name {
                let (text, _) = self.decl_ident_text(n);
                if self.declares(&text)
                    || self.in_scope(mod_tree, mod_id, &text)
                    || self.lookup_lexical(&text, self.current_hygiene).is_some()
                    || is_primitive_name(text.as_str())
                {
                    let _ = map.shadowing_items.insert(*iid, text.clone());
                }
                names.push(text);
            }
        }
        for i in 0usize..names.len() {
            self.soft_names.push(names[i].clone());
        }
    }

    /// Whether some module of this crate declares an item called `name`.
    fn declares(&self, name: &String) -> bool with Alloc {
        for i in 0usize..self.mod_scopes.len() {
            let sc = &self.mod_scopes[i];
            for k in 0usize..3usize {
                let tbl = if k == 0usize { &sc.types } else if k == 1usize { &sc.values } else { &sc.attrs };
                if let Option::Some(e) = tbl.get_direct(name) {
                    if e.origin == BindingOrigin::LocalDecl {
                        return true;
                    }
                }
            }
        }
        false
    }

    fn report_unknown_value(&self, tp: &TypePathAst, sp: Span) with Diag + Alloc {
        let mut msg = String::from_str("nothing in scope is named `");
        for i in 0usize..tp.segs.len() {
            if i > 0usize {
                msg.push_str("::");
            }
            let (s, _) = self.path_seg_text(tp.segs[i].kind);
            msg.push_str(s.as_str());
        }
        msg.push('`');
        emit_resolve_error_at("unknown-name", msg.as_str(), sp);
    }

    /// Reports a type path that nothing declares, imports or builds in. Otherwise the type checker
    /// silently gives it an error type, which both back ends lower as garbage.
    fn check_unknown_type_name(&self, mod_tree: &ModTree, mod_id: ModId, tp: &TypePathAst) with Diag + Alloc {
        // Names in quoted code are resolved where the quotation is expanded.
        if self.current_hygiene != HygieneMark::ROOT || tp.segs.len() == 0usize {
            return;
        }
        if tp.segs.len() > 1usize {
            self.check_unknown_path(mod_tree, mod_id, tp, "unknown-type", "type");
            return;
        }
        let PathSegKind::Ident(sp) = tp.segs[0usize].kind else { return; };
        let name = self.span_text(sp);
        if name.is_empty() || self.lookup_lexical(&name, self.current_hygiene).is_some() {
            return;
        }
        // The specification elaborator knows the ghost collections by name.
        if name.as_str() == "Map" || name.as_str() == "Set" {
            return;
        }
        if self.in_scope(mod_tree, mod_id, &name) {
            return;
        }
        let mut msg = String::from_str("unknown type `");
        msg.push_str(name.as_str());
        msg.push('`');
        emit_resolve_diag("unknown-type", DiagSeverity::Error, msg.as_str(), Option::None);
    }

    /// Reports a multi-segment type or effect path that resolved to nothing, unless it may be a
    /// projection from a type or generic parameter, or lies where the names cannot be listed.
    fn check_unknown_path(&self, mod_tree: &ModTree, mod_id: ModId, tp: &TypePathAst, code: &str, what: &str) with Diag + Alloc {
        let n = tp.segs.len();
        match tp.segs[0usize].kind {
            PathSegKind::SelfUpper(_) => return,
            PathSegKind::Ident(sp) => {
                let head = self.span_text(sp);
                if self.lookup_lexical(&head, self.current_hygiene).is_some() {
                    return;
                }
                if self.imports_name(mod_id, &head) && !self.import_is_local(mod_tree, mod_id, tp.segs[0usize].kind) {
                    return;
                }
            }
            _ => {
                if !self.import_is_local(mod_tree, mod_id, tp.segs[0usize].kind) {
                    return;
                }
            }
        }
        if !self.is_unknown_root(mod_tree, mod_id, tp) {
            let mut segs: Vec<PathSegKind> = Vec::with_capacity(n);
            for i in 0usize..n {
                segs.push(tp.segs[i].kind);
            }
            match self.resolve_mod_target(mod_tree, mod_id, segs.as_slice(), n - 1usize) {
                Option::Some(ModTarget::Local(m)) => {
                    let (last, _) = self.path_seg_text(tp.segs[n - 1usize].kind);
                    if self.is_unlisted(m) || self.is_open(m) || self.imports_name(m, &last) {
                        return;
                    }
                }
                // Part of a library may not be loaded.
                Option::Some(ModTarget::Extern(_, _)) => {
                    if self.partial_externs {
                        return;
                    }
                }
                Option::None => {
                    // `S::Item`, or `a::S::Item`: a projection from a type.
                    let mut owner: Vec<crate::parse::GenericPathSeg> = Vec::with_capacity(n - 1usize);
                    for i in 0usize..(n - 1usize) {
                        owner.push(crate::parse::GenericPathSeg { kind: tp.segs[i].kind, args: Option::None, span: tp.segs[i].span });
                    }
                    let otp = TypePathAst { segs: owner, span: tp.span };
                    match self.resolve_type_path(mod_tree, mod_id, &otp, Namespace::Type) {
                        Resolution::Def(k, _) => {
                            if k != DefKind::Mod {
                                return;
                            }
                        }
                        Resolution::Err => {}
                        _ => return,
                    }
                    if !self.import_is_local(mod_tree, mod_id, tp.segs[0usize].kind) {
                        return;
                    }
                }
            }
        }
        if self.has_expansions {
            return;
        }
        let mut msg = String::from_str("unknown ");
        msg.push_str(what);
        msg.push_str(" `");
        for i in 0usize..n {
            if i > 0usize {
                msg.push_str("::");
            }
            let (s, _) = self.path_seg_text(tp.segs[i].kind);
            msg.push_str(s.as_str());
        }
        msg.push('`');
        emit_resolve_error_at(code, msg.as_str(), tp.span);
    }

    /// Reports an effect row entry that names nothing: a misspelled effect would be dropped.
    fn check_unknown_effect(&self, mod_tree: &ModTree, mod_id: ModId, tp: &TypePathAst) with Diag + Alloc {
        if self.current_hygiene != HygieneMark::ROOT || tp.segs.len() == 0usize {
            return;
        }
        if tp.segs.len() > 1usize {
            self.check_unknown_path(mod_tree, mod_id, tp, "unknown-effect", "effect");
            return;
        }
        let PathSegKind::Ident(sp) = tp.segs[0usize].kind else { return; };
        let name = self.span_text(sp);
        if name.is_empty() || self.imports_name(mod_id, &name) || self.is_open(mod_id) || self.has_expansions {
            return;
        }
        // Effects of `lang` and `std` are matched by name; only a misspelling would be dropped.
        match name.as_bytes() {
            b"Abort" | b"Alloc" | b"Budget" | b"Fail" | b"Fresh" | b"Steps" | b"Store" | b"Trace" | b"World" => {
                if !self.declares(&name) {
                    return;
                }
            }
            _ => {}
        }
        let mut msg = String::from_str("unknown effect `");
        msg.push_str(name.as_str());
        msg.push('`');
        emit_resolve_error_at("unknown-effect", msg.as_str(), tp.span);
    }

    /// Whether `m` holds names this check was not given: a module of a file checked in another
    /// group. A single file never loads its module files, so nothing may refer to them there.
    fn is_unlisted(&self, m: ModId) -> bool {
        self.stub_mods.contains_key(&m) && !self.partial_externs
    }

    /// Whether a path starting with `head`, written in `mod_id`, leads into this crate's modules
    /// and items, all of which are loaded.
    fn import_is_local(&self, mod_tree: &ModTree, mod_id: ModId, head: PathSegKind) -> bool with Alloc {
        match head {
            PathSegKind::SelfLower(_) => true,
            // A member checked in groups reaches the other groups through its own exports.
            PathSegKind::Crate(_) | PathSegKind::Super(_) => self.own_crate.len() == 0usize,
            PathSegKind::Ident(sp) => {
                let name = self.span_text(sp);
                if self.find_mod_child(mod_tree, mod_id, &name).is_some() {
                    return true;
                }
                match self.lookup_in_mod(mod_tree, mod_id, mod_id, Namespace::Type, &name) {
                    LookupOutcome::Found(e) => match e.res {
                        Resolution::Def(_, d) => d.krate == self.krate && d.index < self.next_def,
                        _ => false,
                    },
                    _ => false,
                }
            }
            _ => false,
        }
    }

    /// Refuses a generic bound naming nothing declared, imported or built in: no use of it could
    /// be checked.
    fn check_unknown_bound(&self, mod_tree: &ModTree, mod_id: ModId, tp: &TypePathAst) with Diag + Alloc {
        if !self.is_unknown_root(mod_tree, mod_id, tp) { return; }
        let PathSegKind::Ident(sp) = tp.segs[0usize].kind else { return; };
        let name = self.span_text(sp);
        if name.as_str() == "Sized" || name.as_str() == "Discard" || name.as_str() == "Fn" || name.as_str() == "FnMut" || name.as_str() == "FnOnce" {
            return;
        }
        let mut msg = String::from_str("a generic bound names no trait in scope: ");
        msg.push_str(name.as_str());
        emit_resolve_diag("unknown-bound", DiagSeverity::Error, msg.as_str(), Option::None);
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

    /// Binds `name` in `crate_name::mod_path` to the module `target_crate::target_path`, for a
    /// `pub use` of a module.
    pub fn register_extern_mod_alias(
        &mut self,
        crate_name: &str,
        mod_path: &str,
        name: &str,
        target_crate: &str,
        target_path: &str,
    ) with Alloc {
        self.register_extern_mod(crate_name, mod_path);
        let kkey = String::from_str(crate_name);
        let ext_krate = match self.extern_crates.get(&kkey) {
            Option::Some(ec) => ec.krate,
            Option::None => return,
        };
        let md = DefId::new(ext_krate, self.next_extern_mod_def);
        self.next_extern_mod_def = self.next_extern_mod_def.wrapping_add(1u32);
        let _ = self.extern_mod_defs.insert(md, (String::from_str(target_crate), String::from_str(target_path)));
        let entry = ScopeEntry {
            res: Resolution::Def(DefKind::Mod, md),
            vis: VisScope::Pub,
            origin: BindingOrigin::LocalDecl,
            span: Span::DUMMY,
        };
        let mkey = String::from_str(mod_path);
        let ikey = String::from_str(name);
        self.extern_crates.update(&kkey, |ec| {
            ec.mods.update_or_insert(mkey.clone(), ExternModScope::new(), |ms| {
                ms.insert(Namespace::Type, ikey.clone(), entry);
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

    /// Records which `'l: ..` the `break 'l` or `continue 'l` at `eid` names. An empty name in
    /// `labels` is a closure boundary.
    fn resolve_jump_label(&self, eid: ExprId, label: Option<Span>, map: &mut ResolveMap) with Alloc {
        let name = match label {
            Option::Some(sp) => self.span_text(sp),
            Option::None => return,
        };
        let mut i = self.labels.len();
        while i > 0usize
            invariant i <= self.labels.len()
            decreases i
        {
            i -= 1usize;
            let entry = &self.labels[i];
            if entry.0.as_str() == "" {
                return;
            }
            if entry.0.as_str() == name.as_str() {
                let _ = map.label_targets.insert(eid, entry.1);
                return;
            }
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

    /// A name that spells a primitive type would be taken for it wherever types are matched by name.
    fn refuse_primitive_name(&self, name: &str, sp: Span) with Diag + Alloc {
        let mut msg = String::from_str("`");
        msg.push_str(name);
        msg.push_str("` is a primitive type and cannot name anything else");
        emit_resolve_error_at("reserved-name", msg.as_str(), sp);
    }

    fn check_use_aliases(&self, tree: &UseTree, limit: u32) with Diag + Alloc
        decreases limit
    {
        if limit == 0u32 {
            return;
        }
        match &tree.kind {
            UseTreeKind::Group(children) => {
                for i in 0usize..children.len() {
                    self.check_use_aliases(&children[i], limit - 1u32);
                }
            }
            UseTreeKind::Alias { alias, is_underscore } => {
                let name = self.span_text(*alias);
                let n = tree.prefix.segs.len();
                if !*is_underscore && is_primitive_name(name.as_str()) {
                    let mut same = false;
                    if n > 0usize {
                        let (last, _) = self.path_seg_text(tree.prefix.segs[n - 1usize]);
                        same = last.as_str() == name.as_str();
                    }
                    if !same {
                        self.refuse_primitive_name(name.as_str(), *alias);
                    }
                }
            }
            UseTreeKind::Simple | UseTreeKind::Glob => {}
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
        // `lang` declares the primitives; modules share only the names of non-integers.
        if ns == Namespace::Type && is_primitive_name(name.as_str()) {
            let reserved = match res {
                Resolution::Def(DefKind::PrimType, _) => false,
                Resolution::Def(DefKind::Mod, _) => match name.as_bytes() {
                    b"bool" | b"char" | b"str" => false,
                    _ => true,
                },
                _ => true,
            };
            if reserved {
                self.refuse_primitive_name(name.as_str(), span);
            }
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
                            if m.inline_body.is_none() && child_file == map.mod_tree.nodes[midx].file {
                                let _ = self.stub_mods.insert(child_mod, true);
                            }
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
                        if !it.mods.family {
                            refuse_ignored_modifiers(it);
                        }
                        let (lang_key, attr_decl, is_tactic) = self.inspect_item_attrs(arena, it.meta.attrs);
                        match &it.kind {
                            ItemKind::Mod(_) => {}
                            ItemKind::Use(ut) => {
                                self.check_use_aliases(ut, 16u32);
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
                                    let _ = self.variant_names.insert(vname.clone(), true);
                                    vlist.push((vname, vid));
                                }
                                let _ = self.assoc.enum_variants.insert(def_id, vlist);
                            }
                            ItemKind::TypeAlias(ta) => {
                                let (name, sp) = self.decl_ident_text(ta.name);
                                let def_id = self.fresh_def();
                                let _ = map.item_defs.insert(iid, def_id);
                                let dk = match ta.aliased {
                                    Option::Some(t) => {
                                        if ta.generics.len() == 0usize {
                                            let _ = self.alias_targets.insert(def_id, (mod_id, t));
                                        }
                                        DefKind::TypeAlias
                                    }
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
                                let mut seen_fns: Vec<String> = Vec::new();
                                for mi in 0usize..tr.members.len() {
                                    let mem = &tr.members[mi];
                                    let (mname, msp, mkind, mghost) = match &mem.kind {
                                        TraitMemberKind::Fn(f) => {
                                            let (n, s) = self.decl_ident_text(f.name);
                                            self.note_member(&n, s, &mut seen_fns);
                                            (n, s, DefKind::Fn, mem.mods.ghost_span.is_some())
                                        }
                                        TraitMemberKind::Law(l) => {
                                            let (n, s) = self.decl_ident_text(l.name);
                                            (n, s, DefKind::Law, true)
                                        }
                                        TraitMemberKind::AssocType { name: an, .. } => {
                                            let (n, s) = self.decl_ident_text(*an);
                                            if is_primitive_name(n.as_str()) {
                                                self.refuse_primitive_name(n.as_str(), s);
                                            }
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
                            ItemKind::Comptime(_) | ItemKind::Splice(_) => {
                                self.has_expansions = true;
                            }
                            ItemKind::Impl(_) | ItemKind::Error => {}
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

    /// Sets the module path of the file at the root of the tree being resolved.
    pub fn set_root_mod_path(&mut self, path: &str) with Alloc {
        self.root_mod_path = String::from_str(path);
    }

    /// Names the crate being resolved among `extern_crates`, which then holds all its modules.
    pub fn set_own_crate(&mut self, name: &str) with Alloc {
        self.own_crate = String::from_str(name);
    }

    /// The crate's module `name`, for `segs[i]` right after a `crate` head that no module in the
    /// file's scope is called: `crate::str` beside `use lang::str::str;`, a primitive's name.
    fn own_module(&self, head: PathSegKind, i: usize, name: &String) -> Option<(String, String)> with Alloc {
        let PathSegKind::Crate(_) = head else { return Option::None; };
        if i != 1usize {
            return Option::None;
        }
        let Option::Some(ec) = self.extern_crates.get(&self.own_crate) else { return Option::None; };
        if !ec.mods.contains_key(name) {
            return Option::None;
        }
        Option::Some((self.own_crate.clone(), name.clone()))
    }

    /// How many segments after `crate` in `segs[0..end]` name the root file's own module, or 0.
    fn own_path_segs(&self, mod_tree: &ModTree, segs: &[PathSegKind], end: usize) -> usize with Alloc {
        let bs = self.root_mod_path.as_str().as_bytes();
        if bs.len() == 0usize {
            return 0usize;
        }
        let mut lo = 0usize;
        let mut at = 1usize;
        let mut i = 0usize;
        while i <= bs.len()
            decreases (bs.len() + 1usize) - i
        {
            let sep = i + 1usize < bs.len() && bs[i] == b':' && bs[i + 1usize] == b':';
            if i == bs.len() || sep {
                if at >= end || at >= segs.len() {
                    return 0usize;
                }
                let PathSegKind::Ident(sp) = segs[at] else { return 0usize; };
                let name = self.span_text(sp);
                match self.root_mod_path.as_str().get(lo, i) {
                    Option::Some(part) => if name.as_str() != part { return 0usize; },
                    Option::None => return 0usize,
                }
                if at == 1usize && self.find_mod_child(mod_tree, ModId::ROOT, &name).is_some() {
                    return 0usize;
                }
                at += 1usize;
                if i == bs.len() {
                    break;
                }
                i += 2usize;
                lo = i;
            } else {
                i += 1usize;
            }
        }
        at - 1usize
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
        let mut start = 0usize;
        if let PathSegKind::Crate(_) = segs[0usize] {
            let own = self.own_path_segs(mod_tree, segs, end);
            if own > 0usize {
                cur_mod = ModId::ROOT;
                start = own + 1usize;
            }
        }
        for i in start..end {
            let in_extern = match &cur_ext {
                Option::Some((kname, mpath)) => Option::Some((kname.clone(), mpath.clone())),
                Option::None => Option::None,
            };
            match in_extern {
                Option::Some((kname, mpath)) => match segs[i] {
                    PathSegKind::Ident(sp) => {
                        let seg_name = self.span_text(sp);
                        let mut next_path = mpath;
                        if !next_path.is_empty() {
                            next_path.push_str("::");
                        }
                        next_path.push_str(seg_name.as_str());
                        match self.extern_crates.get(&kname) {
                            Option::Some(ec) => {
                                if ec.mods.contains_key(&next_path) {
                                    cur_ext = Option::Some((kname, next_path));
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
                                    _ => match self.own_module(segs[0usize], i, &seg_name) {
                                        Option::Some(own) => { cur_ext = Option::Some(own); }
                                        Option::None => return Option::None,
                                    },
                                },
                                _ => {
                                    if i == 0usize && self.extern_crates.contains_key(&seg_name) {
                                        cur_ext = Option::Some((seg_name, String::new()));
                                    } else if let Option::Some(own) = self.own_module(segs[0usize], i, &seg_name) {
                                        cur_ext = Option::Some(own);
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

    /// The enum (or re-export of one) that `segs[0..end]` names.
    fn enum_of_path(
        &self,
        mod_tree: &ModTree,
        from_mod: ModId,
        segs: &[PathSegKind],
        end: usize,
    ) -> Option<DefId> with Alloc {
        if end == 0usize || end > segs.len() {
            return Option::None;
        }
        let Option::Some(target) = self.resolve_mod_target(mod_tree, from_mod, segs, end - 1usize) else {
            return Option::None;
        };
        let (name, _) = self.path_seg_text(segs[end - 1usize]);
        match self.lookup_in_target(mod_tree, &target, from_mod, Namespace::Type, &name) {
            LookupOutcome::Found(e) => match e.res {
                Resolution::Def(DefKind::Enum | DefKind::TypeAlias, d) => Option::Some(d),
                _ => Option::None,
            },
            _ => Option::None,
        }
    }

    /// `use E::*;`: binds the variants of `owner`; returns whether anything is new.
    fn glob_variants(&mut self, mod_id: ModId, owner: DefId, vis: VisScope, span: Span) -> bool with Alloc {
        let midx = mod_id.index() as usize;
        let mut to_add: Vec<(String, ScopeEntry)> = Vec::new();
        match self.assoc.enum_variants.get(&owner) {
            Option::Some(vs) => {
                for i in 0usize..vs.len() {
                    to_add.push((
                        vs[i].0.clone(),
                        ScopeEntry {
                            res: Resolution::Def(DefKind::Variant, vs[i].1),
                            vis,
                            origin: BindingOrigin::GlobUse,
                            span,
                        },
                    ));
                }
            }
            // The variants of another crate's enum are not listed here.
            Option::None => {
                let _ = self.open_mods.insert(mod_id, true);
            }
        }
        let mut changed = false;
        if midx < self.mod_scopes.len() {
            self.mod_scopes.update(midx, |sc| {
                for i in 0usize..to_add.len() {
                    if sc.values.insert_glob(to_add[i].0.clone(), to_add[i].1) {
                        changed = true;
                    }
                }
            });
        }
        changed
    }

    fn add_glob_source(&mut self, mod_id: ModId, source: ModId) with Alloc {
        let mut list: Vec<ModId> = Vec::new();
        if let Option::Some(old) = self.glob_sources.get(&mod_id) {
            for i in 0usize..old.len() {
                if old[i] == source {
                    return;
                }
                list.push(old[i]);
            }
        }
        list.push(source);
        let _ = self.glob_sources.insert(mod_id, list);
    }

    /// Whether a path starting with `name` names a library or another crate.
    fn names_crate(&self, name: &String) -> bool with Alloc {
        name.as_str() == "lang" || name.as_str() == "std" || self.extern_crates.contains_key(name)
    }

    /// Records what each leaf of the `use` tree `tree` of `mod_id` reads: a module of this unit and
    /// a name there, or something else.
    fn import_sources(
        &self,
        mod_tree: &ModTree,
        mod_id: ModId,
        prefix: &[PathSegKind],
        tree: &UseTree,
        out: &mut HashMap<(ModId, String), Option<(ModId, String)>>,
        limit: u32,
    ) with Alloc
        decreases limit
    {
        if limit == 0u32 {
            return;
        }
        let mut full: Vec<PathSegKind> = Vec::with_capacity(prefix.len() + tree.prefix.segs.len());
        for i in 0usize..prefix.len() {
            full.push(prefix[i]);
        }
        for i in 0usize..tree.prefix.segs.len() {
            full.push(tree.prefix.segs[i]);
        }
        let n = full.len();
        let alias = match &tree.kind {
            UseTreeKind::Group(children) => {
                for i in 0usize..children.len() {
                    self.import_sources(mod_tree, mod_id, full.as_slice(), &children[i], out, limit - 1u32);
                }
                return;
            }
            UseTreeKind::Glob => return,
            UseTreeKind::Alias { alias, is_underscore: _ } => Option::Some(self.span_text(*alias)),
            UseTreeKind::Simple => Option::None,
        };
        if n == 0usize {
            return;
        }
        let (mut name, _) = self.path_seg_text(full[n - 1usize]);
        // `use a::m::{self}` binds the module, which its own check covers.
        let this_module = name.as_str() == "self" && n >= 2usize;
        if this_module {
            let (parent, _) = self.path_seg_text(full[n - 2usize]);
            name = parent;
        }
        let from = match self.resolve_mod_target(mod_tree, mod_id, full.as_slice(), n - 1usize) {
            Option::Some(ModTarget::Local(m)) => {
                if this_module || (n == 1usize && self.names_crate(&name)) {
                    Option::None
                } else {
                    Option::Some((m, name.clone()))
                }
            }
            _ => Option::None,
        };
        let bound = match alias {
            Option::Some(a) => a,
            Option::None => name,
        };
        let _ = out.insert((mod_id, bound), from);
    }

    /// Follows the imports that would bring `name`, which `m` does not have, into it.
    fn follow_import(
        &self,
        sources: &HashMap<(ModId, String), Option<(ModId, String)>>,
        m: ModId,
        name: &String,
    ) -> ImportEnd with Alloc {
        let mut cur = m;
        let mut want = name.clone();
        for _ in 0usize..(sources.len() + 1usize) {
            let mut src = sources.get(&(cur, want.clone()));
            if src.is_none() {
                if self.is_unlisted(cur) || self.is_open(cur) {
                    return ImportEnd::Elsewhere;
                }
                let mods = self.glob_closure(cur);
                for i in 1usize..mods.len() {
                    src = sources.get(&(mods[i], want.clone()));
                    if src.is_some() {
                        break;
                    }
                }
            }
            match src {
                Option::None => return ImportEnd::Nothing,
                Option::Some(Option::None) => return ImportEnd::Elsewhere,
                Option::Some(Option::Some((next, from))) => {
                    cur = *next;
                    want = from.clone();
                }
            }
        }
        ImportEnd::Cycle
    }

    /// Reports the imports of `tree` that name nothing. A path that leaves this crate is for the
    /// driver, which knows the other crates.
    fn report_unresolved_use(
        &mut self,
        mod_tree: &ModTree,
        mod_id: ModId,
        prefix: &[PathSegKind],
        tree: &UseTree,
        sources: &HashMap<(ModId, String), Option<(ModId, String)>>,
        limit: u32,
    ) with Diag + Alloc
        decreases limit
    {
        if limit == 0u32 {
            return;
        }
        let mut full: Vec<PathSegKind> = Vec::with_capacity(prefix.len() + tree.prefix.segs.len());
        for i in 0usize..prefix.len() {
            full.push(prefix[i]);
        }
        for i in 0usize..tree.prefix.segs.len() {
            full.push(tree.prefix.segs[i]);
        }
        let n = full.len();
        let mut cycle = false;
        match &tree.kind {
            UseTreeKind::Group(children) => {
                for i in 0usize..children.len() {
                    self.report_unresolved_use(mod_tree, mod_id, full.as_slice(), &children[i], sources, limit - 1u32);
                }
                return;
            }
            UseTreeKind::Glob => {
                if self.resolve_mod_target(mod_tree, mod_id, full.as_slice(), n).is_some()
                    || self.enum_of_path(mod_tree, mod_id, full.as_slice(), n).is_some()
                {
                    return;
                }
                // Its names are unknown: report it once, not every use of them.
                let _ = self.open_mods.insert(mod_id, true);
            }
            UseTreeKind::Simple | UseTreeKind::Alias { .. } => {
                if n == 0usize {
                    return;
                }
                let (name, _) = self.path_seg_text(full[n - 1usize]);
                if name.as_str() == "self" {
                    if self.resolve_mod_target(mod_tree, mod_id, full.as_slice(), n - 1usize).is_some()
                        || self.enum_of_path(mod_tree, mod_id, full.as_slice(), n - 1usize).is_some()
                    {
                        return;
                    }
                } else if let Option::Some(target) = self.resolve_mod_target(mod_tree, mod_id, full.as_slice(), n - 1usize) {
                    for k in 0usize..3usize {
                        let ns = if k == 0usize { Namespace::Type } else if k == 1usize { Namespace::Value } else { Namespace::Attr };
                        match self.lookup_in_target(mod_tree, &target, mod_id, ns, &name) {
                            LookupOutcome::NotFound => {}
                            _ => return,
                        }
                    }
                    if let ModTarget::Local(m) = target {
                        match self.follow_import(sources, m, &name) {
                            ImportEnd::Elsewhere => return,
                            ImportEnd::Cycle => {
                                cycle = true;
                            }
                            ImportEnd::Nothing => {}
                        }
                    }
                } else if let Option::Some(owner) = self.enum_of_path(mod_tree, mod_id, full.as_slice(), n - 1usize) {
                    if self.assoc.lookup_member(owner, &name).is_some() || !self.assoc.enum_variants.contains_key(&owner) {
                        return;
                    }
                }
            }
        }
        if n == 0usize || self.has_expansions {
            return;
        }
        // `use x;` names a crate or something of this unit.
        let bare = n == 1usize && match full[0usize] {
            PathSegKind::Ident(sp) => !self.names_crate(&self.span_text(sp)),
            _ => false,
        };
        if !cycle && !bare && !self.leads_into_unit(mod_tree, mod_id, full[0usize]) {
            return;
        }
        // A module whose file was not given holds names no one can list.
        for k in 1usize..n {
            if let Option::Some(ModTarget::Local(m)) = self.resolve_mod_target(mod_tree, mod_id, full.as_slice(), k) {
                if self.is_unlisted(m) {
                    return;
                }
            }
        }
        let mut msg = String::from_str("unresolved import `");
        for i in 0usize..n {
            if i > 0usize {
                msg.push_str("::");
            }
            let (s, _) = self.path_seg_text(full[i]);
            msg.push_str(s.as_str());
        }
        if let UseTreeKind::Glob = &tree.kind {
            msg.push_str("::*");
        }
        msg.push('`');
        emit_resolve_error_at("unknown-name", msg.as_str(), tree.span);
    }

    /// Whether an import starting with `head` can only mean something in this unit.
    fn leads_into_unit(&self, mod_tree: &ModTree, mod_id: ModId, head: PathSegKind) -> bool with Alloc {
        if self.import_is_local(mod_tree, mod_id, head) {
            return true;
        }
        let PathSegKind::Ident(sp) = head else { return false; };
        let name = self.span_text(sp);
        if name.as_str() == "lang" || name.as_str() == "std" || self.extern_crates.contains_key(&name) {
            return false;
        }
        // A module of this unit that the path does not reach from here.
        for i in 0usize..mod_tree.len() {
            if self.find_mod_child(mod_tree, ModId(u32::truncate(i)), &name).is_some() {
                return true;
            }
        }
        false
    }

    /// The primitive an `as` target names, by its name, a path to its declaration, or an alias of
    /// one: `type Wide = u64;` converts as `u64` does.
    fn cast_target(&self, mod_tree: &ModTree, mod_id: ModId, arena: &AstArena, segs: &[PathSegKind], limit: u32) -> Option<PrimTyName> with Alloc
        decreases limit
    {
        let n = segs.len();
        if n == 0usize || limit == 0u32 {
            return Option::None;
        }
        let (last, _) = self.path_seg_text(segs[n - 1usize]);
        let found = match self.resolve_mod_target(mod_tree, mod_id, segs, n - 1usize) {
            Option::Some(target) => self.lookup_in_target(mod_tree, &target, mod_id, Namespace::Type, &last),
            Option::None => LookupOutcome::NotFound,
        };
        if let LookupOutcome::Found(e) = &found {
            // A crate's own struct or enum is no cast target, even one named like a primitive.
            if let Resolution::Def(DefKind::Struct | DefKind::Enum, _) = e.res {
                if self.declares(&last) {
                    return Option::None;
                }
            }
            if let Resolution::Def(_, d) = e.res {
                if let Option::Some(alias) = self.alias_targets.get(&d) {
                    let (home, ty) = *alias;
                    let Option::Some(t) = arena.types.get(ty) else { return Option::None; };
                    let TypeKind::Path { path, index_expr: _ } = &t.kind else { return Option::None; };
                    let mut body: Vec<PathSegKind> = Vec::with_capacity(path.segs.len());
                    for i in 0usize..path.segs.len() {
                        if path.segs[i].args.is_some() {
                            return Option::None;
                        }
                        body.push(path.segs[i].kind);
                    }
                    return self.cast_target(mod_tree, home, arena, body.as_slice(), limit - 1u32);
                }
            }
        }
        if n > 1usize {
            match found {
                LookupOutcome::Found(e) => {
                    // A library exports its primitives as types; a crate cannot declare one.
                    let Resolution::Def(DefKind::PrimType | DefKind::TypeAlias, _) = e.res else { return Option::None; };
                }
                // A library may be only partly loaded.
                LookupOutcome::NotFound => {
                    if !(self.partial_externs && (self.span_is(segs[0usize], "lang") || self.span_is(segs[0usize], "std"))) {
                        return Option::None;
                    }
                }
                _ => return Option::None,
            }
        }
        classify_prim_ty(last.as_str())
    }

    fn span_is(&self, seg: PathSegKind, name: &str) -> bool with Alloc {
        let (s, _) = self.path_seg_text(seg);
        s.as_str() == name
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
                    // `use E::*;`: the variants of an enum.
                    Option::None => match self.enum_of_path(mod_tree, mod_id, full.as_slice(), full.len()) {
                        Option::Some(owner) => (self.glob_variants(mod_id, owner, vis, tree.span), true),
                        Option::None => (false, false),
                    },
                    Option::Some(ModTarget::Local(target_mod)) => {
                        let tidx = target_mod.index() as usize;
                        let midx = mod_id.index() as usize;
                        if tidx >= self.mod_scopes.len() || midx >= self.mod_scopes.len() {
                            return (false, false);
                        }
                        self.add_glob_source(mod_id, target_mod);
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
                        if self.partial_externs {
                            let _ = self.open_mods.insert(mod_id, true);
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
                        // Binds nothing: what it names is checked with the unresolved imports.
                        if *is_underscore {
                            return (false, false);
                        }
                        self.span_text(*alias)
                    }
                    _ => orig_name.clone(),
                };
                let _ = self.imported_names.insert(bind_name.clone(), orig_name.clone());
                let _ = self.mod_imports.insert((mod_id, bind_name.clone()), true);
                if orig_name.as_str() == "self" && last_idx > 0usize {
                    let (parent_name, _) = self.path_seg_text(full[last_idx - 1usize]);
                    let _ = self.mod_imports.insert((mod_id, parent_name.clone()), true);
                    let _ = self.imported_names.insert(parent_name.clone(), parent_name);
                }
                let target = match self.resolve_mod_target(mod_tree, mod_id, full.as_slice(), last_idx) {
                    Option::Some(t) => t,
                    // `use E::A;`: one variant.
                    Option::None => match self.enum_of_path(mod_tree, mod_id, full.as_slice(), last_idx) {
                        Option::Some(owner) => match self.assoc.lookup_member(owner, &orig_name) {
                            Option::Some((DefKind::Variant, v)) => {
                                let imp = ScopeEntry {
                                    res: Resolution::Def(DefKind::Variant, v),
                                    vis,
                                    origin: BindingOrigin::ExplicitUse,
                                    span: last_sp,
                                };
                                let midx = mod_id.index() as usize;
                                let mut changed = false;
                                self.mod_scopes.update(midx, |sc| {
                                    if sc.values.insert_direct(bind_name.clone(), imp) {
                                        changed = true;
                                    }
                                });
                                return (changed, true);
                            }
                            // The variants of another crate's enum are not listed here.
                            _ => return (false, !self.assoc.enum_variants.contains_key(&owner)),
                        },
                        Option::None => return (false, false),
                    },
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
        let mut unresolved: Vec<usize> = Vec::new();
        for i in 0usize..pending_uses.len() {
            if !pending_uses[i].settled {
                unresolved.push(i);
            }
        }
        if unresolved.is_empty() {
            return;
        }
        let mut sources: HashMap<(ModId, String), Option<(ModId, String)>> = HashMap::new();
        for i in 0usize..pending_uses.len() {
            let mid = pending_uses[i].mod_id;
            if let Option::Some(it) = arena.items.get(pending_uses[i].item_id) {
                if let ItemKind::Use(ut) = &it.kind {
                    self.import_sources(mod_tree, mid, empty_prefix.as_slice(), ut, &mut sources, 16u32);
                }
            }
        }
        for u in 0usize..unresolved.len() {
            let i = unresolved[u];
            let mid = pending_uses[i].mod_id;
            if let Option::Some(it) = arena.items.get(pending_uses[i].item_id) {
                if let ItemKind::Use(ut) = &it.kind {
                    self.report_unresolved_use(mod_tree, mid, empty_prefix.as_slice(), ut, &sources, 16u32);
                }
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
        site: AttrSite,
        map: &mut ResolveMap,
    ) with Diag + Alloc {
        match arena.attrs.get(aid) {
            Option::None => {}
            Option::Some(a) => {
                if a.path.segs.len() == 1usize {
                    let (name, _) = self.path_seg_text(a.path.segs[0usize]);
                    // A contract written as an attribute is refused, whatever an import names so.
                    if is_clause_word(name.as_bytes()) {
                        let _ = map.attr_res.insert(aid, Resolution::Err);
                        refuse_unknown_attr(name.as_str(), a.span);
                        return;
                    }
                    // An aliased import is checked as what it imports.
                    let known = match self.imported_names.get(&name) {
                        Option::Some(orig) => orig.clone(),
                        Option::None => name.clone(),
                    };
                    // Every later pass knows `derive` by name.
                    if known.as_str() == "derive" && name.as_str() != "derive" {
                        let _ = map.attr_res.insert(aid, Resolution::Err);
                        emit_resolve_error_at("unknown-attribute", "`derive` is read only under its own name, not an alias", a.span);
                        return;
                    }
                    match classify_builtin_attr(name.as_bytes()) {
                        Option::Some(bi) => {
                            let _ = map.attr_res.insert(aid, Resolution::BuiltinAttr(bi));
                            self.check_attr(arena, a, name.as_str(), site);
                            return;
                        }
                        Option::None => {}
                    }
                    match self.lookup_in_mod(mod_tree, mod_id, mod_id, Namespace::Attr, &name) {
                        LookupOutcome::Found(entry) => {
                            let _ = map.attr_res.insert(aid, entry.res);
                            self.check_attr(arena, a, known.as_str(), site);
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
                            // A file checked on its own does not load the libraries, so an
                            // attribute one of them declares resolves to nothing here.  The test
                            // runner's and prover's inner directives need no `use`.
                            let directive = site.kind == SiteKind::Inner
                                && match known.as_bytes() { b"oracle" | b"run" | b"auto" => true, _ => false };
                            let imported = (self.imported_names.contains_key(&name) || self.is_open(mod_id))
                                && is_library_attr(known.as_bytes());
                            if directive || imported {
                                self.check_attr(arena, a, known.as_str(), site);
                            } else {
                                refuse_unknown_attr(name.as_str(), a.span);
                            }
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
                                    self.check_attr(arena, a, name.as_str(), site);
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
                                    refuse_unknown_attr(name.as_str(), a.span);
                                }
                            }
                        }
                        Option::None => {
                            let _ = map.attr_res.insert(aid, Resolution::Err);
                            let (root, _) = self.path_seg_text(a.path.segs[0usize]);
                            let library = match root.as_bytes() {
                                b"std" | b"lang" | b"tactics_api" | b"derive" | b"tools" | b"compiler" => true,
                                _ => false,
                            };
                            if library && is_library_attr(name.as_bytes()) {
                                self.check_attr(arena, a, name.as_str(), site);
                            } else {
                                refuse_unknown_attr(name.as_str(), a.span);
                            }
                        }
                    }
                }
                // Resolve positional path args (e.g. `#[derive(Copy, Eq)]`) in type namespace.
                let derives = a.path.segs.len() > 0usize
                    && self.path_seg_text(a.path.segs[a.path.segs.len() - 1usize]).0.as_str() == "derive";
                if let Option::Some(args) = &a.args {
                    for gi in 0usize..args.len() {
                        if let AttrArgAst::Pos(eid) = &args[gi] {
                            if let Option::Some(ex) = arena.exprs.get(*eid) {
                                if let ExprKind::Path(p) = &ex.kind {
                                    if p.segs.len() == 1usize {
                                        let (tname, _) = self.path_seg_text(p.segs[0usize].kind);
                                        // A library deriver is a name in scope; anything else derives nothing.
                                        if derives && !self.has_expansions && !is_builtin_derive(tname.as_bytes())
                                            && !self.in_scope(mod_tree, mod_id, &tname)
                                        {
                                            let mut msg = String::from_str("nothing derives `");
                                            msg.push_str(tname.as_str());
                                            msg.push('`');
                                            emit_resolve_error_at("unknown-derive", msg.as_str(), ex.span);
                                        }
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

    /// Resolves and checks the attributes of a `trait`, `impl` or `effect` member.
    fn resolve_member_attrs(
        &self,
        mod_tree: &ModTree,
        mod_id: ModId,
        arena: &AstArena,
        attrs: IdRange<AttrAst>,
        site: AttrSite,
        map: &mut ResolveMap,
    ) with Diag + Alloc {
        for i in 0u32..attrs.len() {
            self.resolve_attr_id(mod_tree, mod_id, arena, attrs.at(i), site, map);
        }
    }

    /// Refuses the attribute `a`, known as `name`, unless something reads it at `site`.
    fn check_attr(&self, arena: &AstArena, a: &AttrAst, name: &str, site: AttrSite) with Diag + Alloc {
        if !attr_read_at(name.as_bytes(), site) {
            let mut msg = String::from_str("nothing reads `#[");
            msg.push_str(name);
            msg.push_str("]` here");
            emit_resolve_error_at("misplaced-attribute", msg.as_str(), a.span);
        } else if !self.attr_args_read(arena, name.as_bytes(), a) {
            let mut msg = String::from_str("nothing reads these arguments of `#[");
            msg.push_str(name);
            msg.push_str("]`");
            emit_resolve_error_at("bad-attribute-args", msg.as_str(), a.span);
        }
    }

    /// The expression of the positional argument `i` of `a`.
    fn attr_arg(&self, arena: &AstArena, a: &AttrAst, i: usize) -> Option<ExprId> {
        let Option::Some(args) = &a.args else { return Option::None; };
        if i >= args.len() {
            return Option::None;
        }
        match &args[i] {
            AttrArgAst::Pos(e) => Option::Some(*e),
            AttrArgAst::Named { .. } => Option::None,
        }
    }

    fn attr_arg_is_str(&self, arena: &AstArena, a: &AttrAst, i: usize) -> bool {
        let Option::Some(e) = self.attr_arg(arena, a, i) else { return false; };
        let Option::Some(x) = arena.exprs.get(e) else { return false; };
        match &x.kind {
            ExprKind::Lit(LitAst::Str(_)) => true,
            _ => false,
        }
    }

    fn expr_is_path(&self, arena: &AstArena, e: ExprId) -> bool {
        let Option::Some(x) = arena.exprs.get(e) else { return false; };
        match &x.kind {
            ExprKind::Path(_) => true,
            _ => false,
        }
    }

    /// The single identifier `e` names, or nothing.
    fn expr_word(&self, arena: &AstArena, e: ExprId) -> String with Alloc {
        let Option::Some(x) = arena.exprs.get(e) else { return String::new(); };
        match &x.kind {
            ExprKind::Path(tp) => if tp.segs.len() == 1usize {
                let (n, _) = self.path_seg_text(tp.segs[0usize].kind);
                n
            } else {
                String::new()
            },
            _ => String::new(),
        }
    }

    fn attr_arg_word(&self, arena: &AstArena, a: &AttrAst, i: usize) -> String with Alloc {
        match self.attr_arg(arena, a, i) {
            Option::Some(e) => self.expr_word(arena, e),
            Option::None => String::new(),
        }
    }

    /// Whether something reads the arguments `a` gives the attribute `name`.
    fn attr_args_read(&self, arena: &AstArena, name: &[u8], a: &AttrAst) -> bool with Alloc {
        let n = match &a.args {
            Option::Some(args) => args.len(),
            Option::None => 0usize,
        };
        // How many of the arguments are positional paths.
        let mut paths = 0usize;
        let mut positional = 0usize;
        for i in 0usize..n {
            if let Option::Some(e) = self.attr_arg(arena, a, i) {
                positional += 1usize;
                if self.expr_is_path(arena, e) {
                    paths += 1usize;
                }
            }
        }
        match name {
            b"dict" | b"tactic" | b"test" | b"cold" | b"simp" | b"ext" | b"elim" | b"rule"
            | b"lint" | b"metric" => n == 0usize,
            b"prim" | b"lang" | b"syscall" | b"doc" => n == 1usize && self.attr_arg_is_str(arena, a, 0usize),
            b"ext_op" => n == 1usize && (self.attr_arg_is_str(arena, a, 0usize) || paths == 1usize),
            b"kernel" => self.attr_arg_is_str(arena, a, 0usize)
                && (n == 1usize || (n == 2usize && self.attr_arg_word(arena, a, 1usize).as_str() == "contract")),
            b"ffi" => {
                if !self.attr_arg_is_str(arena, a, 0usize) || n > 2usize {
                    return false;
                }
                if n == 1usize {
                    return true;
                }
                let Option::Some(args) = &a.args else { return false; };
                match &args[1usize] {
                    AttrArgAst::Named { name: key, value, span: _ } =>
                        self.span_text(*key).as_str() == "satisfied_by" && self.expr_is_path(arena, *value),
                    AttrArgAst::Pos(_) => false,
                }
            }
            b"attribute" => {
                // The declared name must not be taken by a built-in or a clause.
                let declared = self.attr_arg_word(arena, a, 0usize);
                if declared.is_empty() || classify_builtin_attr(declared.as_bytes()).is_some()
                    || is_clause_word(declared.as_bytes()) || n > 2usize
                {
                    return false;
                }
                if n == 1usize {
                    return true;
                }
                let Option::Some(e) = self.attr_arg(arena, a, 1usize) else { return false; };
                let Option::Some(x) = arena.exprs.get(e) else { return false; };
                match &x.kind {
                    ExprKind::Call { callee, .. } => self.expr_word(arena, *callee).as_str() == "adds",
                    _ => false,
                }
            }
            b"target" => n == 1usize && self.attr_arg_word(arena, a, 0usize).as_str() == "a64",
            b"must_use" => n == 0usize || (n == 1usize && self.attr_arg_is_str(arena, a, 0usize)),
            b"inline" => {
                let word = self.attr_arg_word(arena, a, 0usize);
                n == 0usize || (n == 1usize && (word.as_str() == "always" || word.as_str() == "never"))
            }
            b"deriver" | b"quote_of" | b"dispatch_by" => n == 1usize && paths == 1usize,
            b"derive" => paths == n,
            b"allow" | b"warn" | b"deny" | b"auto" => n > 0usize && paths == n,
            b"repr" => n > 0usize && positional == n,
            b"run" => {
                let Option::Some(e) = self.attr_arg(arena, a, 0usize) else { return false; };
                let Option::Some(x) = arena.exprs.get(e) else { return false; };
                match &x.kind {
                    ExprKind::Lit(LitAst::Int { .. }) => n == 1usize,
                    _ => false,
                }
            }
            _ => true,
        }
    }

    /// Whether every segment of `tp` is an identifier starting in lower case.
    fn all_lower_case(&self, tp: &TypePathAst) -> bool with Alloc {
        for i in 0usize..tp.segs.len() {
            let PathSegKind::Ident(sp) = tp.segs[i].kind else { return false; };
            let name = self.span_text(sp);
            if name.is_empty() {
                return false;
            }
            let first = name.as_str().as_bytes()[0usize];
            if !(first == b'_' || (first >= b'a' && first <= b'z')) {
                return false;
            }
        }
        true
    }

    /// Resolves a `TypePathAst` in `ns` (`Type` or `Value`), handling lexical ribs, `Self`,
    /// primitive types, built-in effects, associated items, enum variants, and generated `::` items.
    /// Whether the first segment of `tp` names a type or `const` parameter in scope.
    fn head_is_generic(&self, tp: &TypePathAst) -> bool with Alloc {
        if tp.segs.len() == 0usize {
            return false;
        }
        let PathSegKind::Ident(_) = tp.segs[0usize].kind else {
            return false;
        };
        let (name, _) = self.path_seg_text(tp.segs[0usize].kind);
        match self.lookup_lexical(&name, self.current_hygiene) {
            Option::Some(r) => match r {
                Resolution::Def(k, _) => k == DefKind::GenericTypeParam || k == DefKind::GenericConstParam,
                _ => false,
            },
            Option::None => false,
        }
    }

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
                // A tactic's arguments name its combinators (`then`, `cases`, ..) without imports.
                let saved = self.in_tactic_args;
                self.in_tactic_args = true;
                for i in 0usize..args.len() {
                    match args[i] {
                        JArgAst::Expr(eid) => {
                            self.resolve_expr(mod_tree, mod_id, arena, eid, map, limit - 1u32);
                        }
                        JArgAst::Hole(_) => {}
                    }
                }
                self.in_tactic_args = saved;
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
                    if res == Resolution::Err && index_expr.is_none() {
                        self.check_unknown_type_name(mod_tree, mod_id, path);
                    }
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
                TypeKind::Ref { label, inner, .. } => {
                    if let Option::Some(sp) = label {
                        let text = self.span_text(*sp);
                        if text.as_str() == "'static" {
                            let _ = map.static_refs.insert(tid, true);
                        }
                    }
                    self.resolve_type(mod_tree, mod_id, arena, *inner, map, limit - 1u32);
                }
                TypeKind::RawPtr { inner, .. }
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
                    if let Resolution::Def(_, d) = self.resolve_type_path(mod_tree, mod_id, path, Namespace::Type) {
                        let at = (path.span.file.index(), path.span.lo, path.span.hi);
                        let same = match map.bound_res.get(&at) {
                            Option::Some(Option::Some(old)) => *old == d,
                            Option::Some(Option::None) => false,
                            Option::None => true,
                        };
                        let _ = map.bound_res.insert(at, if same { Option::Some(d) } else { Option::None });
                    } else {
                        self.check_unknown_bound(mod_tree, mod_id, path);
                    }
                    // `Tr<X = T>` and `Tr<T>` name types too.
                    for si in 0usize..path.segs.len() {
                        if let Option::Some(gargs) = &path.segs[si].args {
                            self.resolve_generic_args(mod_tree, mod_id, arena, gargs.as_slice(), map, limit - 1u32);
                        }
                    }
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
                    if self.resolve_type_path(mod_tree, mod_id, tp, Namespace::Type) == Resolution::Err {
                        self.check_unknown_effect(mod_tree, mod_id, tp);
                    }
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
        let mut seen: Vec<String> = Vec::new();
        for i in 0usize..params.len() {
            match &params[i] {
                GenericParamAst::Type { name, bounds, default_ty, span } => {
                    let nm = self.span_text(*name);
                    self.note_member(&nm, *name, &mut seen);
                    if is_primitive_name(nm.as_str()) {
                        self.refuse_primitive_name(nm.as_str(), *name);
                    }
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
                    self.note_member(&nm, *name, &mut seen);
                    if is_primitive_name(nm.as_str()) {
                        self.refuse_primitive_name(nm.as_str(), *name);
                    }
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
                    self.note_member(&nm, *name, &mut seen);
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

    /// The constant, variant or unit struct a bare pattern `name` means.
    fn names_constant(&self, mod_tree: &ModTree, mod_id: ModId, name: &String) -> Option<Resolution> with Alloc {
        match self.lookup_in_mod(mod_tree, mod_id, mod_id, Namespace::Value, name) {
            LookupOutcome::Found(entry) => match entry.res {
                Resolution::Def(DefKind::Const | DefKind::Variant | DefKind::Struct, _) => Option::Some(entry.res),
                _ => Option::None,
            },
            _ => Option::None,
        }
    }

    fn refuse_constant_binder(&self, name: &str, sp: Span) with Diag + Alloc {
        let mut msg = String::from_str("`");
        msg.push_str(name);
        msg.push_str("` names a constant or variant here, so it cannot bind: rename it");
        emit_resolve_error_at("shadows-constant", msg.as_str(), sp);
    }

    /// Resolves a pattern that must bind its names: a parameter, plain `let` or binder.
    fn resolve_binder_pat(
        &mut self,
        mod_tree: &ModTree,
        mod_id: ModId,
        arena: &AstArena,
        pat_id: PatId,
        map: &mut ResolveMap,
        limit: u32,
    ) with Diag + Alloc
        decreases limit
    {
        if limit == 0u32 {
            return;
        }
        let saved = self.irrefutable;
        self.irrefutable = true;
        self.resolve_pat(mod_tree, mod_id, arena, pat_id, false, map, limit - 1u32);
        self.irrefutable = saved;
    }

    /// `refuse_duplicate_binders` for a single pattern.
    fn refuse_repeated_names(&self, arena: &AstArena, map: &ResolveMap, pid: PatId) with Diag + Alloc {
        let mut seen: Vec<String> = Vec::new();
        self.collect_binders(arena, map, pid, &mut seen, 64u32);
    }

    /// Refuses a name bound twice by the patterns `pats` of one parameter list or binder: the later
    /// binding would hide the earlier one.
    fn refuse_duplicate_binders(&self, arena: &AstArena, map: &ResolveMap, pats: &Vec<PatId>) with Diag + Alloc {
        let mut seen: Vec<String> = Vec::new();
        for i in 0usize..pats.len() {
            self.collect_binders(arena, map, pats[i], &mut seen, 64u32);
        }
    }

    fn collect_binders(&self, arena: &AstArena, map: &ResolveMap, pid: PatId, seen: &mut Vec<String>, limit: u32)
        with Diag + Alloc
        decreases limit
    {
        if limit == 0u32 {
            return;
        }
        let Option::Some(p) = arena.pats.get(pid) else { return; };
        match &p.kind {
            PatKind::Ident { name, subpat, .. } => {
                if let Option::Some(Resolution::Local(_)) = map.pat_res.get(&pid) {
                    self.note_binder(*name, seen);
                }
                if let Option::Some(s) = subpat {
                    self.collect_binders(arena, map, *s, seen, limit - 1u32);
                }
            }
            PatKind::Ref { inner, .. } => self.collect_binders(arena, map, *inner, seen, limit - 1u32),
            PatKind::Tuple(elems) | PatKind::Slice(elems) | PatKind::TupleStruct { elems, .. } => {
                for i in 0usize..elems.len() {
                    match &elems[i] {
                        PatElem::Pat { pat: ep, .. } => self.collect_binders(arena, map, *ep, seen, limit - 1u32),
                        PatElem::Rest { binding, .. } => {
                            if let Option::Some(bsp) = binding {
                                self.note_binder(*bsp, seen);
                            }
                        }
                    }
                }
            }
            PatKind::Struct { fields, .. } => {
                for i in 0usize..fields.len() {
                    if let FieldPatAst::Field { field_name, pat: fpat, .. } = &fields[i] {
                        match fpat {
                            Option::Some(fp) => self.collect_binders(arena, map, *fp, seen, limit - 1u32),
                            Option::None => self.note_binder(*field_name, seen),
                        }
                    }
                }
            }
            // Every alternative binds the same names: each is checked on its own.
            PatKind::Or(alts) => {
                let base = seen.len();
                for i in 0usize..alts.len() {
                    let mut local: Vec<String> = Vec::new();
                    for k in 0usize..base {
                        local.push(seen[k].clone());
                    }
                    self.collect_binders(arena, map, alts[i], &mut local, limit - 1u32);
                    if i == 0usize {
                        for k in base..local.len() {
                            seen.push(local[k].clone());
                        }
                    }
                }
            }
            _ => {}
        }
    }

    /// Generic parameters, fields, variants and trait functions are looked up by name, so a second
    /// of one name would take the first's place.
    fn note_member(&self, name: &String, sp: Span, seen: &mut Vec<String>) with Diag + Alloc {
        if name.is_empty() {
            return;
        }
        for i in 0usize..seen.len() {
            if seen[i].as_str() == name.as_str() {
                let mut msg = String::from_str("`");
                msg.push_str(name.as_str());
                msg.push_str("` is declared twice here: rename one");
                emit_resolve_error_at("duplicate-def", msg.as_str(), sp);
                return;
            }
        }
        seen.push(name.clone());
    }

    fn note_fields(&self, body: &StructBodyAst) with Diag + Alloc {
        let StructBodyAst::Record(fs) = body else { return; };
        let mut seen: Vec<String> = Vec::new();
        for i in 0usize..fs.len() {
            if let FieldDeclAst::Field { name, span, .. } = &fs[i] {
                let (nm, _) = self.decl_ident_text(*name);
                self.note_member(&nm, *span, &mut seen);
            }
        }
    }

    fn note_binder(&self, sp: Span, seen: &mut Vec<String>) with Diag + Alloc {
        let nm = self.span_text(sp);
        for i in 0usize..seen.len() {
            if seen[i].as_str() == nm.as_str() {
                let mut msg = String::from_str("`");
                msg.push_str(nm.as_str());
                msg.push_str("` is bound twice here: rename one");
                emit_resolve_error_at("duplicate-binding", msg.as_str(), sp);
                return;
            }
        }
        seen.push(nm);
    }

    /// Adds to `soft_names` the variables of a quantifier and of those its body ends in.
    fn push_quant_names(&mut self, arena: &AstArena, eid: ExprId, limit: u32) with Alloc
        decreases limit
    {
        if limit == 0u32 {
            return;
        }
        let Option::Some(ex) = arena.exprs.get(eid) else { return; };
        let ExprKind::Quant { binders, body, .. } = &ex.kind else { return; };
        for i in 0usize..binders.len() {
            let pid = match &binders[i] {
                QuantBinder::Bounded { pat, .. } => *pat,
                QuantBinder::Typed { pat, .. } => *pat,
            };
            if let Option::Some(p) = arena.pats.get(pid) {
                if let PatKind::Ident { name, .. } = &p.kind {
                    let nm = self.span_text(*name);
                    self.soft_names.push(nm);
                }
            }
        }
        if let Option::Some(b) = arena.blocks.get(*body) {
            if let Option::Some(tail) = b.tail {
                self.push_quant_names(arena, tail, limit - 1u32);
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
                        if let Option::Some(res) = self.names_constant(mod_tree, mod_id, &nm) {
                            if !self.irrefutable {
                                let _ = map.pat_res.insert(pat_id, res);
                                return;
                            }
                            self.refuse_constant_binder(nm.as_str(), *name);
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
                                    let _ = map.shorthand_res.insert((field_name.file.index(), field_name.lo, field_name.hi), lid);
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
        let mut decreases_seen = false;
        for i in 0u32..clauses.len() {
            let cid = clauses.at(i);
            match arena.clauses.get(cid) {
                Option::None => {}
                Option::Some(cl) => {
                    // Only one measure is checked, so a second would be dropped.
                    if cl.kind == ClauseKind::Decreases {
                        if decreases_seen {
                            emit_resolve_error_at("duplicate-clause", "a second `decreases` is not checked: write one, or a tuple", cl.span);
                        }
                        decreases_seen = true;
                    }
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
        let soft = self.soft_names.len();
        self.push_local_items(mod_tree, mod_id, arena, bid, map);
        match arena.blocks.get(bid) {
            Option::None => {}
            Option::Some(blk) => {
                for i in 0u32..blk.stmts.len() {
                    self.resolve_stmt(mod_tree, mod_id, arena, blk.stmts.at(i), map, limit - 1u32);
                }
                match blk.tail {
                    Option::Some(te) => {
                        if self.in_ghost_code {
                            self.note_lemma_call(arena, te);
                        }
                        self.resolve_expr(mod_tree, mod_id, arena, te, map, limit - 1u32);
                    }
                    Option::None => {}
                }
            }
        }
        self.soft_names.truncate(soft);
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
                    if let Option::Some(it) = arena.items.get(*iid) {
                        if let ItemKind::Use(_) = &it.kind {
                            emit_resolve_error_at("local-use", "`use` inside a function body is not supported; move it to the module", it.span);
                        }
                    }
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
                    if else_block.is_some() {
                        self.resolve_pat(mod_tree, mod_id, arena, *pat, true, map, limit - 1u32);
                    } else {
                        self.resolve_binder_pat(mod_tree, mod_id, arena, *pat, map, limit - 1u32);
                    }
                    self.refuse_repeated_names(arena, map, *pat);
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
                    let in_ghost = self.in_ghost_code;
                    self.in_ghost_code = true;
                    self.resolve_expr(mod_tree, mod_id, arena, *eid, map, limit - 1u32);
                    self.in_ghost_code = in_ghost;
                    self.old_ctx = saved;
                }
                StmtKind::GhostAssign { lhs, rhs, .. } | StmtKind::Assign { lhs, rhs, .. } => {
                    self.resolve_assign(mod_tree, mod_id, arena, *lhs, *rhs, map, limit - 1u32);
                }
                StmtKind::GhostExpr { expr, by_just } => {
                    let saved = self.old_ctx;
                    if saved == OldContext::Normal {
                        self.old_ctx = OldContext::Allowed;
                    }
                    self.note_lemma_call(arena, *expr);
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
                    // An `assert forall ..` names its variables in its `by`.
                    let soft = self.soft_names.len();
                    self.push_quant_names(arena, *pred, limit - 1u32);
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
                    self.soft_names.truncate(soft);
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
                    if self.in_ghost_code {
                        self.note_lemma_call(arena, *expr);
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
                }
            },
        }
    }

    /// Both sides of an assignment. Only a place may be assigned: every back end drops an
    /// assignment to anything else, such as `(x, y) = (y, x)`.
    fn resolve_assign(
        &mut self,
        mod_tree: &ModTree,
        mod_id: ModId,
        arena: &AstArena,
        lhs: ExprId,
        rhs: ExprId,
        map: &mut ResolveMap,
        limit: u32,
    ) with Diag + Alloc
        decreases limit
    {
        if limit == 0u32 {
            return;
        }
        if let Option::Some(target) = arena.exprs.get(lhs) {
            match &target.kind {
                ExprKind::Path(_) | ExprKind::Field { .. } | ExprKind::TupleIndex { .. } | ExprKind::Index { .. }
                | ExprKind::Unary { op: UnOp::Deref, .. } | ExprKind::Splice(_) | ExprKind::Error => {}
                _ => emit_resolve_diag(
                    "invalid-assign-target",
                    DiagSeverity::Error,
                    "only a variable, field, index or `*` expression can be assigned; destructuring assignment is not supported",
                    Option::None,
                ),
            }
        }
        self.resolve_expr(mod_tree, mod_id, arena, lhs, map, limit - 1u32);
        self.resolve_expr(mod_tree, mod_id, arena, rhs, map, limit - 1u32);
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
                ExprKind::Lit(_) | ExprKind::Splice(_) | ExprKind::Error => {}
                ExprKind::Path(tp) => {
                    let generic = self.head_is_generic(tp);
                    if generic {
                        let _ = map.generic_heads.insert(eid, true);
                    }
                    // `T::x` is never the item `x` of another `T`.
                    let res = if generic && tp.segs.len() >= 2usize {
                        Resolution::Err
                    } else {
                        self.resolve_type_path(mod_tree, mod_id, tp, Namespace::Value)
                    };
                    if res == Resolution::Err && tp.segs.len() >= 2usize && !generic {
                        self.deferred_members.push((eid, mod_id, self.current_self_def));
                    }
                    if res == Resolution::Err && self.is_unknown_root(mod_tree, mod_id, tp) {
                        let _ = map.unknown_roots.insert(eid, true);
                        if !self.is_dangling_lemma(eid, tp) {
                            self.check_unknown_value(mod_tree, mod_id, tp, expr.span);
                        }
                    }
                    if res == Resolution::Err && !generic && self.all_lower_case(tp) {
                        let _ = map.external_fns.insert(eid, true);
                    }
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
                    if res == Resolution::Err {
                        self.check_unknown_type_name(mod_tree, mod_id, path);
                    }
                    for i in 0usize..fields.len() {
                        match &fields[i] {
                            FieldInitAst::Field { name, value, .. } => match value {
                                Option::Some(ve) => {
                                    self.resolve_expr(mod_tree, mod_id, arena, *ve, map, limit - 1u32);
                                }
                                Option::None => {
                                    let nm = self.span_text(*name);
                                    if let Option::Some(Resolution::Local(lid)) = self.lookup_lexical(&nm, self.current_hygiene) {
                                        let _ = map.shorthand_res.insert((name.file.index(), name.lo, name.hi), lid);
                                    }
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
                | ExprKind::Unary { operand: base, .. } => {
                    self.resolve_expr(mod_tree, mod_id, arena, *base, map, limit - 1u32);
                }
                ExprKind::Labeled { label, body } => {
                    let name = self.span_text(*label);
                    self.labels.push((name, eid));
                    self.resolve_expr(mod_tree, mod_id, arena, *body, map, limit - 1u32);
                    let _ = self.labels.pop();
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
                    match self.cast_target(mod_tree, mod_id, arena, target.segs.as_slice(), 16u32) {
                        Option::Some(p) => {
                            let _ = map.expr_res.insert(eid, Resolution::PrimTy(p));
                        }
                        // The checker would give the cast any type it is used at.
                        Option::None => emit_resolve_error_at("invalid-cast", "`as` converts only to a primitive type", expr.span),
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
                ExprKind::Return(val) | ExprKind::Resume(val) => {
                    match val {
                        Option::Some(ve) => self.resolve_expr(mod_tree, mod_id, arena, *ve, map, limit - 1u32),
                        Option::None => {}
                    }
                }
                ExprKind::Break { label, value } => {
                    self.resolve_jump_label(eid, *label, map);
                    match value {
                        Option::Some(ve) => self.resolve_expr(mod_tree, mod_id, arena, *ve, map, limit - 1u32),
                        Option::None => {}
                    }
                }
                ExprKind::Continue { label } => self.resolve_jump_label(eid, *label, map),
                ExprKind::Closure { params, body, .. } => {
                    // A closure body cannot jump out of itself: it sees no label around it.
                    self.labels.push((String::new(), eid));
                    self.push_rib(RibKind::FnParams);
                    for i in 0usize..params.len() {
                        match params[i].ty {
                            Option::Some(tid) => {
                                self.resolve_type(mod_tree, mod_id, arena, tid, map, limit - 1u32);
                            }
                            Option::None => {}
                        }
                        self.resolve_binder_pat(mod_tree, mod_id, arena, params[i].pat, map, limit - 1u32);
                    }
                    let mut pats: Vec<PatId> = Vec::new();
                    for i in 0usize..params.len() {
                        pats.push(params[i].pat);
                    }
                    self.refuse_duplicate_binders(arena, map, &pats);
                    match body {
                        ClosureBody::TypedBlock { ret, row, clauses, body: bid } => {
                            self.resolve_ret_type(mod_tree, mod_id, arena, ret, map, limit - 1u32);
                            match row {
                                Option::Some(r) => self.resolve_row(mod_tree, mod_id, arena, r, map, limit - 1u32),
                                Option::None => {}
                            }
                            self.push_rib(RibKind::ClauseLabels);
                            let soft = self.soft_names.len();
                            if let RetTypeAst::Named(parts, _) = ret {
                                for k in 0usize..parts.len() {
                                    let rname = self.span_text(parts[k].name);
                                    self.soft_names.push(rname);
                                }
                            }
                            self.resolve_clauses(mod_tree, mod_id, arena, *clauses, false, false, map, limit - 1u32);
                            self.soft_names.truncate(soft);
                            self.resolve_block(mod_tree, mod_id, arena, *bid, map, limit - 1u32);
                            self.pop_rib();
                        }
                        ClosureBody::Expr(be) => {
                            self.resolve_expr(mod_tree, mod_id, arena, *be, map, limit - 1u32);
                        }
                        ClosureBody::Assign { lhs, rhs, .. } => {
                            self.resolve_assign(mod_tree, mod_id, arena, *lhs, *rhs, map, limit - 1u32);
                        }
                    }
                    self.pop_rib();
                    let _ = self.labels.pop();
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
                    self.refuse_repeated_names(arena, map, *pat);
                }
                ExprKind::Match { scrutinee, arms } => {
                    self.resolve_expr(mod_tree, mod_id, arena, *scrutinee, map, limit - 1u32);
                    for i in 0u32..arms.len() {
                        match arena.arms.get(arms.at(i)) {
                            Option::Some(MatchArm::Arm { pat, guard, body, .. }) => {
                                self.push_rib(RibKind::MatchArm);
                                self.resolve_pat(mod_tree, mod_id, arena, *pat, true, map, limit - 1u32);
                                self.refuse_repeated_names(arena, map, *pat);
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
                                        self.resolve_assign(mod_tree, mod_id, arena, *lhs, *rhs, map, limit - 1u32);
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
                            if self.names_constant(mod_tree, mod_id, &iname).is_some() {
                                self.refuse_constant_binder(iname.as_str(), *isp);
                            }
                            let ilid = self.fresh_local();
                            self.bind_in_top_rib(iname, Resolution::Local(ilid), false);
                        }
                        Option::None => {}
                    }
                    self.resolve_binder_pat(mod_tree, mod_id, arena, *pat, map, limit - 1u32);
                    let mut seen: Vec<String> = Vec::new();
                    if let Option::Some(isp) = iter_name {
                        seen.push(self.span_text(*isp));
                    }
                    self.collect_binders(arena, map, *pat, &mut seen, 64u32);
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
                                let op = self.resolve_type_path(mod_tree, mod_id, &arm.op_path, Namespace::Value);
                                if let Resolution::Def(_, od) = op {
                                    let at = arm.op_path.span;
                                    let _ = map.arm_ops.insert((at.file.index(), at.lo, at.hi), od);
                                }
                                self.push_rib(RibKind::HandlerArm);
                                for p in 0usize..arm.params.len() {
                                    self.resolve_binder_pat(mod_tree, mod_id, arena, arm.params[p], map, limit - 1u32);
                                }
                                self.refuse_duplicate_binders(arena, map, &arm.params);
                                match &arm.body {
                                    ArmBody::Expr(be) => {
                                        self.resolve_expr(mod_tree, mod_id, arena, *be, map, limit - 1u32);
                                    }
                                    ArmBody::Assign { lhs, rhs, .. } => {
                                        self.resolve_assign(mod_tree, mod_id, arena, *lhs, *rhs, map, limit - 1u32);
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
                    let mut pats: Vec<PatId> = Vec::new();
                    for i in 0usize..binders.len() {
                        match &binders[i] {
                            QuantBinder::Bounded { pat, domain, .. } => {
                                self.resolve_expr(mod_tree, mod_id, arena, *domain, map, limit - 1u32);
                                self.resolve_binder_pat(mod_tree, mod_id, arena, *pat, map, limit - 1u32);
                                pats.push(*pat);
                            }
                            QuantBinder::Typed { pat, ty, .. } => {
                                self.resolve_type(mod_tree, mod_id, arena, *ty, map, limit - 1u32);
                                self.resolve_binder_pat(mod_tree, mod_id, arena, *pat, map, limit - 1u32);
                                pats.push(*pat);
                            }
                        }
                    }
                    self.refuse_duplicate_binders(arena, map, &pats);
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
                                    self.resolve_binder_pat(mod_tree, mod_id, arena, arm.params[p], map, limit - 1u32);
                                }
                                self.refuse_duplicate_binders(arena, map, &arm.params);
                                match &arm.body {
                                    ArmBody::Expr(be) => {
                                        self.resolve_expr(mod_tree, mod_id, arena, *be, map, limit - 1u32);
                                    }
                                    ArmBody::Assign { lhs, rhs, .. } => {
                                        self.resolve_assign(mod_tree, mod_id, arena, *lhs, *rhs, map, limit - 1u32);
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
            self.resolve_binder_pat(mod_tree, mod_id, arena, params.params[i].pat, map, limit - 1u32);
        }
        let mut pats: Vec<PatId> = Vec::new();
        for i in 0usize..params.params.len() {
            pats.push(params.params[i].pat);
        }
        self.refuse_duplicate_binders(arena, map, &pats);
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
                let mut seen: Vec<String> = Vec::new();
                for i in 0usize..parts.len() {
                    self.note_binder(parts[i].name, &mut seen);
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
        if f.params.self_param.is_some() {
            if let Option::Some(body) = f.body {
                // `self` is the first local the parameters take.
                let _ = map.self_locals.insert(body, LocalId(self.next_local));
            }
        }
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
                    self.resolve_attr_id(mod_tree, mod_id, arena, it.meta.attrs.at(a), item_site(it), map);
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
                        self.note_fields(&s.body);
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
                        let mut seen: Vec<String> = Vec::new();
                        for vi in 0usize..en.variants.len() {
                            let (vn, vsp) = self.decl_ident_text(en.variants[vi].name);
                            self.note_member(&vn, vsp, &mut seen);
                            self.note_fields(&en.variants[vi].body);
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
                            let is_ghost = it.mods.ghost_span.is_some() || tr.members[i].mods.ghost_span.is_some();
                            let site = match &tr.members[i].kind {
                                TraitMemberKind::Fn(f) => attr_site(SiteKind::Fn, true, is_ghost, f.body.is_some()),
                                TraitMemberKind::Law(_) => attr_site(SiteKind::Law, true, is_ghost, true),
                                _ => attr_site(SiteKind::Other, true, is_ghost, false),
                            };
                            self.resolve_member_attrs(mod_tree, mod_id, arena, tr.members[i].meta.attrs, site, map);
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
                            let is_ghost = it.mods.ghost_span.is_some() || im.members[i].mods.ghost_span.is_some();
                            let site = match &im.members[i].kind {
                                ImplMemberKind::Fn(f) => attr_site(SiteKind::Fn, true, is_ghost, f.body.is_some()),
                                ImplMemberKind::Law(_) => attr_site(SiteKind::Law, true, is_ghost, true),
                                _ => attr_site(SiteKind::Other, true, is_ghost, false),
                            };
                            self.resolve_member_attrs(mod_tree, mod_id, arena, im.members[i].meta.attrs, site, map);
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
                                ImplMemberKind::AssocTyDef { name, ty } => {
                                    let (an, asp) = self.decl_ident_text(*name);
                                    if is_primitive_name(an.as_str()) {
                                        self.refuse_primitive_name(an.as_str(), asp);
                                    }
                                    self.resolve_type(mod_tree, mod_id, arena, *ty, map, limit - 1u32);
                                }
                                ImplMemberKind::AssocConstDef { name, ty, value } => {
                                    // Primitive constants (`u8::MAX`, ..) stay compiler built-ins.
                                    let prim_owner = match map.type_res.get(&im.self_ty) {
                                        Option::Some(Resolution::Def(DefKind::PrimType, _)) => true,
                                        Option::Some(Resolution::PrimTy(_)) => true,
                                        _ => false,
                                    };
                                    let (cn, csp) = self.decl_ident_text(*name);
                                    match self.current_self_def {
                                        Option::Some(sd) => if !prim_owner && !cn.is_empty() {
                                            let cd = self.fresh_def();
                                            map.defs.push(DefInfo {
                                                id: cd,
                                                kind: DefKind::AssocConst,
                                                def_mod: mod_id,
                                                name: cn.clone(),
                                                vis: self.lower_vis(&im.members[i].mods.vis, mod_id),
                                                open_scope: OpenScope::Closed,
                                                is_ghost: im.members[i].mods.ghost_span.is_some(),
                                                is_linear: false,
                                                span: csp,
                                                expander_adds: Vec::new(),
                                                lang_key: Option::None,
                                            });
                                            // An inherent member wins over a trait-impl one.
                                            if im.trait_ty.is_none() || self.assoc.lookup_member(sd, &cn).is_none() {
                                                self.assoc.insert_member(sd, cn, DefKind::AssocConst, cd);
                                            }
                                        },
                                        Option::None => {}
                                    }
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
                            let site = match &ef.members[i].kind {
                                EffectMemberKind::GhostFn { func, .. } =>
                                    attr_site(SiteKind::Fn, true, true, func.body.is_some()),
                                EffectMemberKind::Op(_) => attr_site(SiteKind::Other, true, false, false),
                            };
                            self.resolve_member_attrs(mod_tree, mod_id, arena, ef.members[i].meta.attrs, site, map);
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
                                    let soft = self.soft_names.len();
                                    if let Option::Some(RetTypeAst::Named(parts, _)) = &op.ret {
                                        for k in 0usize..parts.len() {
                                            let rname = self.span_text(parts[k].name);
                                            self.soft_names.push(rname);
                                        }
                                    }
                                    self.resolve_clauses(mod_tree, mod_id, arena, op.clauses, false, false, map, limit - 1u32);
                                    self.soft_names.truncate(soft);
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
                                    if self.resolve_type_path(mod_tree, mod_id, tp, Namespace::Type) == Resolution::Err {
                                        self.check_unknown_effect(mod_tree, mod_id, tp);
                                    }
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
                        if self.resolve_type_path(mod_tree, mod_id, &ct.callee, Namespace::Value) == Resolution::Err
                            && self.is_unknown_root(mod_tree, mod_id, &ct.callee)
                        {
                            self.report_unknown_value(&ct.callee, it.span);
                        }
                        for i in 0usize..ct.args.len() {
                            self.resolve_expr(mod_tree, mod_id, arena, ct.args[i], map, limit - 1u32);
                        }
                    }
                    ItemKind::Mod(_) | ItemKind::Use(_) | ItemKind::Splice(_) | ItemKind::Error => {}
                }
            }
        }
    }

    /// The path `segs`, written in module `mod_id` of the tree `resolve_crate` last built, resolved
    /// exactly as `resolve_crate` resolves a written path: for consumers that hold names, not syntax.
    pub fn resolve_written(
        &mut self,
        mod_tree: &ModTree,
        mod_id: ModId,
        segs: &Vec<String>,
        ns: Namespace,
    ) -> Resolution with Alloc + div {
        let file = FileId::from_raw(0xffff_ff00u32);
        let mut text = String::new();
        let mut out: Vec<crate::parse::GenericPathSeg> = Vec::with_capacity(segs.len());
        let mut at: u32 = 0u32;
        for i in 0usize..segs.len() {
            if i > 0usize {
                text.push_str("::");
                at = at.wrapping_add(2u32);
            }
            let lo = at;
            for _ in 0usize..segs[i].as_str().len() {
                at = at.wrapping_add(1u32);
            }
            text.push_str(segs[i].as_str());
            let span = Span { file, lo, hi: at };
            let s = segs[i].as_str();
            let kind = if s == "crate" {
                PathSegKind::Crate(span)
            } else if s == "self" {
                PathSegKind::SelfLower(span)
            } else if s == "Self" {
                PathSegKind::SelfUpper(span)
            } else if s == "super" {
                PathSegKind::Super(span)
            } else {
                PathSegKind::Ident(span)
            };
            out.push(crate::parse::GenericPathSeg { kind, args: Option::None, span });
        }
        self.register_source(file, text);
        let tp = TypePathAst { segs: out, span: Span::DUMMY };
        handle {
            self.resolve_type_path(mod_tree, mod_id, &tp, ns)
        } with {
            Diag::report(_d) => { resume }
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
        self.deferred_members.clear();
        self.mod_imports.clear();
        self.open_mods.clear();
        self.glob_sources.clear();
        self.stub_mods.clear();
        self.has_expansions = false;
        self.irrefutable = false;
        self.in_tactic_args = false;
        self.soft_names.clear();
        self.variant_names.clear();
        self.alias_targets.clear();
        self.in_ghost_code = false;
        self.lemma_callee = Option::None;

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
            static_refs: HashMap::new(),
            pat_res: HashMap::new(),
            attr_res: HashMap::new(),
            clause_by_res: HashMap::new(),
            prelude_shadows: Vec::new(),
            lang_items: HashMap::new(),
            shorthand_res: HashMap::new(),
            arm_ops: HashMap::new(),
            bound_res: HashMap::new(),
            late_fn_res: HashMap::new(),
            unknown_roots: HashMap::new(),
            generic_heads: HashMap::new(),
            external_fns: HashMap::new(),
            label_targets: HashMap::new(),
            shadowing_items: HashMap::new(),
            self_locals: HashMap::new(),
        };

        // What the parser refused: an attribute or `cfg` that would be silently ignored.
        for i in 0usize..arena.meta_errors.len() {
            let e = &arena.meta_errors[i];
            emit_resolve_error_at(e.code.as_str(), e.msg.as_str(), e.span);
        }

        // Pass 1: Build the module tree.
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
        // The tree is complete here; the copy stays readable while `map` is written.
        let mod_tree = map.mod_tree.clone();
        let mod_count = self.mod_scopes.len();
        for midx in 0usize..mod_count {
            let mod_id = self.mod_scopes[midx].mod_id;
            let mut inner_copy: Vec<AttrId> = Vec::with_capacity(self.mod_scopes[midx].inner_attrs.len());
            for a in 0usize..self.mod_scopes[midx].inner_attrs.len() {
                inner_copy.push(self.mod_scopes[midx].inner_attrs[a]);
            }
            for a in 0usize..inner_copy.len() {
                let site = attr_site(SiteKind::Inner, false, false, false);
                self.resolve_attr_id(&mod_tree, mod_id, arena, inner_copy[a], site, &mut map);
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
                self.resolve_item_body(&mod_tree, mod_id, arena, items_copy[j], &mut map, arena.depth_bound());
            }
        }

        // Pass 6: retry associated paths that named a member of a later `impl`.
        let deferred_count = self.deferred_members.len();
        for di in 0usize..deferred_count {
            let (eid, mod_id, self_def) = self.deferred_members[di];
            self.current_self_def = self_def;
            if let Option::Some(e) = arena.exprs.get(eid) {
                if let ExprKind::Path(tp) = &e.kind {
                    let res = self.resolve_type_path(&map.mod_tree, mod_id, tp, Namespace::Value);
                    match res {
                        Resolution::Def(DefKind::AssocConst | DefKind::Const, _) => { let _ = map.expr_res.insert(eid, res); }
                        Resolution::Err => {}
                        _ => { let _ = map.late_fn_res.insert(eid, res); }
                    }
                }
            }
        }
        self.current_self_def = Option::None;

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
