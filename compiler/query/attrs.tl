//! Stable, versioned read-only view of resolved item and module attributes (`compiler/query/attrs.tl`).
//!
//! Exposes every resolved outer (`#[..]`) and inner (`#![..]`) attribute across items and modules:
//! - The closed set of 11 built-in attributes (`BuiltinAttrKind`: `prim`, `kernel`, `ext_op`,
//!   `lang`, `ffi`, `syscall`, `dict`, `tactic`, `attribute`, `cfg`, `target`) plus `AddsMask`
//!   capabilities on `#[attribute(name, adds(..))]`.
//! - Indexed trust & policy projections:
//!   - `LangKeyBinding`: closed `#[lang("..")]` key list powering the `tools/policy` key-count ratchet.
//!   - `ExtOpAttrInfo`: `#[ext_op(def)]` bindings (`OpKey`, ghost `def` target) powering root discovery.
//!   - `ExternAttrInfo`: `#[ffi]` and `#[syscall]` contracts powering `tlc show --trust`.
//!   - `KernelBindingInfo`: `#[kernel("..")]` bindings powering `tlc show --trust` and root discovery.
//!   - Generic `has_library_attr` / `items_with_library_attr` / `mod_library_attr_mods`: query any
//!     library `#[attribute(..)]` (`#[simp]`, `#[ext]`, `#[elim]`, `#[rule]`, `#![auto]`, `#[allow]`,
//!     `#[warn]`, `#[deny]`, `#[oracle]`, `#[run]`, userland attributes) by resolved `ItemId` with
//!     zero compiler-magic library variants.
//!   - `tactic_items` / `is_tactic`: powers the `#[tactic]` trapping-arithmetic lint.
//!   - `dict_items` / `is_dict`: tracks polymorphic dictionary-passing `#[dict]` items.

use crate::hir::{HirView, ItemId, QueryModId, StabilityTier, ViewVersion};
use compiler::front::hir::{
    AddsMask, BuiltinAttrKind, HirArena, HirAttrKind, HirExprKind, HirItemKind,
};
use compiler::front::resolve::BUILTIN_ATTR_COUNT;
use door::types::{Digest, SourceSpan};
use ir::dialect::OpKey;
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u8, u16, u32, u64, usize};
use lang::option::Option;
use lang::reflect::{AttrErr, Attribute, DeclInfo, FnDecl, PathKind};
use lang::result::Result;
use lang::seq::Seq;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::hashmap::HashMap;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::effect::Steps;
use tactics_api::attrs::simp;
use term::merkle::hash_name;
use term::names::{Name, NameComponent};

// ---- Stable Schema Version --------------------------------------------------------------------------

/// Current stable schema version of `AttrView` (`1.0`).
pub const ATTR_VIEW_VERSION: ViewVersion = ViewVersion { major: 1u16, minor: 0u16 };

// ---- Userland Lint & Metric Attributes --------------------------------------------------------------

/// Canonical capability row permitted on userland `#[lint]` and `#[metric]` entry points.
pub effect LintRow = Steps + Alloc + div + trap;

/// Marks a userland lint entry point `#[lint] pub fn(q: &Queries[, item: ItemId]) -> Vec<Diag>`.
///
/// The attribute checker validates that `#[lint]` decorates an executable `fn`; the worker
/// driver's generated static call site typechecks the full `(q: &Queries[, item: ItemId]) ->
/// Vec<Diag> with LintRow` signature naturally without matching library names as strings.
#[attribute(lint)]
pub struct Lint;

impl Copy for Lint {
    open(pub) fn copy(&self) -> (r: Lint)
        ensures r == *self
    {
        Lint
    }
}

impl Clone for Lint {
    open(pub) fn clone(&self) -> (c: Lint)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for Lint {
    open(pub) fn eq(&self, _other: &Lint) -> (b: bool)
        ensures b
    {
        true
    }
    law eq_spec(a, b) by crush([Lint::eq]);
}

impl Attribute for Lint {
    type On = FnDecl;

    /// Validates that `#[lint]` is attached to a non-ghost executable `fn` item.
    fn check(&self, d: &FnDecl) -> Result<(), AttrErr> with div + trap {
        if d.info().path().kind() != PathKind::Fn || d.info().is_ghost() {
            return Result::Err(AttrErr::at_path(
                d.info().path(),
                "`#[lint]` may only be attached to an executable `fn` item",
            ));
        }
        Result::Ok(())
    }
}

/// Marks a userland metric entry point `#[metric] pub fn(q: &Queries) -> u64` whose count is
/// capped by `[ratchets]` in `tl.toml`.
#[attribute(metric)]
pub struct Metric;

impl Copy for Metric {
    open(pub) fn copy(&self) -> (r: Metric)
        ensures r == *self
    {
        Metric
    }
}

impl Clone for Metric {
    open(pub) fn clone(&self) -> (c: Metric)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for Metric {
    open(pub) fn eq(&self, _other: &Metric) -> (b: bool)
        ensures b
    {
        true
    }
    law eq_spec(a, b) by crush([Metric::eq]);
}

impl Attribute for Metric {
    type On = FnDecl;

    /// Validates that `#[metric]` is attached to a non-ghost executable `fn` item.
    fn check(&self, d: &FnDecl) -> Result<(), AttrErr> with div + trap {
        if d.info().path().kind() != PathKind::Fn || d.info().is_ghost() {
            return Result::Err(AttrErr::at_path(
                d.info().path(),
                "`#[metric]` may only be attached to an executable `fn` item",
            ));
        }
        Result::Ok(())
    }
}

/// Marks a diagnostic-level override `#[allow(lint_name)]` (prelude attr).
#[attribute(allow)]
pub struct Allow;

impl Attribute for Allow {
    type On = DeclInfo;
    effect E = div + trap;
    fn check(&self, _d: &DeclInfo) -> Result<(), AttrErr> with div + trap { Result::Ok(()) }
}

/// Marks a diagnostic-level override `#[warn(lint_name)]` (prelude attr).
#[attribute(warn)]
pub struct Warn;

impl Attribute for Warn {
    type On = DeclInfo;
    effect E = div + trap;
    fn check(&self, _d: &DeclInfo) -> Result<(), AttrErr> with div + trap { Result::Ok(()) }
}

/// Marks a diagnostic-level override `#[deny(lint_name)]` (prelude attr).
#[attribute(deny)]
pub struct Deny;

impl Attribute for Deny {
    type On = DeclInfo;
    effect E = div + trap;
    fn check(&self, _d: &DeclInfo) -> Result<(), AttrErr> with div + trap { Result::Ok(()) }
}

// ---- Resolved Attribute Entries & Indexed Projections -----------------------------------------------

/// Resolved semantic kind of an outer or inner attribute.
///
/// Strictly partitions into the closed 11 built-ins (`Builtin`) and generic library attributes
/// (`Library`) resolved by `ItemId` — zero compiler-magic variants for `tactics_api` or other libraries.
pub enum ResolvedAttrKind {
    /// One of the 11 built-in attributes (`prim`, `kernel`, `ext_op`, `lang`, `ffi`, `syscall`,
    /// `dict`, `tactic`, `attribute`, `cfg`, `target`) with optional string key and `adds(..)` mask.
    Builtin {
        kind: BuiltinAttrKind,
        key: Option<String>,
        adds: AddsMask,
    },
    /// Any library or userland `#[attribute(..)]` item resolved in the `Attr` namespace (including
    /// `tactics_api::{simp, ext, elim, rule, auto}`, `allow`/`warn`/`deny`, `oracle`/`run`, etc.).
    Library {
        attr_item: ItemId,
        attr_path: Name,
        arg_items: Vec<ItemId>,
        arg_mods: Vec<QueryModId>,
    },
}

impl Drop for ResolvedAttrKind {
    effect E = Alloc;

    fn drop(self) with Alloc {
        match self {
            ResolvedAttrKind::Builtin { kind: _, key, adds: _ } => {
                let _ = key;
            }
            ResolvedAttrKind::Library { attr_item: _, attr_path, arg_items, arg_mods } => {
                let _ = (attr_path, arg_items, arg_mods);
            }
        }
    }
}

/// One resolved outer (`#[..]`) or inner (`#![..]`) attribute attached to an item or module.
pub struct ResolvedAttr {
    /// Owning item (`Option::None` for crate/module inner attributes `#![..]`).
    pub owner_item: Option<ItemId>,
    /// Enclosing module handle (target module for inner `#![..]`).
    pub owner_mod: QueryModId,
    /// True for inner attributes (`#![..]`), false for outer attributes (`#[..]`).
    pub is_inner: bool,
    /// Resolved attribute kind and arguments.
    pub kind: ResolvedAttrKind,
    /// Source span of the attribute in source code.
    pub span: SourceSpan,
}

impl Drop for ResolvedAttr {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ResolvedAttr { owner_item: _, owner_mod: _, is_inner: _, kind, span: _ } = self;
        let _ = kind;
    }
}

impl ResolvedAttr {
    /// Extracts the `BuiltinAttrKind` if this is one of the 11 built-in attributes.
    pub open(pub) fn builtin_kind(&self) -> (k: Option<BuiltinAttrKind>)
        ensures k.is_some() <==> (match &self.kind {
            ResolvedAttrKind::Builtin { .. } => true,
            _ => false,
        })
    {
        match &self.kind {
            ResolvedAttrKind::Builtin { kind, .. } => Option::Some(kind.copy()),
            _ => Option::None,
        }
    }

    /// Extracts the resolved `attr_item: ItemId` if this is a library/userland `#[attribute(..)]`.
    pub open(pub) fn library_attr_item(&self) -> (id: Option<ItemId>)
        ensures id.is_some() <==> (match &self.kind {
            ResolvedAttrKind::Library { .. } => true,
            _ => false,
        })
    {
        match &self.kind {
            ResolvedAttrKind::Library { attr_item, .. } => Option::Some(*attr_item),
            _ => Option::None,
        }
    }

    /// Whether this attribute is `#[lang("..")]`.
    pub open(pub) fn is_lang_attr(&self) -> (is_lang: bool)
        ensures is_lang <==> (self.builtin_kind() == Option::Some(BuiltinAttrKind::Lang))
    {
        match self.builtin_kind() {
            Option::Some(BuiltinAttrKind::Lang) => true,
            _ => false,
        }
    }

    /// Borrows the string key of a `#[lang("key")]` attribute, if `self.is_lang_attr()`.
    pub fn lang_key(&self) -> (k: Option<&str>)
        ensures k.is_some() ==> self.is_lang_attr()
    {
        match &self.kind {
            ResolvedAttrKind::Builtin { kind: BuiltinAttrKind::Lang, key: Option::Some(s), .. } => {
                Option::Some(s.as_str())
            }
            _ => Option::None,
        }
    }
}

/// Indexed `#[lang("..")]` key binding (closed ratchet in `tools/policy`).
pub struct LangKeyBinding {
    /// Exact `#[lang("<key>")]` string key (only permitted in `lang` and `door`).
    pub key: String,
    /// Stable `ItemId` carrying this `#[lang]` attribute.
    pub item_id: ItemId,
    /// Canonical structured path of the bound item.
    pub path: Name,
    /// Defining crate name (`"lang"` or `"door"`).
    pub crate_name: String,
    /// Source span of the `#[lang("..")]` attribute.
    pub span: SourceSpan,
}

impl Drop for LangKeyBinding {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let LangKeyBinding { key, item_id: _, path, crate_name, span: _ } = self;
        let _ = (key, path, crate_name);
    }
}

/// Indexed `#[ext_op(def)]` binding.
pub struct ExtOpAttrInfo {
    /// Stable `ItemId` of the bodiless exec `fn` carrying `#[ext_op(def)]`.
    pub exec_item: ItemId,
    /// Stable `ItemId` of the total, `open(pub) ghost fn def` specifying the operation.
    pub ghost_def_item: ItemId,
    /// Content-addressed `OpKey` (`hash(def)`) carried in `CoreOp::Ext(op_key)`.
    pub op_key: OpKey,
    /// Canonical structured path of `def` (printed as `ext <def_path>(..)` in `show --core`).
    pub def_path: Name,
    /// Source span of the `#[ext_op(def)]` attribute.
    pub span: SourceSpan,
}

impl Drop for ExtOpAttrInfo {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ExtOpAttrInfo { exec_item: _, ghost_def_item: _, op_key: _, def_path, span: _ } = self;
        let _ = def_path;
    }
}

/// Indexed `#[ffi("..")]` or `#[syscall("..")]` extern contract binding.
pub struct ExternAttrInfo {
    /// Stable `ItemId` of the foreign or syscall `fn`.
    pub item_id: ItemId,
    /// True for `#[syscall("..")]` (pinned syscall contract); false for `#[ffi("..")]`.
    pub is_syscall: bool,
    /// External link or syscall symbol name.
    pub symbol: String,
    /// True for exported `#[ffi]` definitions with a body; false for imported bodiless declarations.
    pub is_exported: bool,
    /// Optional ghost answer function referenced by `satisfied_by = path`.
    pub satisfied_by: Option<ItemId>,
    /// Source span of the attribute.
    pub span: SourceSpan,
}

impl Drop for ExternAttrInfo {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ExternAttrInfo {
            item_id: _,
            is_syscall: _,
            symbol,
            is_exported: _,
            satisfied_by: _,
            span: _,
        } = self;
        let _ = symbol;
    }
}

/// Indexed `#[kernel("..")]` binding to a Lean kernel constant.
pub struct KernelBindingInfo {
    /// Stable `ItemId` of the bound `ghost fn`, `law`, `ghost struct`, `ghost enum`, or `ghost trait`.
    pub item_id: ItemId,
    /// Exact Lean kernel constant name (for example `"List.length_append"`, `"Pcb.run_fun"`).
    pub kernel_symbol: String,
    /// True when the item carries a checked Tactile body (`ghost struct`/`enum`/`trait`).
    pub has_checked_body: bool,
    /// Source span of the `#[kernel("..")]` attribute.
    pub span: SourceSpan,
}

impl Drop for KernelBindingInfo {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let KernelBindingInfo { item_id: _, kernel_symbol, has_checked_body: _, span: _ } = self;
        let _ = kernel_symbol;
    }
}

// ---- Ghost Invariants for Attribute Consistency -----------------------------------------------------

/// Ghost predicate: all `#[lang("..")]` keys in `bindings` are unique across the workspace.
pub open(pub) ghost fn lang_keys_unique_spec(bindings: Seq<LangKeyBinding>) -> Prop {
    forall i: Nat, j: Nat {
        (i < bindings.len()
            && j < bindings.len()
            && bindings.index_at(i).key.view() == bindings.index_at(j).key.view())
            ==> (i == j)
    }
}

/// Ghost predicate: every `#[lang("..")]` binding lives in either `"lang"` or `"door"`.
pub open(pub) ghost fn lang_keys_crate_restricted_spec(bindings: Seq<LangKeyBinding>) -> Prop {
    forall i: Nat {
        i < bindings.len() ==> (
            bindings.index_at(i).crate_name.view() == "lang".view()
                || bindings.index_at(i).crate_name.view() == "door".view()
        )
    }
}

// ---- `AttrView` (Stable, Versioned Read-Only Attribute Facade) --------------------------------------

/// Stable, versioned read-only view of all resolved item and module attributes.
pub struct AttrView {
    version: ViewVersion,
    attrs: Vec<ResolvedAttr>,
    lang_keys: Vec<LangKeyBinding>,
    ext_ops: Vec<ExtOpAttrInfo>,
    extern_attrs: Vec<ExternAttrInfo>,
    kernel_bindings: Vec<KernelBindingInfo>,
    tactic_items: Vec<ItemId>,
    dict_items: Vec<ItemId>,
}

impl Drop for AttrView {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let AttrView {
            version: _,
            attrs,
            lang_keys,
            ext_ops,
            extern_attrs,
            kernel_bindings,
            tactic_items,
            dict_items,
        } = self;
        let _ = (
            attrs,
            lang_keys,
            ext_ops,
            extern_attrs,
            kernel_bindings,
            tactic_items,
            dict_items,
        );
    }
}

impl AttrView {
    /// Stability tier of `AttrView` (always `StabilityTier::StableVersioned`).
    pub fn stability_tier(&self) -> (tier: StabilityTier)
        ensures tier.is_stable() && tier.version() == self.version()
    {
        StabilityTier::StableVersioned { version: self.version }
    }

    /// Schema version of this `AttrView` instance (currently `ATTR_VIEW_VERSION`).
    pub fn version(&self) -> (v: ViewVersion)
        ensures true
    {
        self.version
    }

    /// Total number of resolved attributes across all items and modules.
    pub fn total_attr_count(&self) -> (n: usize)
        ensures (n as Nat) == self.all_attrs().view().len()
    {
        self.attrs.len()
    }

    /// Read-only slice of every resolved attribute in deterministic declaration order.
    pub fn all_attrs(&self) -> (xs: &[ResolvedAttr])
        ensures true
    {
        self.attrs.as_slice()
    }

    /// Collects all resolved attributes attached directly to item `id`.
    pub fn attrs_on_item(&self, id: ItemId) -> (xs: Vec<&ResolvedAttr>) with Alloc
        ensures xs.len() <= self.total_attr_count()
    {
        let mut out: Vec<&ResolvedAttr> = Vec::new();
        let mut i: usize = 0usize;
        while i < self.attrs.len()
            invariant i <= self.attrs.len() && out.len() <= i
            decreases self.attrs.len() - i
        {
            if self.attrs[i].owner_item == Option::Some(id) {
                out.push(&self.attrs[i]);
            }
            i += 1usize;
        }
        out
    }

    /// Collects all inner `#![..]` attributes attached directly to module `mod_id`.
    pub fn attrs_on_mod(&self, mod_id: QueryModId) -> (xs: Vec<&ResolvedAttr>) with Alloc
        ensures xs.len() <= self.total_attr_count()
    {
        let mut out: Vec<&ResolvedAttr> = Vec::new();
        let mut i: usize = 0usize;
        while i < self.attrs.len()
            invariant i <= self.attrs.len() && out.len() <= i
            decreases self.attrs.len() - i
        {
            if self.attrs[i].is_inner && self.attrs[i].owner_mod == mod_id {
                out.push(&self.attrs[i]);
            }
            i += 1usize;
        }
        out
    }

    /// Whether item `id` carries built-in attribute `kind`.
    pub fn has_builtin_attr(&self, id: ItemId, kind: BuiltinAttrKind) -> (present: bool)
        ensures true
    {
        let mut i: usize = 0usize;
        while i < self.attrs.len()
            invariant i <= self.attrs.len()
            decreases self.attrs.len() - i
        {
            if self.attrs[i].owner_item == Option::Some(id)
                && self.attrs[i].builtin_kind() == Option::Some(kind)
            {
                return true;
            }
            i += 1usize;
        }
        false
    }

    /// Whether item `id` carries library attribute defined by resolved `attr_item: ItemId`.
    pub fn has_library_attr(&self, id: ItemId, attr_item: ItemId) -> (present: bool)
        ensures true
    {
        let mut i: usize = 0usize;
        while i < self.attrs.len()
            invariant i <= self.attrs.len()
            decreases self.attrs.len() - i
        {
            if self.attrs[i].owner_item == Option::Some(id)
                && self.attrs[i].library_attr_item() == Option::Some(attr_item)
            {
                return true;
            }
            i += 1usize;
        }
        false
    }

    /// Collects every item carrying library attribute `attr_item` (generic replacement for
    /// library-specific `rule_laws` / `simp` / `ext` / `elim` projections).
    pub fn items_with_library_attr(&self, attr_item: ItemId) -> (items: Vec<ItemId>) with Alloc
        ensures items.len() <= self.total_attr_count()
    {
        let mut out: Vec<ItemId> = Vec::new();
        let mut i: usize = 0usize;
        while i < self.attrs.len()
            invariant i <= self.attrs.len() && out.len() <= i
            decreases self.attrs.len() - i
        {
            if self.attrs[i].library_attr_item() == Option::Some(attr_item) {
                if let Option::Some(owner) = self.attrs[i].owner_item {
                    out.push(owner);
                }
            }
            i += 1usize;
        }
        out
    }

    /// Collects module arguments attached to inner library attribute `attr_item` on `mod_id`
    /// (generic replacement for `#![auto(..)]` magic queries).
    pub fn mod_library_attr_mods(&self, mod_id: QueryModId, attr_item: ItemId) -> (mods: Vec<QueryModId>) with Alloc
        ensures true
    {
        let mut out: Vec<QueryModId> = Vec::new();
        let mut i: usize = 0usize;
        while i < self.attrs.len()
            invariant i <= self.attrs.len()
            decreases self.attrs.len() - i
        {
            if self.attrs[i].is_inner && self.attrs[i].owner_mod == mod_id {
                if let ResolvedAttrKind::Library { attr_item: ai, arg_mods, .. } = &self.attrs[i].kind {
                    if *ai == attr_item {
                        let mut j: usize = 0usize;
                        while j < arg_mods.len()
                            invariant j <= arg_mods.len()
                            decreases arg_mods.len() - j
                        {
                            out.push(arg_mods[j]);
                            j += 1usize;
                        }
                    }
                }
            }
            i += 1usize;
        }
        out
    }

    /// Read-only slice of all `#[lang("..")]` bindings (powers the `tools/policy` key-count ratchet).
    pub fn lang_keys(&self) -> (ks: &[LangKeyBinding])
        ensures true
    {
        self.lang_keys.as_slice()
    }

    /// Count of `#[lang("..")]` items registered in this view.
    pub fn lang_key_count(&self) -> (n: usize)
        ensures (n as Nat) == self.lang_keys().view().len()
    {
        self.lang_keys.len()
    }

    /// Looks up the item bound to `#[lang("<key>")]`, if present.
    pub fn item_for_lang_key(&self, key: &str) -> (id: Option<ItemId>)
        ensures true
    {
        let mut i: usize = 0usize;
        while i < self.lang_keys.len()
            invariant i <= self.lang_keys.len()
            decreases self.lang_keys.len() - i
        {
            if self.lang_keys[i].key.as_str() == key {
                return Option::Some(self.lang_keys[i].item_id);
            }
            i += 1usize;
        }
        Option::None
    }

    /// Read-only slice of all `#[ext_op(def)]` bindings.
    pub fn ext_ops(&self) -> (es: &[ExtOpAttrInfo])
        ensures true
    {
        self.ext_ops.as_slice()
    }

    /// Read-only slice of all `#[ffi]` and `#[syscall]` bindings (for `tlc show --trust`).
    pub fn extern_attrs(&self) -> (es: &[ExternAttrInfo])
        ensures true
    {
        self.extern_attrs.as_slice()
    }

    /// Read-only slice of all `#[kernel("..")]` bindings (for `tlc show --trust` and roots).
    pub fn kernel_bindings(&self) -> (ks: &[KernelBindingInfo])
        ensures true
    {
        self.kernel_bindings.as_slice()
    }

    /// Read-only slice of all `#[tactic]` function items in this crate.
    pub fn tactic_items(&self) -> (ts: &[ItemId])
        ensures true
    {
        self.tactic_items.as_slice()
    }

    /// Whether item `id` carries `#[tactic]`.
    pub fn is_tactic(&self, id: ItemId) -> (yes: bool)
        ensures true
    {
        let mut i: usize = 0usize;
        while i < self.tactic_items.len()
            invariant i <= self.tactic_items.len()
            decreases self.tactic_items.len() - i
        {
            if self.tactic_items[i] == id {
                return true;
            }
            i += 1usize;
        }
        false
    }

    /// Read-only slice of all `#[dict]` polymorphic dictionary-passing items.
    pub fn dict_items(&self) -> (ds: &[ItemId])
        ensures true
    {
        self.dict_items.as_slice()
    }

    /// Whether item `id` carries `#[dict]`.
    pub fn is_dict(&self, id: ItemId) -> (yes: bool)
        ensures true
    {
        let mut i: usize = 0usize;
        while i < self.dict_items.len()
            invariant i <= self.dict_items.len()
            decreases self.dict_items.len() - i
        {
            if self.dict_items[i] == id {
                return true;
            }
            i += 1usize;
        }
        false
    }

    /// Builds a stable read-only `AttrView` from `hir_view` and the resolved `HirArena`.
    pub fn from_hir(hir_view: &HirView, arena: &HirArena) -> (view: AttrView) with Alloc + Steps
        requires hir_view.item_count() == arena.item_count()
        ensures view.stability_tier().is_stable()
        ensures view.version() == ATTR_VIEW_VERSION
        ensures lang_keys_unique_spec(view.lang_keys().view())
        ensures lang_keys_crate_restricted_spec(view.lang_keys().view())
    {
        let mut attrs: Vec<ResolvedAttr> = Vec::new();
        let mut lang_keys: Vec<LangKeyBinding> = Vec::new();
        let mut ext_ops: Vec<ExtOpAttrInfo> = Vec::new();
        let mut extern_attrs: Vec<ExternAttrInfo> = Vec::new();
        let mut kernel_bindings: Vec<KernelBindingInfo> = Vec::new();
        let mut tactic_items: Vec<ItemId> = Vec::new();
        let mut dict_items: Vec<ItemId> = Vec::new();

        let is_lang_crate = arena.crate_name.as_str() == "lang"
            || arena.crate_name.as_str() == "door";

        // Index items by leaf name hash to resolve `#[ext_op(def)]` targets in O(1).
        let mut item_by_leaf: HashMap<Digest, ItemId> = HashMap::with_capacity(arena.items.len());
        let mut idx_i: usize = 0usize;
        while idx_i < arena.items.len()
            invariant idx_i <= arena.items.len()
            decreases arena.items.len() - idx_i
        {
            let hir_it = &arena.items[idx_i];
            if let Option::Some(stable_id) = hir_view.item_by_hir_id(hir_it.id) {
                let leaf_d = hash_name(&hir_it.name);
                if !item_by_leaf.contains_key(&leaf_d) {
                    item_by_leaf.insert(leaf_d, stable_id);
                }
            }
            idx_i += 1usize;
        }

        let mut i: usize = 0usize;
        while i < arena.items.len()
            invariant i <= arena.items.len()
            invariant lang_keys_unique_spec(lang_keys.view())
            invariant lang_keys_crate_restricted_spec(lang_keys.view())
            decreases arena.items.len() - i
        {
            Steps::tick(1u64);
            let hir_it = &arena.items[i];
            let item_id = match hir_view.item_by_hir_id(hir_it.id) {
                Option::Some(sid) => sid,
                Option::None => ItemId::from_raw(hir_it.id.index()),
            };
            let item_path = match hir_view.item(item_id) {
                Option::Some(iv) => iv.path.clone(),
                Option::None => hir_it.name.clone(),
            };
            let enclosing_mod = QueryModId::from_raw(hir_it.parent_mod.index());
            let mut added_tactic = false;
            let mut added_dict = false;

            let mut ai: usize = 0usize;
            while ai < hir_it.attrs.len()
                invariant ai <= hir_it.attrs.len()
                invariant lang_keys_unique_spec(lang_keys.view())
                invariant lang_keys_crate_restricted_spec(lang_keys.view())
                decreases hir_it.attrs.len() - ai
            {
                let aid = hir_it.attrs[ai].index() as usize;
                if aid < arena.attrs.len() {
                    let ha = &arena.attrs[aid];
                    let (owner_item, owner_mod): (Option<ItemId>, QueryModId) = if ha.is_inner {
                        let target_mod = match &hir_it.kind {
                            HirItemKind::Mod { mod_id, .. } => QueryModId::from_raw(mod_id.index()),
                            _ => enclosing_mod,
                        };
                        (Option::None, target_mod)
                    } else {
                        (Option::Some(item_id), enclosing_mod)
                    };

                    match &ha.kind {
                        HirAttrKind::Builtin { kind, key, adds } => {
                            let key_copy = match key {
                                Option::Some(s) => Option::Some(s.clone()),
                                Option::None => Option::None,
                            };
                            attrs.push(ResolvedAttr {
                                owner_item,
                                owner_mod,
                                is_inner: ha.is_inner,
                                kind: ResolvedAttrKind::Builtin {
                                    kind: *kind,
                                    key: key_copy,
                                    adds: *adds,
                                },
                                span: ha.span.copy(),
                            });

                            match *kind {
                                BuiltinAttrKind::Lang => {
                                    if is_lang_crate {
                                        if let Option::Some(k) = key {
                                            if !lang_key_exists(lang_keys.as_slice(), k.as_str()) {
                                                lang_keys.push(LangKeyBinding {
                                                    key: k.clone(),
                                                    item_id,
                                                    path: item_path.clone(),
                                                    crate_name: arena.crate_name.clone(),
                                                    span: ha.span.copy(),
                                                });
                                            }
                                        }
                                    }
                                }
                                BuiltinAttrKind::ExtOp => {
                                    let (ghost_def_item, def_path) = match key {
                                        Option::Some(def_str) => {
                                            let parsed = parse_colon_path_name(def_str.as_str());
                                            let leaf_name = last_name_segment(&parsed);
                                            let leaf_d = hash_name(&leaf_name);
                                            match item_by_leaf.get(&leaf_d) {
                                                Option::Some(target_id) => {
                                                    let resolved_path = match hir_view.item(*target_id) {
                                                        Option::Some(tiv) => tiv.path.clone(),
                                                        Option::None => parsed,
                                                    };
                                                    (*target_id, resolved_path)
                                                }
                                                Option::None => (item_id, parsed),
                                            }
                                        }
                                        Option::None => (item_id, item_path.clone()),
                                    };
                                    let def_digest = hash_name(&def_path);
                                    let op_key = OpKey::from_raw(digest_u64_le(&def_digest));
                                    ext_ops.push(ExtOpAttrInfo {
                                        exec_item: item_id,
                                        ghost_def_item,
                                        op_key,
                                        def_path,
                                        span: ha.span.copy(),
                                    });
                                }
                                BuiltinAttrKind::Ffi | BuiltinAttrKind::Syscall => {
                                    let is_syscall = *kind == BuiltinAttrKind::Syscall;
                                    let symbol = match key {
                                        Option::Some(s) => s.clone(),
                                        Option::None => String::new(),
                                    };
                                    let is_exported = match &hir_it.kind {
                                        HirItemKind::Fn { body, .. } => body.is_some(),
                                        _ => false,
                                    };
                                    extern_attrs.push(ExternAttrInfo {
                                        item_id,
                                        is_syscall,
                                        symbol,
                                        is_exported,
                                        satisfied_by: Option::None,
                                        span: ha.span.copy(),
                                    });
                                }
                                BuiltinAttrKind::Kernel => {
                                    let kernel_symbol = match key {
                                        Option::Some(s) => s.clone(),
                                        Option::None => String::new(),
                                    };
                                    let has_checked_body = match &hir_it.kind {
                                        HirItemKind::Struct { .. }
                                        | HirItemKind::Enum { .. }
                                        | HirItemKind::Trait { .. } => true,
                                        HirItemKind::Fn { body, .. }
                                        | HirItemKind::Law { body, .. }
                                        | HirItemKind::Const { body, .. } => body.is_some(),
                                        _ => false,
                                    };
                                    kernel_bindings.push(KernelBindingInfo {
                                        item_id,
                                        kernel_symbol,
                                        has_checked_body,
                                        span: ha.span.copy(),
                                    });
                                }
                                BuiltinAttrKind::Tactic => {
                                    if !added_tactic {
                                        tactic_items.push(item_id);
                                        added_tactic = true;
                                    }
                                }
                                BuiltinAttrKind::Dict => {
                                    if !added_dict {
                                        dict_items.push(item_id);
                                        added_dict = true;
                                    }
                                }
                                _ => {}
                            }
                        }
                        HirAttrKind::Library { attr_item, args } => {
                            let resolved_attr_item = match hir_view.item_by_hir_id(*attr_item) {
                                Option::Some(sid) => sid,
                                Option::None => ItemId::from_raw(attr_item.index()),
                            };
                            let attr_path = match hir_view.item(resolved_attr_item) {
                                Option::Some(iv) => iv.path.clone(),
                                Option::None => match arena.get_item(*attr_item) {
                                    Option::Some(ai_item) => ai_item.name.clone(),
                                    Option::None => Name::anonymous(),
                                },
                            };
                            let mut arg_items: Vec<ItemId> = Vec::new();
                            let mut arg_mods: Vec<QueryModId> = Vec::new();
                            let mut gi: usize = 0usize;
                            while gi < args.len()
                                invariant gi <= args.len()
                                decreases args.len() - gi
                            {
                                if let Option::Some(arg_expr) = arena.get_expr(args[gi]) {
                                    if let HirExprKind::ItemRef { item: arg_hir_id, .. } =
                                        &arg_expr.kind
                                    {
                                        let arg_item_id =
                                            match hir_view.item_by_hir_id(*arg_hir_id) {
                                                Option::Some(sid) => sid,
                                                Option::None => ItemId::from_raw(arg_hir_id.index()),
                                            };
                                        arg_items.push(arg_item_id);
                                        if let Option::Some(arg_hir_item) =
                                            arena.get_item(*arg_hir_id)
                                        {
                                            if let HirItemKind::Mod { mod_id, .. } =
                                                &arg_hir_item.kind
                                            {
                                                arg_mods.push(QueryModId::from_raw(mod_id.index()));
                                            }
                                        }
                                    }
                                }
                                gi += 1usize;
                            }
                            attrs.push(ResolvedAttr {
                                owner_item,
                                owner_mod,
                                is_inner: ha.is_inner,
                                kind: ResolvedAttrKind::Library {
                                    attr_item: resolved_attr_item,
                                    attr_path,
                                    arg_items,
                                    arg_mods,
                                },
                                span: ha.span.copy(),
                            });
                        }
                    }
                }
                ai += 1usize;
            }
            i += 1usize;
        }

        AttrView {
            version: ATTR_VIEW_VERSION,
            attrs,
            lang_keys,
            ext_ops,
            extern_attrs,
            kernel_bindings,
            tactic_items,
            dict_items,
        }
    }
}

// ---- Private Helpers for `AttrView::from_hir` -------------------------------------------------------

/// Checks whether `key` already appears in `bindings`.
fn lang_key_exists(bindings: &[LangKeyBinding], key: &str) -> (found: bool)
    ensures found <==> exists i: Nat {
        i < bindings.view().len() && bindings.view().index_at(i).key.view() == key.view()
    }
{
    let mut i: usize = 0usize;
    while i < bindings.len()
        invariant i <= bindings.len()
        invariant forall k: Nat {
            k < (i as Nat) ==> bindings.view().index_at(k).key.view() != key.view()
        }
        decreases bindings.len() - i
    {
        if bindings[i].key.as_str() == key {
            return true;
        }
        i += 1usize;
    }
    false
}

/// Reads the first 8 little-endian bytes of a BLAKE3 `Digest` as `u64` (matching `elab::resolve_ops`).
fn digest_u64_le(d: &Digest) -> u64 {
    let bs = d.as_bytes();
    (bs[0usize] as u64)
        | ((bs[1usize] as u64) << 8u32)
        | ((bs[2usize] as u64) << 16u32)
        | ((bs[3usize] as u64) << 24u32)
        | ((bs[4usize] as u64) << 32u32)
        | ((bs[5usize] as u64) << 40u32)
        | ((bs[6usize] as u64) << 48u32)
        | ((bs[7usize] as u64) << 56u32)
}

/// Splits a `"::"`-separated path string into a structured `Name`.
fn parse_colon_path_name(s: &str) -> (n: Name) with Alloc {
    let bytes = s.as_bytes();
    let mut out = Name::anonymous();
    let mut seg_start: usize = 0usize;
    let mut i: usize = 0usize;
    while i < bytes.len()
        invariant i <= bytes.len() && seg_start <= i
        decreases bytes.len() - i
    {
        if i + 1usize < bytes.len() && bytes[i] == b':' && bytes[i + 1usize] == b':' {
            if i > seg_start && s.is_char_boundary(seg_start) && s.is_char_boundary(i) {
                out.push_str(s.sub_slice(seg_start, i));
            }
            i += 2usize;
            seg_start = i;
        } else {
            i += 1usize;
        }
    }
    if bytes.len() > seg_start
        && s.is_char_boundary(seg_start)
        && s.is_char_boundary(bytes.len())
    {
        out.push_str(s.sub_slice(seg_start, bytes.len()));
    }
    out
}

/// Returns a 1-component `Name` holding the final segment of `n` (or `Name::anonymous()` if empty).
fn last_name_segment(n: &Name) -> (leaf: Name) with Alloc {
    let cs = n.components();
    if cs.len() == 0usize {
        return Name::anonymous();
    }
    let mut out = Name::anonymous();
    match &cs[cs.len() - 1usize] {
        NameComponent::Str(s) => out.push_str(s.as_str()),
        NameComponent::Num(v) => out.push_num(*v),
    }
    out
}

// ---- Structural Laws --------------------------------------------------------------------------------

/// `AttrView` always advertises the stable, versioned tier.
#[simp]
pub law attr_view_is_stable(v: &AttrView)
    ensures v.stability_tier().is_stable()
    by crush([AttrView::stability_tier::ensures(v)]);

/// The built-in attribute vocabulary is closed at exactly 11 entries.
#[simp]
pub law builtin_attr_vocab_is_eleven()
    ensures BUILTIN_ATTR_COUNT == 11usize
    by crush;

/// A `ResolvedAttr` resolved as `Library` is never a built-in `#[lang]` attribute.
pub law library_attr_disjoint_from_lang(a: &ResolvedAttr)
    requires a.library_attr_item().is_some()
    ensures !a.is_lang_attr()
    by crush([ResolvedAttr::library_attr_item, ResolvedAttr::is_lang_attr, ResolvedAttr::builtin_kind]);
