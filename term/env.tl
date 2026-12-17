//! Kernel environment `Env` indexing constants, attributes, and opted-in rule sets by `Digest` (`term/env.tl`).
//!
//! Single canonical home of `Env`, re-exported by `door`.
//! Provides O(1) digest-indexed lookup of:
//! - kernel constants by structured `Name` BLAKE3 digest or canonical `DeclHash` (`term/merkle`),
//!   respecting visibility scope (`Closed` interface-only vs `Open` unfoldable vs `BasePinned`),
//!   and enforcing the strict `{propext, Quot.sound}` structured-name axiom policy;
//! - library attributes attached to declarations (`#[simp]`, `#[ext]`, `#[elim]`, `#[rule]`, and
//!   arbitrary userland `#[attribute(..)]` items);
//! - per-module opted-in rule sets (`#![auto(path, ..)]`, `tactics_api/attrs.tl`) indexed by module
//!   path digest.

use crate::arena::TermId;
use crate::merkle::{ConstKeyBinding, ConstKeyTable, hash_name};
use crate::names::{Name, NameId, is_allowed_axiom_spec};
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::ghost_num::{Nat, Prop};
use lang::int::{u8, usize};
use lang::option::Option;
use lang::result::Result;
use lang::seq::Seq;
use std::alloc::alloc::Alloc;
use std::alloc::hashmap::HashMap;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::spec::map::Map;
use std::tools::blake3::Digest;
use tactics_api::attrs::simp;

// ---- Constant Kinds, Visibility & Entries -----------------------------------------------------------

/// Lean 4 kernel constant kind recorded in `Env`.
pub enum ConstKind {
    /// Axiom declaration (permitted only in the pinned `Init` base under `{propext, Quot.sound}`).
    Axiom,
    /// Transparent definition.
    Def,
    /// Proof-irrelevant theorem.
    Thm,
    /// Opaque constant.
    Opaque,
    /// Quotient primitive (`Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`).
    Quot,
    /// Inductive type declaration.
    Induct,
    /// Inductive constructor declaration.
    Ctor,
    /// Derived recursor declaration.
    Rec,
}

impl ConstKind {
    /// Canonical single-byte discriminant (`0..=7`).
    pub open(pub) fn tag(self) -> (t: u8)
        ensures t <= 7u8
    {
        match self {
            ConstKind::Axiom => 0u8,
            ConstKind::Def => 1u8,
            ConstKind::Thm => 2u8,
            ConstKind::Opaque => 3u8,
            ConstKind::Quot => 4u8,
            ConstKind::Induct => 5u8,
            ConstKind::Ctor => 6u8,
            ConstKind::Rec => 7u8,
        }
    }
}

impl Copy for ConstKind {
    open(pub) fn copy(&self) -> (r: ConstKind)
        ensures r == *self
    {
        match self {
            ConstKind::Axiom => ConstKind::Axiom,
            ConstKind::Def => ConstKind::Def,
            ConstKind::Thm => ConstKind::Thm,
            ConstKind::Opaque => ConstKind::Opaque,
            ConstKind::Quot => ConstKind::Quot,
            ConstKind::Induct => ConstKind::Induct,
            ConstKind::Ctor => ConstKind::Ctor,
            ConstKind::Rec => ConstKind::Rec,
        }
    }
}

impl Clone for ConstKind {
    open(pub) fn clone(&self) -> (c: ConstKind)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for ConstKind {
    open(pub) fn eq(&self, other: &ConstKind) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.copy().tag() == other.copy().tag()
    }
    law eq_spec(a, b) by crush([ConstKind::eq, ConstKind::tag]);
}

/// Unfolding & key-binding visibility of a constant inside the current `Env`.
pub enum ConstVisibility {
    /// Closed Tactile constant: tactics see its type and model interface key only (`val` hidden).
    Closed,
    /// `open` / `open(crate)` / `open(pub)` Tactile constant in scope (or `f::body`-opted callee):
    /// tactics may unfold `val`, and declaration keys record its implementation hash.
    Open,
    /// Pinned/`Init` base constant: keyed by its pinned definition hash, never redeclarable.
    BasePinned,
}

impl ConstVisibility {
    /// Canonical single-byte discriminant (`0..=2`).
    pub open(pub) fn tag(self) -> (t: u8)
        ensures t <= 2u8
    {
        match self {
            ConstVisibility::Closed => 0u8,
            ConstVisibility::Open => 1u8,
            ConstVisibility::BasePinned => 2u8,
        }
    }
}

impl Copy for ConstVisibility {
    open(pub) fn copy(&self) -> (r: ConstVisibility)
        ensures r == *self
    {
        match self {
            ConstVisibility::Closed => ConstVisibility::Closed,
            ConstVisibility::Open => ConstVisibility::Open,
            ConstVisibility::BasePinned => ConstVisibility::BasePinned,
        }
    }
}

impl Clone for ConstVisibility {
    open(pub) fn clone(&self) -> (c: ConstVisibility)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for ConstVisibility {
    open(pub) fn eq(&self, other: &ConstVisibility) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.copy().tag() == other.copy().tag()
    }
    law eq_spec(a, b) by crush([ConstVisibility::eq, ConstVisibility::tag]);
}

/// One constant entry indexed inside `Env` (backs `door::DeclView` and `term::merkle::ConstKeyTable`).
pub struct ConstEntry {
    /// Structured hierarchical constant name.
    pub name: Name,
    /// Interned `NameId` in the worker's `TermArena`.
    pub name_id: NameId,
    /// Canonical BLAKE3 digest of `name` (`merkle::hash_name(&name)`).
    pub name_digest: Digest,
    /// Canonical BLAKE3 declaration key (`DeclHash`, `term/merkle::decl_key`).
    pub decl_key: Digest,
    /// Model interface hash.
    pub iface_key: Digest,
    /// Implementation hash (present for `Open` and `BasePinned` constants).
    pub impl_key: Option<Digest>,
    /// Lean 4 constant kind (`Axiom`, `Def`, `Thm`, `Opaque`, `Quot`, `Induct`, `Ctor`, `Rec`).
    pub kind: ConstKind,
    /// Visibility scope governing unfolding and `ConstKeyBinding` selection.
    pub visibility: ConstVisibility,
    /// Declared universe level parameters in canonical order.
    pub level_params: Vec<Name>,
    /// Type term handle in the worker's `TermArena`.
    pub ty: TermId,
    /// Unfoldable defining value (`Option::None` for `Closed` constants and axioms/inductives).
    pub val: Option<TermId>,
    /// Transitive axiom footprint by structured `Name` (subset of `{["propext"], ["Quot", "sound"]}`).
    pub axiom_footprint: Vec<Name>,
}

/// Ghost predicate verifying that every structured axiom name in `footprint` obeys the strict
/// two-axiom budget `{["propext"], ["Quot", "sound"]}`.
pub open(pub) ghost fn strict_axiom_footprint_spec(footprint: Seq<Name>) -> Prop {
    forall i: Nat {
        i < footprint.len() ==> is_allowed_axiom_spec(footprint.index_at(i).view())
    }
}

impl ConstEntry {
    /// Whether `self` is permitted to be unfolded in the active scope (`Open` or `BasePinned` with `val`).
    pub open(pub) fn is_unfoldable(&self) -> (ok: bool)
        ensures ok <==> (self.visibility != ConstVisibility::Closed && self.val.is_some())
    {
        self.visibility != ConstVisibility::Closed && self.val.is_some()
    }

    /// Computes the `ConstKeyBinding` used by `term/merkle` when another declaration references `self`.
    pub fn key_binding(&self) -> (r: Option<ConstKeyBinding>)
        ensures match (self.visibility, self.impl_key, r) {
            (ConstVisibility::Closed, _, Option::Some(ConstKeyBinding::Interface(d))) => d == self.iface_key,
            (ConstVisibility::Open, Option::Some(k), Option::Some(ConstKeyBinding::Impl(d))) => d == k,
            (ConstVisibility::BasePinned, Option::Some(k), Option::Some(ConstKeyBinding::BasePinned(d))) => d == k,
            (ConstVisibility::Open, Option::None, Option::None) => true,
            (ConstVisibility::BasePinned, Option::None, Option::None) => true,
            _ => false,
        }
    {
        match self.visibility {
            ConstVisibility::Closed => Option::Some(ConstKeyBinding::Interface(self.iface_key.copy())),
            ConstVisibility::Open => match self.impl_key {
                Option::Some(k) => Option::Some(ConstKeyBinding::Impl(k.copy())),
                Option::None => Option::None,
            },
            ConstVisibility::BasePinned => match self.impl_key {
                Option::Some(k) => Option::Some(ConstKeyBinding::BasePinned(k.copy())),
                Option::None => Option::None,
            },
        }
    }

    /// Checks that every structured name in `self.axiom_footprint` is in `{propext, Quot.sound}`.
    pub fn has_strict_axioms(&self) -> (ok: bool)
        ensures ok <==> strict_axiom_footprint_spec(self.axiom_footprint.view())
    {
        for i in 0usize..self.axiom_footprint.len() {
            if !self.axiom_footprint[i].is_allowed_axiom() {
                return false;
            }
        }
        true
    }
}

// ---- Rule Attributes & Opted-In Rule Sets (`tactics_api/attrs.tl`) ----------------------------------

/// Classification of the four proof-automation rule attributes (`tactics_api/attrs.tl`).
pub enum RuleAttrKind {
    /// `#[simp]` simplification rewrite rule.
    Simp,
    /// `#[ext]` extensionality principle.
    Ext,
    /// `#[elim]` elimination / forward-chaining rule.
    Elim,
    /// `#[rule]` compiler rewrite rule.
    RewriteRule,
}

impl RuleAttrKind {
    /// Canonical single-byte discriminant (`0..=3`).
    pub open(pub) fn tag(self) -> (t: u8)
        ensures t <= 3u8
    {
        match self {
            RuleAttrKind::Simp => 0u8,
            RuleAttrKind::Ext => 1u8,
            RuleAttrKind::Elim => 2u8,
            RuleAttrKind::RewriteRule => 3u8,
        }
    }
}

impl Copy for RuleAttrKind {
    open(pub) fn copy(&self) -> (r: RuleAttrKind)
        ensures r == *self
    {
        match self {
            RuleAttrKind::Simp => RuleAttrKind::Simp,
            RuleAttrKind::Ext => RuleAttrKind::Ext,
            RuleAttrKind::Elim => RuleAttrKind::Elim,
            RuleAttrKind::RewriteRule => RuleAttrKind::RewriteRule,
        }
    }
}

impl Clone for RuleAttrKind {
    open(pub) fn clone(&self) -> (c: RuleAttrKind)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for RuleAttrKind {
    open(pub) fn eq(&self, other: &RuleAttrKind) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.copy().tag() == other.copy().tag()
    }
    law eq_spec(a, b) by crush([RuleAttrKind::eq, RuleAttrKind::tag]);
}

/// Attribute attachment indexed by both attribute digest and target constant digest in `Env`.
pub struct AttrEntry {
    /// Structured-name digest of the attribute item (e.g. `tactics_api::attrs::Simp`).
    pub attr_digest: Digest,
    /// Structured-name digest of the decorated constant.
    pub target_digest: Digest,
    /// Recognized proof-automation rule class, if this attribute is one of the four rule attributes.
    pub rule_kind: Option<RuleAttrKind>,
    /// Canonical BLAKE3 digest of any attribute arguments / payload.
    pub payload_digest: Digest,
}

impl Copy for AttrEntry {
    open(pub) fn copy(&self) -> (r: AttrEntry)
        ensures r == *self
    {
        AttrEntry {
            attr_digest: self.attr_digest.copy(),
            target_digest: self.target_digest.copy(),
            rule_kind: match self.rule_kind {
                Option::Some(k) => Option::Some(k.copy()),
                Option::None => Option::None,
            },
            payload_digest: self.payload_digest.copy(),
        }
    }
}

impl Clone for AttrEntry {
    open(pub) fn clone(&self) -> (c: AttrEntry)
        ensures c == *self
    {
        self.copy()
    }
}

/// Per-module rule-set index queried by tactics when the module is opted into via `#![auto(..)]`.
pub struct RuleSet {
    /// Structured-name digest of the owning module.
    pub module_digest: Digest,
    /// Constant digests of `#[simp]` laws exported by this module.
    pub simp_rules: Vec<Digest>,
    /// Constant digests of `#[ext]` laws exported by this module.
    pub ext_rules: Vec<Digest>,
    /// Constant digests of `#[elim]` laws exported by this module.
    pub elim_rules: Vec<Digest>,
    /// Constant digests of `#[rule]` compiler rewrite laws exported by this module.
    pub rewrite_rules: Vec<Digest>,
}

impl RuleSet {
    /// Creates an empty `RuleSet` for `module_digest` without allocating.
    pub fn new(module_digest: Digest) -> (rs: RuleSet)
        ensures rs.module_digest == module_digest
        ensures rs.total_rules() == 0usize
    {
        RuleSet {
            module_digest,
            simp_rules: Vec::new(),
            ext_rules: Vec::new(),
            elim_rules: Vec::new(),
            rewrite_rules: Vec::new(),
        }
    }

    /// Total number of rules registered across all four classes in `self`.
    pub fn total_rules(&self) -> (n: usize)
        requires self.simp_rules.view().len()
            + self.ext_rules.view().len()
            + self.elim_rules.view().len()
            + self.rewrite_rules.view().len() <= (usize::MAX as Nat)
        ensures (n as Nat)
            == self.simp_rules.view().len()
                + self.ext_rules.view().len()
                + self.elim_rules.view().len()
                + self.rewrite_rules.view().len()
    {
        self.simp_rules.len()
            + self.ext_rules.len()
            + self.elim_rules.len()
            + self.rewrite_rules.len()
    }

    /// Borrows the slice of rule digests belonging to `kind`.
    pub fn rules_for(&self, kind: RuleAttrKind) -> (xs: &[Digest])
        ensures match kind {
            RuleAttrKind::Simp => xs.len() == self.simp_rules.len(),
            RuleAttrKind::Ext => xs.len() == self.ext_rules.len(),
            RuleAttrKind::Elim => xs.len() == self.elim_rules.len(),
            RuleAttrKind::RewriteRule => xs.len() == self.rewrite_rules.len(),
        }
    {
        match kind {
            RuleAttrKind::Simp => self.simp_rules.as_slice(),
            RuleAttrKind::Ext => self.ext_rules.as_slice(),
            RuleAttrKind::Elim => self.elim_rules.as_slice(),
            RuleAttrKind::RewriteRule => self.rewrite_rules.as_slice(),
        }
    }

    /// Appends `law_digest` to the bucket matching `kind`.
    pub fn push_rule(&mut self, kind: RuleAttrKind, law_digest: Digest) with Alloc
        ensures self.module_digest == old(self).module_digest
    {
        match kind {
            RuleAttrKind::Simp => self.simp_rules.push(law_digest),
            RuleAttrKind::Ext => self.ext_rules.push(law_digest),
            RuleAttrKind::Elim => self.elim_rules.push(law_digest),
            RuleAttrKind::RewriteRule => self.rewrite_rules.push(law_digest),
        }
    }
}

// ---- `EnvErr` & `Env` -------------------------------------------------------------------------------

/// Error returned when inserting a constant into `Env` violates uniqueness, base-immutability, or
/// strict axiom policy.
pub enum EnvErr {
    /// A non-base constant with the same structured `Name` digest already exists in `Env`.
    DuplicateConst {
        /// Conflicting structured-name digest.
        name_digest: Digest,
    },
    /// Attempted to redeclare a pinned/`Init` base constant (forbidden).
    BaseNameRedeclared {
        /// Conflicting base constant structured-name digest.
        name_digest: Digest,
    },
    /// Constant declared an axiom outside the pinned base or carried an unpermitted axiom footprint.
    DisallowedAxiom {
        /// Offending constant's structured-name digest.
        name_digest: Digest,
    },
    /// An `Open` or `BasePinned` constant lacked its required `impl_key`.
    MissingImplKey {
        /// Offending constant's structured-name digest.
        name_digest: Digest,
    },
    /// `entry.name_digest` did not match `merkle::hash_name(&entry.name)`.
    NameDigestMismatch {
        /// Expected canonical structured-name digest.
        expected: Digest,
        /// Supplied digest on the entry.
        found: Digest,
    },
}

/// Ghost index-consistency predicate for `Env`: every entry in `by_name_digest` and `by_decl_key`
/// points to an in-bounds slot in `consts` with matching digest, and every constant obeys the
/// strict `{propext, Quot.sound}` axiom footprint budget.
pub open(pub) ghost fn env_indices_wf(
    consts: Seq<ConstEntry>,
    by_name: Map<Digest, usize>,
    by_key: Map<Digest, usize>,
) -> Prop {
    (forall i: Nat {
        i < consts.len() ==> {
            let e = consts.index_at(i);
            strict_axiom_footprint_spec(e.axiom_footprint.view())
                && exists idx: usize {
                    (idx as Nat) == i
                        && by_name.get(e.name_digest) == Option::Some(idx)
                        && by_key.get(e.decl_key) == Option::Some(idx)
                }
        }
    }) && (forall d: Digest, idx: usize {
        by_name.get(d) == Option::Some(idx)
            ==> ((idx as Nat) < consts.len() && consts.index_at(idx as Nat).name_digest == d)
    }) && (forall k: Digest, idx: usize {
        by_key.get(k) == Option::Some(idx)
            ==> ((idx as Nat) < consts.len() && consts.index_at(idx as Nat).decl_key == k)
    })
}

/// Kernel environment as tactics and build drivers see it (re-exported by `door`).
///
/// Indexes constants (by structured-name `Digest` and by `DeclHash`), attributes (by target digest
/// and by attribute digest), and opted-in rule sets (by module path digest).
pub struct Env {
    base_digest: Digest,
    consts: Vec<ConstEntry>,
    by_name_digest: HashMap<Digest, usize>,
    by_decl_key: HashMap<Digest, usize>,
    attrs_by_target: HashMap<Digest, Vec<AttrEntry>>,
    targets_by_attr: HashMap<Digest, Vec<Digest>>,
    rule_sets: HashMap<Digest, RuleSet>,
    active_modules: Vec<Digest>,
} invariant {
    env_indices_wf(self.consts.view(), self.by_name_digest.view(), self.by_decl_key.view())
}

impl Env {
    /// Creates an empty `Env` pinned to `Init` base digest `base_digest` (zero allocation).
    pub fn new(base_digest: Digest) -> (env: Env)
        ensures env.base_digest() == base_digest
        ensures env.const_count() == 0usize
        ensures env.active_modules().len() == 0usize
    {
        Env {
            base_digest,
            consts: Vec::new(),
            by_name_digest: HashMap::new(),
            by_decl_key: HashMap::new(),
            attrs_by_target: HashMap::new(),
            targets_by_attr: HashMap::new(),
            rule_sets: HashMap::new(),
            active_modules: Vec::new(),
        }
    }

    /// Ghost abstraction of the pinned `Init` base digest anchored to `self`.
    pub ghost fn base_digest_spec(&self) -> Digest {
        self.base_digest
    }

    /// Ghost abstraction of the indexed constant sequence in `self`.
    pub ghost fn consts_view(&self) -> Seq<ConstEntry> {
        self.consts.view()
    }

    /// Ghost abstraction of the structured-name digest index in `self`.
    pub ghost fn by_name_view(&self) -> Map<Digest, usize> {
        self.by_name_digest.view()
    }

    /// Ghost abstraction of the declaration-key index in `self`.
    pub ghost fn by_key_view(&self) -> Map<Digest, usize> {
        self.by_decl_key.view()
    }

    /// Ghost abstraction of the ordered opted-in module digests in `self`.
    pub ghost fn active_modules_view(&self) -> Seq<Digest> {
        self.active_modules.view()
    }

    /// Returns the pinned `Init` base digest (`tcb/checker/base`) anchored to `self`.
    pub fn base_digest(&self) -> (d: Digest)
        ensures d == self.base_digest_spec()
    {
        self.base_digest.copy()
    }

    /// Number of constants indexed in `self`.
    pub fn const_count(&self) -> (n: usize)
        ensures (n as Nat) == self.consts_view().len()
    {
        self.consts.len()
    }

    /// Inserts a validated `ConstEntry` into `self`, refusing duplicates, redeclared base names,
    /// missing implementation keys on `Open`/`BasePinned` entries, or non-`{propext, Quot.sound}`
    /// axiom footprints.
    pub fn insert_const(&mut self, entry: ConstEntry) -> (r: Result<(), EnvErr>) with Alloc
        ensures match r {
            Result::Ok(()) => self.const_count() == old(self).const_count() + 1usize
                && self.contains_const(&entry.name_digest),
            Result::Err(_) => self.const_count() == old(self).const_count(),
        }
    {
        let expected = hash_name(&entry.name);
        if !expected.eq(&entry.name_digest) {
            return Result::Err(EnvErr::NameDigestMismatch {
                expected,
                found: entry.name_digest.copy(),
            });
        }
        match self.by_name_digest.get(&entry.name_digest) {
            Option::Some(existing_idx) => {
                if self.consts[*existing_idx].visibility == ConstVisibility::BasePinned {
                    return Result::Err(EnvErr::BaseNameRedeclared {
                        name_digest: entry.name_digest.copy(),
                    });
                }
                return Result::Err(EnvErr::DuplicateConst {
                    name_digest: entry.name_digest.copy(),
                });
            }
            Option::None => {}
        }
        if self.by_decl_key.contains_key(&entry.decl_key) {
            return Result::Err(EnvErr::DuplicateConst {
                name_digest: entry.name_digest.copy(),
            });
        }
        if entry.visibility != ConstVisibility::Closed && entry.impl_key.is_none() {
            return Result::Err(EnvErr::MissingImplKey {
                name_digest: entry.name_digest.copy(),
            });
        }
        if !entry.has_strict_axioms() {
            return Result::Err(EnvErr::DisallowedAxiom {
                name_digest: entry.name_digest.copy(),
            });
        }
        if entry.kind == ConstKind::Axiom
            && (entry.visibility != ConstVisibility::BasePinned || !entry.name.is_allowed_axiom())
        {
            return Result::Err(EnvErr::DisallowedAxiom {
                name_digest: entry.name_digest.copy(),
            });
        }
        let idx = self.consts.len();
        let name_digest = entry.name_digest.copy();
        let decl_key = entry.decl_key.copy();
        self.consts.push(entry);
        let _ = self.by_name_digest.insert(name_digest, idx);
        let _ = self.by_decl_key.insert(decl_key, idx);
        Result::Ok(())
    }

    /// O(1) lookup of a constant by its canonical structured-name BLAKE3 `Digest`.
    pub fn get_const_by_digest(&self, name_digest: &Digest) -> (r: Option<&ConstEntry>)
        ensures match r {
            Option::Some(e) => e.name_digest == *name_digest,
            Option::None => !self.by_name_view().contains_key(*name_digest),
        }
    {
        match self.by_name_digest.get(name_digest) {
            Option::Some(idx) => Option::Some(&self.consts[*idx]),
            Option::None => Option::None,
        }
    }

    /// O(1) lookup of a constant by its canonical BLAKE3 declaration key (`DeclHash`, `term/merkle`).
    pub fn get_const_by_key(&self, decl_key: &Digest) -> (r: Option<&ConstEntry>)
        ensures match r {
            Option::Some(e) => e.decl_key == *decl_key,
            Option::None => !self.by_key_view().contains_key(*decl_key),
        }
    {
        match self.by_decl_key.get(decl_key) {
            Option::Some(idx) => Option::Some(&self.consts[*idx]),
            Option::None => Option::None,
        }
    }

    /// Looks up a constant by standalone structured `Name` (hashing via `merkle::hash_name`).
    pub fn get_const_by_name(&self, name: &Name) -> (r: Option<&ConstEntry>)
        ensures match r {
            Option::Some(e) => e.name_digest == hash_name(name),
            Option::None => true,
        }
    {
        let d = hash_name(name);
        self.get_const_by_digest(&d)
    }

    /// Returns `true` iff a constant with structured-name digest `name_digest` is present in `self`.
    pub fn contains_const(&self, name_digest: &Digest) -> (found: bool)
        ensures found <==> self.get_const_by_digest(name_digest).is_some()
    {
        self.by_name_digest.contains_key(name_digest)
    }

    /// Returns whether the constant at `name_digest` may be unfolded by tactics in this `Env`.
    pub fn is_unfoldable(&self, name_digest: &Digest) -> (ok: bool)
        ensures match self.get_const_by_digest(name_digest) {
            Option::Some(e) => ok == e.is_unfoldable(),
            Option::None => !ok,
        }
    {
        match self.get_const_by_digest(name_digest) {
            Option::Some(e) => e.is_unfoldable(),
            Option::None => false,
        }
    }

    /// Returns the `ConstKeyBinding` for `name_digest`, feeding `term/merkle::decl_key`.
    pub fn const_key_binding(&self, name_digest: &Digest) -> (r: Option<ConstKeyBinding>)
        ensures match self.get_const_by_digest(name_digest) {
            Option::Some(e) => r == e.key_binding(),
            Option::None => r.is_none(),
        }
    {
        match self.get_const_by_digest(name_digest) {
            Option::Some(e) => e.key_binding(),
            Option::None => Option::None,
        }
    }

    /// Materializes a complete `ConstKeyTable` covering every constant currently in `self`.
    pub fn build_const_key_table(&self) -> (tab: ConstKeyTable) with Alloc
        ensures tab.len() <= self.const_count()
    {
        let mut tab = ConstKeyTable::new();
        for i in 0usize..self.consts.len()
            invariant tab.len() <= i
        {
            match self.consts[i].key_binding() {
                Option::Some(binding) => {
                    let _ = tab.insert(self.consts[i].name_digest.copy(), binding);
                }
                Option::None => {}
            }
        }
        tab
    }

    /// Attaches an `AttrEntry` to `entry.target_digest`, updating both target and attribute indexes.
    pub fn register_attr(&mut self, entry: AttrEntry) with Alloc
        ensures self.const_count() == old(self).const_count()
    {
        let target = entry.target_digest.copy();
        let attr = entry.attr_digest.copy();
        self.attrs_by_target.update_or_insert(
            target.copy(),
            Vec::new(),
            |xs: &mut Vec<AttrEntry>| -> () with Alloc {
                xs.push(entry.copy());
            },
        );
        self.targets_by_attr.update_or_insert(
            attr,
            Vec::new(),
            |ts: &mut Vec<Digest>| -> () with Alloc {
                ts.push(target.copy());
            },
        );
    }

    /// Returns all attributes attached to `target_digest` (empty slice if none).
    pub fn attrs_for(&self, target_digest: &Digest) -> (xs: &[AttrEntry])
        ensures true
    {
        match self.attrs_by_target.get(target_digest) {
            Option::Some(v) => v.as_slice(),
            Option::None => &[],
        }
    }

    /// Returns all target constant digests carrying attribute `attr_digest` (empty slice if none).
    pub fn targets_with_attr(&self, attr_digest: &Digest) -> (xs: &[Digest])
        ensures true
    {
        match self.targets_by_attr.get(attr_digest) {
            Option::Some(v) => v.as_slice(),
            Option::None => &[],
        }
    }

    /// Registers a `#[simp]`, `#[ext]`, `#[elim]`, or `#[rule]` law in `module_digest`'s `RuleSet`.
    pub fn register_rule(
        &mut self,
        module_digest: Digest,
        kind: RuleAttrKind,
        law_digest: Digest,
    ) with Alloc
        ensures self.rule_set(&module_digest).is_some()
    {
        self.rule_sets.update_or_insert(
            module_digest.copy(),
            RuleSet::new(module_digest),
            |rs: &mut RuleSet| -> () with Alloc {
                rs.push_rule(kind, law_digest);
            },
        );
    }

    /// Looks up the `RuleSet` exported by `module_digest`, if any rules were registered for it.
    pub fn rule_set(&self, module_digest: &Digest) -> (r: Option<&RuleSet>)
        ensures match r {
            Option::Some(rs) => rs.module_digest == *module_digest,
            Option::None => true,
        }
    {
        self.rule_sets.get(module_digest)
    }

    /// Opts `module_digest` into the active rule scope (`#![auto(..)]`), deduplicating repeats.
    pub fn opt_in_module(&mut self, module_digest: Digest) with Alloc
        ensures self.active_modules().len() >= old(self).active_modules().len()
    {
        for i in 0usize..self.active_modules.len() {
            if self.active_modules[i].eq(&module_digest) {
                return;
            }
        }
        self.active_modules.push(module_digest);
    }

    /// Borrows the ordered slice of module digests currently opted into via `#![auto(..)]`.
    pub fn active_modules(&self) -> (ms: &[Digest])
        ensures (ms.len() as Nat) == self.active_modules_view().len()
    {
        self.active_modules.as_slice()
    }

    /// Collects all rule law digests of `kind` across every opted-in module in deterministic order.
    pub fn collect_active_rules(&self, kind: RuleAttrKind) -> (out: Vec<Digest>) with Alloc
        ensures true
    {
        let mut out = Vec::<Digest>::new();
        for i in 0usize..self.active_modules.len() {
            match self.rule_sets.get(&self.active_modules[i]) {
                Option::Some(rs) => {
                    out.extend_from_slice(rs.rules_for(kind));
                }
                Option::None => {}
            }
        }
        out
    }
}

// ---- Environment Invariant Laws ---------------------------------------------------------------------

/// A closed constant is never unfoldable even if an internal `val` field were present.
#[simp]
pub law closed_const_not_unfoldable(e: &ConstEntry)
    requires e.visibility == ConstVisibility::Closed
    ensures !e.is_unfoldable()
    by crush([ConstEntry::is_unfoldable]);

/// Every constant admitted into `Env` satisfies the strict `{propext, Quot.sound}` axiom footprint.
pub law env_const_strict_axioms(env: &Env, d: &Digest, e: &ConstEntry)
    requires env.get_const_by_digest(d) == Option::Some(e)
    ensures strict_axiom_footprint_spec(e.axiom_footprint.view())
    by crush([Env::get_const_by_digest::body, env_indices_wf]);
