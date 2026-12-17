//! first-class frozen `&T` loan-set inference, receiver elision, `from *p` overrides,
//! and Rust-lifetime `'r` fallback representation (`compiler/front/loans.tl`).
//!
//! Implements Tactile's shared-borrow loan analysis:
//! - every `&`-holding type carries one inferred `LoanSet` (for structs/enums, the union over
//!   fields; `'static` is the empty set) with zero lifetime annotations in inferred mode;
//! - parameter loan contributions: `&T` contributes its referent plus its carried loans, whereas
//!   by-value `T` and `&mut T` contribute ONLY their carried loans (so a result never borrows
//!   through `&mut`, letting `Lexer::next_word(&mut self) -> &[u8]` advance `self` while an
//!   earlier slice lives);
//! - default return loan sets: `&self` / `&mut self` methods default to `self`'s contribution
//!   alone (Rust receiver elision, so `map.get(&key)` does not borrow temporary `key`), while
//!   free functions and non-ref-receiver methods default to the union over all parameters;
//! - explicit `from` overrides: `from 'static`, `from p`, and `from *p` on `&T` parameters
//!   (selecting only `*p`'s carried loans without freezing `p`'s referent, as in `Lexer::text`);
//! - the Rust-lifetime `'r` fallback representation (`LifetimeId`, `OutlivesConstraint`) and
//!   measurement telemetry (`LoanMeasurementStats`, tracking the 43 view-holding fields and 64
//!   view-returning functions criterion).
//!
//! Like `borrow.tl`, loan solving is untrusted: memory disjointness is certified below Core
//! by the Core->MIR checker.

use crate::lex::Span;
use crate::parse::{
    ArmBody, AstArena, AstFile, BlockId, BoundAst, ClosureBody, EffectMemberKind, EnumItem, ExprId,
    ExprKind, FieldDeclAst, FieldInitAst, FieldPatAst, FnItem, GenericArgAst, GenericParamAst,
    ImplMemberKind, ItemId, ItemKind, LoanListAst, MatchArm, ParamsAst, PatElem, PatId, PatKind,
    PathSegKind, StmtKind, StructBodyAst, TraitMemberKind, TypeId, TypeKind, TypePathAst, UnOp,
    WherePredAst,
};
use crate::resolve::{DefId, LocalId, ResolveMap, Resolution};
use crate::types::{GenericArgTy, TyId, TyKind, TypeTable};
use derive::copy::derive;
use door::types::{DiagSeverity, Digest, DoorDiag, SourceSpan};
use ir::pass::Diag;
use lang::bool::bool;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::ghost_num::Nat;
use lang::int::{u8, u32, usize};
use lang::option::Option;
use lang::ordering::Ordering;
use lang::result::Result;
use lang::seq::Seq;
use lang::str::str;
use std::alloc::alloc::Alloc;
use std::alloc::arena::Id;
use std::alloc::hashmap::HashMap;
use std::alloc::string::String;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::cmp::View;
use std::hash::{Hash, Hasher};
use std::spec::set::Set;
use tactics_api::attrs::simp;

// ---- Loan & Fallback Lifetime Handles ---------------------------------------------------------------

/// Compact identifier of a concrete local shared-borrow site (`&place`).
pub struct LoanId(pub u32);

impl LoanId {
    /// Underlying `u32` loan index.
    pub open(pub) fn index(self) -> u32 { self.0 }
}
impl Copy for LoanId {
    open(pub) fn copy(&self) -> (r: LoanId) ensures r == *self { LoanId(self.0) }
}
impl Clone for LoanId {
    open(pub) fn clone(&self) -> (c: LoanId) ensures c == *self { self.copy() }
}
impl Eq for LoanId {
    open(pub) fn eq(&self, other: &LoanId) -> (b: bool) ensures b <==> (*self == *other) {
        self.0 == other.0
    }
    law eq_spec(a, b) by crush([LoanId::eq]);
}
impl Ord for LoanId {
    open(pub) fn cmp(&self, other: &LoanId) -> Ordering { self.0.cmp(&other.0) }
    law cmp_eq(a, b) by crush([LoanId::cmp]);
    law cmp_antisym(a, b) by crush([LoanId::cmp, Ordering::reverse]);
    law cmp_trans(a, b, c) by crush([LoanId::cmp]);
}
impl Hash for LoanId {
    open(pub) fn hash<H: Hasher>(&self, state: H) -> H { state.write_u32(self.0) }
}

/// Loan-set inference variable allocated per expression or `&`-carrying local binding.
pub struct LoanVarId(pub u32);
impl LoanVarId {
    /// Underlying `u32` variable index.
    pub open(pub) fn index(self) -> u32 { self.0 }
}
impl Copy for LoanVarId {
    open(pub) fn copy(&self) -> (r: LoanVarId) ensures r == *self { LoanVarId(self.0) }
}
impl Clone for LoanVarId {
    open(pub) fn clone(&self) -> (c: LoanVarId) ensures c == *self { self.copy() }
}
impl Eq for LoanVarId {
    open(pub) fn eq(&self, other: &LoanVarId) -> (b: bool) ensures b <==> (*self == *other) {
        self.0 == other.0
    }
    law eq_spec(a, b) by crush([LoanVarId::eq]);
}
impl Hash for LoanVarId {
    open(pub) fn hash<H: Hasher>(&self, state: H) -> H { state.write_u32(self.0) }
}

/// Named lifetime identifier used for `'static` (`LifetimeId::STATIC`) and the Rust-lifetime `'r`
/// fallback representation (`Lexer<'r> { src: &'r [u8], .. }`).
pub struct LifetimeId(pub u32);

impl LifetimeId {
    /// `'static` lifetime (`LifetimeId(0)`), corresponding to the empty `LoanSet`.
    pub const STATIC: LifetimeId = LifetimeId(0u32);
    /// Underlying `u32` lifetime index.
    pub open(pub) fn index(self) -> u32 { self.0 }
}
impl Copy for LifetimeId {
    open(pub) fn copy(&self) -> (r: LifetimeId) ensures r == *self { LifetimeId(self.0) }
}
impl Clone for LifetimeId {
    open(pub) fn clone(&self) -> (c: LifetimeId) ensures c == *self { self.copy() }
}
impl Eq for LifetimeId {
    open(pub) fn eq(&self, other: &LifetimeId) -> (b: bool) ensures b <==> (*self == *other) {
        self.0 == other.0
    }
    law eq_spec(a, b) by crush([LifetimeId::eq]);
}
impl Ord for LifetimeId {
    open(pub) fn cmp(&self, other: &LifetimeId) -> Ordering { self.0.cmp(&other.0) }
    law cmp_eq(a, b) by crush([LifetimeId::cmp]);
    law cmp_antisym(a, b) by crush([LifetimeId::cmp, Ordering::reverse]);
    law cmp_trans(a, b, c) by crush([LifetimeId::cmp]);
}
impl Hash for LifetimeId {
    open(pub) fn hash<H: Hasher>(&self, state: H) -> H { state.write_u32(self.0) }
}

// ---- Loan Atoms, Loan Sets & Parameter Contribution Rules -------------------------------------------

/// Operating mode of the loan checker.
#[derive(Copy, Eq)]
pub enum LoanMode {
    /// Primary candidate: single inferred loan set per `&`-holding type, receiver elision, `from`.
    InferredLoanSet,
    /// Measured fallback if inference rejects compiler views: Rust named lifetimes `'r`.
    NamedFallback,
}

/// Single symbolic or local source of a shared borrow inside a `LoanSet`.
#[derive(Copy, Eq)]
pub enum LoanAtom {
    /// Shared borrow originating from a local `&place` expression in the current body.
    Local(LoanId),
    /// Direct borrow of `&T` parameter `param_index`'s referent (freezes that argument at call sites).
    ParamRef(u32),
    /// Carried loans contained inside parameter `param_index`'s value (`*p` on `&T`, or `p` on
    /// by-value `T` / `&mut T`), never freezing `p` itself.
    ParamCarried(u32),
}

impl LoanAtom {
    /// Discriminant rank (`0 = Local`, `1 = ParamRef`, `2 = ParamCarried`) for canonical ordering.
    pub open(pub) fn tag(self) -> (t: u8)
        ensures t <= 2u8
    {
        match self {
            LoanAtom::Local(_) => 0u8,
            LoanAtom::ParamRef(_) => 1u8,
            LoanAtom::ParamCarried(_) => 2u8,
        }
    }

    /// Underlying `u32` payload index of this atom.
    pub open(pub) fn raw_index(self) -> u32 {
        match self {
            LoanAtom::Local(id) => id.index(),
            LoanAtom::ParamRef(p) => p,
            LoanAtom::ParamCarried(p) => p,
        }
    }
}

impl Ord for LoanAtom {
    open(pub) fn cmp(&self, other: &LoanAtom) -> Ordering {
        match self.tag().cmp(&other.tag()) {
            Ordering::Equal => self.raw_index().cmp(&other.raw_index()),
            ord => ord,
        }
    }
    law cmp_eq(a, b) by crush([LoanAtom::cmp, LoanAtom::tag, LoanAtom::raw_index]);
    law cmp_antisym(a, b) by crush([LoanAtom::cmp, LoanAtom::tag, LoanAtom::raw_index, Ordering::reverse]);
    law cmp_trans(a, b, c) by crush([LoanAtom::cmp, LoanAtom::tag, LoanAtom::raw_index]);
}

/// How a function parameter is passed for loan contribution.
#[derive(Copy, Eq)]
pub enum ParamPassing {
    /// By-value `T` (contributes `ParamCarried` only if `T` carries loans).
    ByValue,
    /// Shared borrow `&T` (contributes `ParamRef` plus `ParamCarried` if `T` carries loans).
    SharedRef,
    /// Second-class `&mut T` (contributes `ParamCarried` only — result never borrows through `&mut`).
    MutRef,
}

/// Per-parameter summary of what a single parameter contributes to a return loan set.
#[derive(Copy, Eq)]
pub struct ParamLoanContribution {
    /// Whether `LoanAtom::ParamRef(param_index)` is included (freezes caller's argument).
    pub includes_referent: bool,
    /// Whether `LoanAtom::ParamCarried(param_index)` is included (propagates loans stored inside `*p`).
    pub includes_carried: bool,
}

/// Pure parameter-contribution rule:
/// - `&T` contributes its referent (`includes_referent = true`) plus its carried loans;
/// - by-value `T` and `&mut T` contribute ONLY their carried loans (`includes_referent = false`),
///   ensuring a returned `&U` never freezes a `&mut` receiver or parameter.
pub open(pub) fn param_contribution(
    passing: ParamPassing,
    inner_carries_loans: bool,
) -> (c: ParamLoanContribution)
    ensures passing == ParamPassing::MutRef ==> !c.includes_referent
    ensures passing == ParamPassing::ByValue ==> !c.includes_referent
    ensures passing == ParamPassing::SharedRef ==> c.includes_referent
{
    match passing {
        ParamPassing::SharedRef => ParamLoanContribution {
            includes_referent: true,
            includes_carried: inner_carries_loans,
        },
        ParamPassing::ByValue | ParamPassing::MutRef => ParamLoanContribution {
            includes_referent: false,
            includes_carried: inner_carries_loans,
        },
    }
}

/// Error returned when validating an explicit `from` source entry.
#[derive(Copy, Eq)]
pub enum FromSourceErr {
    /// `from *p` applied to a by-value parameter (`p` must be a reference `&T` or `&mut T`).
    DerefRequiresSharedRef,
    /// `from 'label` where `'label` is not `'static` under inferred mode.
    NonStaticLabelInInferred,
    /// `from p` names an unknown parameter.
    UnknownParam,
}

/// Pure validation & contribution rule for a single `from` entry (`from p` vs `from *p`):
/// - `from *p` requires `passing` to be a reference (`SharedRef` or `MutRef`) and yields
///   `includes_referent = false`, `includes_carried = inner_carries_loans` (borrowing only `*p`'s
///   carried loans, never freezing `p`, supporting both `&self` getters like `Lexer::text` and
///   explicit `&mut self` documentation like `NdjsonReader::next_line_raw`);
/// - `from p` yields `param_contribution(passing, inner_carries_loans)`.
pub open(pub) fn from_source_contribution(
    deref: bool,
    passing: ParamPassing,
    inner_carries_loans: bool,
) -> Result<ParamLoanContribution, FromSourceErr> {
    if deref {
        match passing {
            ParamPassing::SharedRef | ParamPassing::MutRef => Result::Ok(ParamLoanContribution {
                includes_referent: false,
                includes_carried: inner_carries_loans,
            }),
            ParamPassing::ByValue => Result::Err(FromSourceErr::DerefRequiresSharedRef),
        }
    } else {
        Result::Ok(param_contribution(passing, inner_carries_loans))
    }
}

/// Pure receiver-elision selection rule:
/// returns `true` when the default return loan set is `self` (parameter `0`) alone (`&self` or
/// `&mut self` method), and `false` when it defaults to the union across all parameters (free fn,
/// associated fn without receiver, or by-value `self` method).
pub open(pub) fn uses_receiver_elision(receiver: Option<ParamPassing>) -> bool {
    match receiver {
        Option::Some(ParamPassing::SharedRef | ParamPassing::MutRef) => true,
        Option::Some(ParamPassing::ByValue) | Option::None => false,
    }
}

/// Finite set of `LoanAtom`s representing one inferred loan set (`'static` is empty).
/// Stored as a deduplicated, canonically sorted `Vec<LoanAtom>`.
pub struct LoanSet {
    atoms: Vec<LoanAtom>,
}

impl View for LoanSet {
    ghost type V = Set<LoanAtom>;

    ghost fn view(&self) -> Set<LoanAtom> {
        loan_atoms_to_set(self.atoms.view())
    }
}

impl Clone for LoanSet {
    effect E = Alloc;

    fn clone(&self) -> (c: LoanSet) with Alloc
        ensures c.view() == self.view() && c.len() == self.len()
    {
        self.clone_set()
    }
}

/// Ghost helper lifting a sequence of `LoanAtom`s to a finite `Set<LoanAtom>`.
pub open(pub) ghost fn loan_atoms_to_set(xs: Seq<LoanAtom>) -> Set<LoanAtom>
    decreases xs.len()
{
    if xs.len() == 0 {
        Set::empty()
    } else {
        loan_atoms_to_set(xs.subrange(0, xs.len() - 1)).insert(xs.index_at(xs.len() - 1))
    }
}

/// Membership characterization of `loan_atoms_to_set`.
law loan_atoms_to_set_mem(xs: Seq<LoanAtom>, a: LoanAtom)
    ensures loan_atoms_to_set(xs).contains(a)
        <==> exists i in 0..xs.len() { xs.index_at(i) == a }
    decreases xs.len()
{
    if xs.len() > 0 {
        loan_atoms_to_set_mem(xs.subrange(0, xs.len() - 1), a);
    }
    by crush([loan_atoms_to_set, Set::empty, Set::insert]);
}

/// Concatenation distributes `loan_atoms_to_set` over `Set::union`.
law loan_atoms_to_set_concat(xs: Seq<LoanAtom>, ys: Seq<LoanAtom>)
    ensures loan_atoms_to_set(xs ++ ys) == loan_atoms_to_set(xs).union(loan_atoms_to_set(ys))
    decreases ys.len()
{
    if ys.len() > 0 {
        loan_atoms_to_set_concat(xs, ys.subrange(0, ys.len() - 1));
    }
    by crush([loan_atoms_to_set, Set::ext, Set::union, Set::insert, Set::empty]);
}

impl LoanSet {
    /// The empty `'static` loan set (borrows nothing).
    pub fn static_empty() -> (s: LoanSet) with Alloc
        ensures s.is_static() && s.view() == Set::empty()
    {
        LoanSet { atoms: Vec::new() }
    }

    /// Creates a singleton loan set `{atom}`.
    pub fn singleton(atom: LoanAtom) -> (s: LoanSet) with Alloc
        ensures s.view() == Set::empty().insert(atom) && s.len() == 1usize
    {
        let mut s = LoanSet::static_empty();
        s.insert(atom);
        s
    }

    /// Clones `self` preserving its exact atom set.
    pub fn clone_set(&self) -> (c: LoanSet) with Alloc
        ensures c.view() == self.view() && c.len() == self.len()
    {
        let mut out: Vec<LoanAtom> = Vec::new();
        let n = self.atoms.len();
        let mut i: usize = 0usize;
        while i < n
            invariant i <= n && out.len() == i
            invariant out.view() == self.atoms.view().subrange(0, i as Nat)
            decreases n - i
        {
            out.push(self.atoms[i]);
            i += 1usize;
        }
        LoanSet { atoms: out }
    }

    /// Whether `self` is empty (`'static`).
    pub open fn is_static(&self) -> bool {
        self.atoms.len() == 0usize
    }

    /// Number of distinct loan atoms in `self`.
    pub open fn len(&self) -> usize {
        self.atoms.len()
    }

    /// Slice of loan atoms in `self`.
    pub fn as_slice(&self) -> (s: &[LoanAtom])
        ensures s.len() == self.len()
    {
        self.atoms.as_slice()
    }

    /// Tests whether `atom` belongs to `self`.
    pub fn contains(&self, atom: LoanAtom) -> (found: bool)
        ensures found == self.view().contains(atom)
    {
        let n = self.atoms.len();
        let mut i: usize = 0usize;
        while i < n
            invariant i <= n
            invariant forall j in 0usize..i { self.atoms[j] != atom }
            decreases n - i
        {
            if self.atoms[i] == atom {
                ghost loan_atoms_to_set_mem(self.atoms.view(), atom);
                return true;
            }
            i += 1usize;
        }
        ghost loan_atoms_to_set_mem(self.atoms.view(), atom);
        false
    }

    /// Inserts `atom` into `self` in canonical sorted order if not already present,
    /// returning `true` iff `self` grew.
    pub fn insert_changed(&mut self, atom: LoanAtom) -> (changed: bool) with Alloc
        ensures self.view() == old(self).view().insert(atom)
        ensures changed == !old(self).view().contains(atom)
    {
        if self.contains(atom) {
            return false;
        }
        let n = self.atoms.len();
        let mut pos: usize = 0usize;
        while pos < n && self.atoms[pos].cmp(&atom) == Ordering::Less
            invariant pos <= n
            decreases n - pos
        {
            pos += 1usize;
        }
        self.atoms.insert(pos, atom);
        ghost {
            let pre = old(self).atoms.view().subrange(0, pos as Nat);
            let suf = old(self).atoms.view().subrange(pos as Nat, n as Nat);
            loan_atoms_to_set_concat(pre, suf);
            loan_atoms_to_set_concat(pre.push(atom), suf);
        }
        true
    }

    /// Inserts `atom` into `self` if not already present.
    pub fn insert(&mut self, atom: LoanAtom) with Alloc
        ensures self.view() == old(self).view().insert(atom)
    {
        let _ = self.insert_changed(atom);
    }

    /// Joins every loan atom from `other` into `self` (`self = self ∪ other`),
    /// returning `true` iff at least one new atom was added.
    pub fn union_changed(&mut self, other: &LoanSet) -> (changed: bool) with Alloc
        ensures self.view() == old(self).view().union(other.view())
    {
        let mut changed = false;
        let n = other.atoms.len();
        let mut i: usize = 0usize;
        while i < n
            invariant i <= n
            invariant self.view()
                == old(self).view().union(loan_atoms_to_set(other.atoms.view().subrange(0, i as Nat)))
            decreases n - i
        {
            if self.insert_changed(other.atoms[i]) {
                changed = true;
            }
            i += 1usize;
        }
        changed
    }

    /// Joins every loan atom from `other` into `self` (`self = self ∪ other`).
    pub fn union_with(&mut self, other: &LoanSet) with Alloc
        ensures self.view() == old(self).view().union(other.view())
    {
        let _ = self.union_changed(other);
    }

    /// Tests whether `self ⊆ superset`.
    pub fn is_subset_of(&self, superset: &LoanSet) -> (sub: bool)
        ensures sub == self.view().subset(superset.view())
    {
        let n = self.atoms.len();
        let mut i: usize = 0usize;
        while i < n
            invariant i <= n
            invariant forall j in 0usize..i { superset.view().contains(self.atoms[j]) }
            decreases n - i
        {
            if !superset.contains(self.atoms[i]) {
                ghost loan_atoms_to_set_mem(self.atoms.view(), self.atoms[i]);
                return false;
            }
            i += 1usize;
        }
        true
    }

    /// Returns the first `LoanAtom::Local(id)` in `self`, if any.
    pub fn first_local_loan(&self) -> (id: Option<LoanId>)
        ensures match id {
            Option::Some(lid) => self.view().contains(LoanAtom::Local(lid)),
            Option::None => true,
        }
    {
        let n = self.atoms.len();
        let mut i: usize = 0usize;
        while i < n
            invariant i <= n
            decreases n - i
        {
            match self.atoms[i] {
                LoanAtom::Local(lid) => {
                    ghost loan_atoms_to_set_mem(self.atoms.view(), LoanAtom::Local(lid));
                    return Option::Some(lid);
                }
                LoanAtom::ParamRef(_) | LoanAtom::ParamCarried(_) => {}
            }
            i += 1usize;
        }
        Option::None
    }

    /// Returns the first `LoanAtom::ParamRef(p)` in `self` that is absent from `allowed`, if any.
    pub fn first_disallowed_param(&self, allowed: &LoanSet) -> Option<LoanAtom> {
        let n = self.atoms.len();
        let mut i: usize = 0usize;
        while i < n
            invariant i <= n
            decreases n - i
        {
            let a = self.atoms[i];
            if !allowed.contains(a) {
                return Option::Some(a);
            }
            i += 1usize;
        }
        Option::None
    }
}

// ---- Fallback Lifetime Graph, Loan Constraints & Solver Output --------------------------------------

/// Origin metadata recorded for each local `LoanId` (used by `borrow.tl` to detect conflicts).
pub struct LocalLoanOrigin {
    /// Identifier of this shared borrow.
    pub id: LoanId,
    /// Root local variable borrowed by `&place`.
    pub root_local: LocalId,
    /// Field projection indices along the borrowed place (empty for whole local).
    pub field_path: Vec<u32>,
    /// Expression site where `&place` was created.
    pub expr: ExprId,
    /// Source span of `&place`.
    pub span: Span,
}

/// Outlives constraint `'longer: 'shorter` used only under `LoanMode::NamedFallback`.
#[derive(Copy, Eq)]
pub struct OutlivesConstraint {
    pub longer: LifetimeId,
    pub shorter: LifetimeId,
    pub span: Span,
}

/// Constraint generated during loan-set inference over a function body.
pub enum LoanConstraint {
    /// Subset flow `sub ⊆ sup` (assignment, call arg, branch merge, struct field pack).
    Subset { sub: LoanVarId, sup: LoanVarId, span: Span },
    /// Injects a concrete `LoanAtom` into `var`.
    AddAtom { var: LoanVarId, atom: LoanAtom, span: Span },
    /// Verifies that returned value's loan set is contained within the signature's declared/default
    /// return loan set (and never leaks a `LoanAtom::Local(_)` out of the function).
    ReturnCheck { actual: LoanVarId, span: Span },
}

/// Resolved loan signature for one function, method, or effect operation.
pub struct FnLoanSig {
    pub def: DefId,
    /// `true` if the signature carries an explicit `from ..` clause.
    pub has_explicit_from: bool,
    /// `true` if the return type carries at least one `&T` (directly or inside a struct/enum/tuple).
    pub returns_loans: bool,
    /// Allowed return loan set (either explicit `from`, `&self`/`&mut self` default, or param union).
    pub return_loans: LoanSet,
    /// Per-parameter loan contribution metadata.
    pub param_contribs: Vec<ParamLoanContribution>,
}

impl FnLoanSig {
    /// Deeply clones `self` for cross-crate `ExternOwnershipMap` caching.
    pub fn clone_sig(&self) -> FnLoanSig with Alloc {
        let mut contribs: Vec<ParamLoanContribution> = Vec::with_capacity(self.param_contribs.len());
        for i in 0usize..self.param_contribs.len() {
            contribs.push(self.param_contribs[i]);
        }
        FnLoanSig {
            def: self.def,
            has_explicit_from: self.has_explicit_from,
            returns_loans: self.returns_loans,
            return_loans: self.return_loans.clone_set(),
            param_contribs: contribs,
        }
    }
}

/// Cross-crate ownership, loan-carrying, static-effect, and method-signature metadata
/// shared by `LoanSolver` and `BorrowChecker` (`compiler/front/loans.tl`).
pub struct ExternOwnershipMap {
    /// External ADTs that unconditionally implement `Copy` (non-generic `Copy` structs/enums,
    /// or generic handles whose `impl<T> Copy` carries no `T: Copy` bound).
    pub copy_defs: HashMap<DefId, bool>,
    /// External generic ADTs that conditionally implement `Copy` iff all their type arguments
    /// are `Copy` (e.g. `impl<T: Copy> Copy for Option<T>`, `#[derive(Copy)]` generic ADTs).
    pub conditional_copy_defs: HashMap<DefId, bool>,
    /// External `ghost struct` / `ghost enum` definitions (always `Copy` unless linear).
    pub ghost_defs: HashMap<DefId, bool>,
    /// External `linear struct` / `linear enum` / `PointsTo*` definitions (always `Linear`).
    pub linear_defs: HashMap<DefId, bool>,
    /// External ADTs whose fields hold `&` (view-holding structs/enums).
    pub adt_carries_loans: HashMap<DefId, bool>,
    /// External static effects (`Alloc`, `World`, or manifest-static effects).
    pub static_effect_defs: HashMap<DefId, bool>,
    /// External method receiver passing modes (`ByValue`, `SharedRef`, `MutRef`).
    pub fn_self_passing: HashMap<DefId, ParamPassing>,
    /// External function/method `FnLoanSig` summaries.
    pub fn_loan_sigs: HashMap<DefId, FnLoanSig>,
    /// Resolved `DefId` of the `#[lang("copy")]` trait when known.
    pub copy_trait_def: Option<DefId>,
}

/// Checks whether generic parameters or `where` predicates of an `impl Copy` constrain any type
/// parameter with a trait bound (indicating conditional `impl<T: Copy> Copy for Adt<T>` rather
/// than an unconditional handle `impl<T> Copy for Id<T>`).
fn impl_has_conditional_copy_bound(
    generics: &[GenericParamAst],
    where_preds: &[WherePredAst],
) -> bool {
    let mut has_type_param = false;
    for i in 0usize..generics.len() {
        match &generics[i] {
            GenericParamAst::Type { bounds, .. } => {
                has_type_param = true;
                for b in 0usize..bounds.len() {
                    match &bounds[b] {
                        BoundAst::Trait { .. } => return true,
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }
    if !has_type_param {
        return false;
    }
    for i in 0usize..where_preds.len() {
        match &where_preds[i] {
            WherePredAst::Bound { bounds, .. } => {
                for b in 0usize..bounds.len() {
                    match &bounds[b] {
                        BoundAst::Trait { .. } => return true,
                        _ => {}
                    }
                }
            }
            WherePredAst::Splice(_) => {}
        }
    }
    false
}

impl ExternOwnershipMap {
    /// Creates an empty `ExternOwnershipMap`.
    pub fn new() -> ExternOwnershipMap with Alloc {
        ExternOwnershipMap {
            copy_defs: HashMap::new(),
            conditional_copy_defs: HashMap::new(),
            ghost_defs: HashMap::new(),
            linear_defs: HashMap::new(),
            adt_carries_loans: HashMap::new(),
            static_effect_defs: HashMap::new(),
            fn_self_passing: HashMap::new(),
            fn_loan_sigs: HashMap::new(),
            copy_trait_def: Option::None,
        }
    }

    /// Registers an external ADT `def` as unconditionally `Copy`.
    pub fn register_copy(&mut self, def: DefId) with Alloc {
        let _ = self.copy_defs.insert(def, true);
    }

    /// Registers an external generic ADT `def` as conditionally `Copy` (iff all type args are `Copy`).
    pub fn register_conditional_copy(&mut self, def: DefId) with Alloc {
        let _ = self.conditional_copy_defs.insert(def, true);
    }

    /// Registers an external ADT `def` as `ghost` (`Copy` unless linear).
    pub fn register_ghost(&mut self, def: DefId) with Alloc {
        let _ = self.ghost_defs.insert(def, true);
    }

    /// Registers an external ADT `def` as `linear` (`?Discard`).
    pub fn register_linear(&mut self, def: DefId) with Alloc {
        let _ = self.linear_defs.insert(def, true);
    }

    /// Registers whether an external ADT `def` carries shared loans in its fields.
    pub fn register_adt_carries_loans(&mut self, def: DefId, carries: bool) with Alloc {
        let _ = self.adt_carries_loans.insert(def, carries);
    }

    /// Registers an external effect `def` as static (e.g. `Alloc`, `World`).
    pub fn register_static_effect(&mut self, def: DefId) with Alloc {
        let _ = self.static_effect_defs.insert(def, true);
    }

    /// Registers the receiver passing mode of an external method `def`.
    pub fn register_fn_self_passing(&mut self, def: DefId, passing: ParamPassing) with Alloc {
        let _ = self.fn_self_passing.insert(def, passing);
    }

    /// Registers an external function/method `FnLoanSig`.
    pub fn register_fn_loan_sig(&mut self, sig: FnLoanSig) with Alloc {
        let def = sig.def;
        let _ = self.fn_loan_sigs.insert(def, sig);
    }

    /// Records all ownership, loan-carrying, static-effect, and function-signature facts
    /// from one checked crate/file-group into `self` in O(items + defs + sigs).
    pub fn record_crate_results(
        &mut self,
        ast: &AstArena,
        res_map: &ResolveMap,
        types: &TypeTable,
        loans: &LoanTable,
    ) with Alloc {
        if self.copy_trait_def.is_none() {
            self.copy_trait_def = res_map.lang_item("copy");
        }
        let copy_trait = self.copy_trait_def;

        // 1. Linear, ghost, and static-effect metadata from `res_map.defs`.
        for i in 0usize..res_map.defs.len() {
            let info = &res_map.defs[i];
            let mut is_lin = info.is_linear;
            let mut is_static_eff = false;
            match &info.lang_key {
                Option::Some(k) => {
                    let ks = k.as_str();
                    if ks == "points_to" || ks == "points_to_array" || ks == "points_to_bytes" {
                        is_lin = true;
                    }
                    if ks == "alloc" || ks == "world" {
                        is_static_eff = true;
                    }
                }
                Option::None => {}
            }
            if info.name.as_str() == "Alloc" || info.name.as_str() == "World" {
                is_static_eff = true;
            }
            if is_lin {
                let _ = self.linear_defs.insert(info.id, true);
            } else if info.is_ghost {
                let _ = self.ghost_defs.insert(info.id, true);
            }
            if is_static_eff {
                let _ = self.static_effect_defs.insert(info.id, true);
            }
        }

        // 2. Classify local `Copy` ADTs into unconditional (`copy_defs`) vs conditional
        //    (`conditional_copy_defs`, e.g. `Option<T>`, `Result<T, E>`, `#[derive(Copy)]` generics).
        let mut generic_adts: HashMap<DefId, bool> = HashMap::new();
        let mut explicit_uncond_copy: HashMap<DefId, bool> = HashMap::new();
        let mut explicit_cond_copy: HashMap<DefId, bool> = HashMap::new();
        let items_slice = ast.items.as_slice();
        for i in 0usize..items_slice.len() {
            let iid = Id::from_raw(u32::truncate(i));
            match &items_slice[i].kind {
                ItemKind::Struct(s) => {
                    let mut has_tp = false;
                    for g in 0usize..s.generics.len() {
                        match &s.generics[g] {
                            GenericParamAst::Type { .. } => {
                                has_tp = true;
                            }
                            _ => {}
                        }
                    }
                    if has_tp {
                        match res_map.item_defs.get(&iid) {
                            Option::Some(d) => {
                                let _ = generic_adts.insert(*d, true);
                            }
                            Option::None => {}
                        }
                    }
                }
                ItemKind::Enum(e) => {
                    let mut has_tp = false;
                    for g in 0usize..e.generics.len() {
                        match &e.generics[g] {
                            GenericParamAst::Type { .. } => {
                                has_tp = true;
                            }
                            _ => {}
                        }
                    }
                    if has_tp {
                        match res_map.item_defs.get(&iid) {
                            Option::Some(d) => {
                                let _ = generic_adts.insert(*d, true);
                            }
                            Option::None => {}
                        }
                    }
                }
                ItemKind::Impl(im) => match (im.trait_ty, copy_trait) {
                    (Option::Some(tt), Option::Some(cd)) => match res_map.type_res.get(&tt) {
                        Option::Some(Resolution::Def(_, tdef)) => {
                            if *tdef == cd {
                                match res_map.type_res.get(&im.self_ty) {
                                    Option::Some(Resolution::Def(_, sd)) => {
                                        if impl_has_conditional_copy_bound(
                                            im.generics.as_slice(),
                                            im.where_preds.as_slice(),
                                        ) {
                                            let _ = explicit_cond_copy.insert(*sd, true);
                                        } else {
                                            let _ = explicit_uncond_copy.insert(*sd, true);
                                        }
                                    }
                                    _ => {}
                                }
                            }
                        }
                        _ => {}
                    },
                    _ => {}
                },
                _ => {}
            }
        }
        types.copy_defs.for_each(|def, is_copy| {
            if *is_copy {
                if explicit_uncond_copy.contains_key(def) {
                    let _ = self.copy_defs.insert(*def, true);
                } else if explicit_cond_copy.contains_key(def) || generic_adts.contains_key(def) {
                    let _ = self.conditional_copy_defs.insert(*def, true);
                } else {
                    let _ = self.copy_defs.insert(*def, true);
                }
            }
        });

        // 3. View-holding ADTs, method receiver passing modes, and loan signatures.
        loans.adt_carries_loans.for_each(|def, carries| {
            if *carries {
                let _ = self.adt_carries_loans.insert(*def, true);
            }
        });
        types.fn_sigs.for_each(|def, sig| {
            let passing = if sig.has_self_mut_ref {
                ParamPassing::MutRef
            } else if sig.has_self_ref {
                ParamPassing::SharedRef
            } else {
                ParamPassing::ByValue
            };
            let _ = self.fn_self_passing.insert(*def, passing);
        });
        loans.fn_sigs.for_each(|def, sig| {
            let _ = self.fn_loan_sigs.insert(*def, sig.clone_sig());
        });
    }
}

/// loan-inference adoption measurement counters (43 view-holding fields, 64 view-returning fns).
#[derive(Copy, Eq)]
pub struct LoanMeasurementStats {
    pub view_holding_fields: u32,
    pub view_returning_fns: u32,
    pub accepted_by_inferred: u32,
    pub rejected_by_inferred: u32,
}

/// Complete loan-solving output consumed by `borrow.tl`.
pub struct LoanTable {
    /// Active mode (`InferredLoanSet` or `NamedFallback`).
    pub mode: LoanMode,
    /// Per-function resolved return loan signatures.
    pub fn_sigs: HashMap<DefId, FnLoanSig>,
    /// ADT definitions in this crate known to carry shared loans (`&`).
    pub adt_carries_loans: HashMap<DefId, bool>,
    /// Local shared-borrow origins indexed by `LoanId::index()`.
    pub local_loans: Vec<LocalLoanOrigin>,
    /// Solved loan sets per expression holding a `&`-carrying value.
    pub expr_loans: HashMap<ExprId, LoanSet>,
    /// Solved loan sets per local variable holding a `&`-carrying value.
    pub local_var_loans: HashMap<LocalId, LoanSet>,
    /// Named-lifetime outlives constraints (populated only under `LoanMode::NamedFallback`).
    pub fallback_outlives: Vec<OutlivesConstraint>,
    /// loan-inference adoption telemetry counters.
    pub stats: LoanMeasurementStats,
}

// ---- Private Diagnostic & Dataflow Helpers ----------------------------------------------------------

/// Converts a byte-offset `Span` into a `door::types::SourceSpan` placeholder for diagnostics.
fn span_to_source_span(sp: Span) -> SourceSpan {
    let len = if sp.hi >= sp.lo { sp.hi - sp.lo } else { 0u32 };
    let line = if sp.file.index() < u32::MAX { sp.file.index() + 1u32 } else { u32::MAX };
    let col = if sp.lo < u32::MAX { sp.lo + 1u32 } else { u32::MAX };
    SourceSpan {
        file: Digest::ZERO,
        line,
        col,
        len,
    }
}

/// Reports a structured loan-inference diagnostic through `Diag`.
fn report_loan_error(code: &str, msg: &str, sp: Span, help: Option<&str>) with Diag + Alloc {
    let help_str = match help {
        Option::Some(h) => Option::Some(String::from_str(h)),
        Option::None => Option::None,
    };
    Diag::report(DoorDiag {
        code: String::from_str(code),
        severity: DiagSeverity::Error,
        message: String::from_str(msg),
        span: Option::Some(span_to_source_span(sp)),
        obligation: Option::None,
        help: help_str,
    });
}

/// Decomposes a parameter `TyId` into its `ParamPassing` mode and inner referent type.
fn classify_param_ty(
    param_ty: TyId,
    is_self_ref: bool,
    is_self_mut_ref: bool,
    types: &TypeTable,
) -> (ParamPassing, TyId) {
    match types.arena.tys.get(param_ty) {
        Option::Some(ty_node) => match &ty_node.kind {
            TyKind::Ref { is_mut, inner, .. } => {
                if *is_mut {
                    (ParamPassing::MutRef, *inner)
                } else {
                    (ParamPassing::SharedRef, *inner)
                }
            }
            _ => {
                if is_self_mut_ref {
                    (ParamPassing::MutRef, param_ty)
                } else if is_self_ref {
                    (ParamPassing::SharedRef, param_ty)
                } else {
                    (ParamPassing::ByValue, param_ty)
                }
            }
        },
        Option::None => {
            if is_self_mut_ref {
                (ParamPassing::MutRef, param_ty)
            } else if is_self_ref {
                (ParamPassing::SharedRef, param_ty)
            } else {
                (ParamPassing::ByValue, param_ty)
            }
        }
    }
}

/// Checks whether a syntactic `TypeAst` holds a shared borrow `&T` (directly or transitively
/// through ADTs recorded in `adt_carries` or `ext.adt_carries_loans`).
fn ast_type_carries_loans(
    ty_id: TypeId,
    ast: &AstArena,
    res_map: &ResolveMap,
    adt_carries: &HashMap<DefId, bool>,
    ext_adt_carries: &HashMap<DefId, bool>,
    depth: usize,
) -> bool
    decreases depth
{
    if depth == 0usize {
        return false;
    }
    let next_depth = depth - 1usize;
    match ast.types.get(ty_id) {
        Option::None => false,
        Option::Some(ty_ast) => match &ty_ast.kind {
            TypeKind::Ref { is_mut, label, inner } => {
                if !(*is_mut) {
                    if label.is_none() {
                        true
                    } else {
                        ast_type_carries_loans(
                            *inner,
                            ast,
                            res_map,
                            adt_carries,
                            ext_adt_carries,
                            next_depth,
                        )
                    }
                } else {
                    ast_type_carries_loans(
                        *inner,
                        ast,
                        res_map,
                        adt_carries,
                        ext_adt_carries,
                        next_depth,
                    )
                }
            }
            TypeKind::Tuple(elems) => {
                for i in 0usize..elems.len() {
                    if ast_type_carries_loans(
                        elems[i],
                        ast,
                        res_map,
                        adt_carries,
                        ext_adt_carries,
                        next_depth,
                    ) {
                        return true;
                    }
                }
                false
            }
            TypeKind::Slice(elem) | TypeKind::Array(elem, _) => {
                ast_type_carries_loans(
                    *elem,
                    ast,
                    res_map,
                    adt_carries,
                    ext_adt_carries,
                    next_depth,
                )
            }
            TypeKind::Path { path, .. } => {
                if type_path_args_carry_loans(
                    path,
                    ast,
                    res_map,
                    adt_carries,
                    ext_adt_carries,
                    next_depth,
                ) {
                    return true;
                }
                match res_map.type_res.get(&ty_id) {
                    Option::Some(Resolution::Def(_, def)) => {
                        match adt_carries.get(def) {
                            Option::Some(true) => return true,
                            _ => {}
                        }
                        match ext_adt_carries.get(def) {
                            Option::Some(flag) => *flag,
                            Option::None => false,
                        }
                    }
                    _ => false,
                }
            }
            TypeKind::QualPath(qp) => {
                ast_type_carries_loans(
                    qp.self_ty,
                    ast,
                    res_map,
                    adt_carries,
                    ext_adt_carries,
                    next_depth,
                )
            }
            TypeKind::RawPtr { .. }
            | TypeKind::Never
            | TypeKind::Infer
            | TypeKind::ImplTrait(_)
            | TypeKind::GhostFn { .. }
            | TypeKind::Splice(_)
            | TypeKind::Error => false,
        },
    }
}

/// Checks whether any generic type argument on a `TypePathAst` carries shared loans.
fn type_path_args_carry_loans(
    path: &TypePathAst,
    ast: &AstArena,
    res_map: &ResolveMap,
    adt_carries: &HashMap<DefId, bool>,
    ext_adt_carries: &HashMap<DefId, bool>,
    depth: usize,
) -> bool
    decreases depth
{
    if depth == 0usize {
        return false;
    }
    let next_depth = depth - 1usize;
    for s in 0usize..path.segs.len() {
        match &path.segs[s].args {
            Option::Some(args) => {
                for a in 0usize..args.len() {
                    match &args[a] {
                        GenericArgAst::TypeOrRow(tys, _) => {
                            for t in 0usize..tys.len() {
                                if ast_type_carries_loans(
                                    tys[t],
                                    ast,
                                    res_map,
                                    adt_carries,
                                    ext_adt_carries,
                                    next_depth,
                                ) {
                                    return true;
                                }
                            }
                        }
                        GenericArgAst::Assoc { rhs, .. } => {
                            for t in 0usize..rhs.len() {
                                if ast_type_carries_loans(
                                    rhs[t],
                                    ast,
                                    res_map,
                                    adt_carries,
                                    ext_adt_carries,
                                    next_depth,
                                ) {
                                    return true;
                                }
                            }
                        }
                        GenericArgAst::Const(_) | GenericArgAst::Label(_) => {}
                    }
                }
            }
            Option::None => {}
        }
    }
    false
}

/// Checks whether a struct body's fields carry loans and counts how many fields hold views.
fn struct_body_loan_scan(
    body: &StructBodyAst,
    ast: &AstArena,
    res_map: &ResolveMap,
    adt_carries: &HashMap<DefId, bool>,
    ext_adt_carries: &HashMap<DefId, bool>,
    depth: usize,
) -> (bool, u32) {
    let mut carries = false;
    let mut view_fields: u32 = 0u32;
    match body {
        StructBodyAst::Record(fields) => {
            for i in 0usize..fields.len() {
                match &fields[i] {
                    FieldDeclAst::Field { ty, .. } => {
                        if ast_type_carries_loans(
                            *ty,
                            ast,
                            res_map,
                            adt_carries,
                            ext_adt_carries,
                            depth,
                        ) {
                            carries = true;
                            if view_fields < u32::MAX {
                                view_fields += 1u32;
                            }
                        }
                    }
                    FieldDeclAst::Splice(_) => {}
                }
            }
        }
        StructBodyAst::Tuple(fields) => {
            for i in 0usize..fields.len() {
                if ast_type_carries_loans(
                    fields[i].ty,
                    ast,
                    res_map,
                    adt_carries,
                    ext_adt_carries,
                    depth,
                ) {
                    carries = true;
                    if view_fields < u32::MAX {
                        view_fields += 1u32;
                    }
                }
            }
        }
        StructBodyAst::Unit => {}
    }
    (carries, view_fields)
}

/// Checks whether an enum's variant fields carry loans and counts view-holding fields.
fn enum_loan_scan(
    en: &EnumItem,
    ast: &AstArena,
    res_map: &ResolveMap,
    adt_carries: &HashMap<DefId, bool>,
    ext_adt_carries: &HashMap<DefId, bool>,
    depth: usize,
) -> (bool, u32) {
    let mut carries = false;
    let mut view_fields: u32 = 0u32;
    for i in 0usize..en.variants.len() {
        let (vc, vf) = struct_body_loan_scan(
            &en.variants[i].body,
            ast,
            res_map,
            adt_carries,
            ext_adt_carries,
            depth,
        );
        if vc {
            carries = true;
        }
        if view_fields <= u32::MAX - vf {
            view_fields += vf;
        }
    }
    (carries, view_fields)
}

/// Collects all `ItemId`s of `Struct` and `Enum` declarations in `files` (recursing into inline mods).
fn collect_adt_items(
    items: &[ItemId],
    ast: &AstArena,
    out: &mut Vec<ItemId>,
    depth: usize,
) with Alloc
    decreases depth
{
    if depth == 0usize {
        return;
    }
    let next_depth = depth - 1usize;
    for i in 0usize..items.len() {
        let item_id = items[i];
        match ast.items.get(item_id) {
            Option::Some(item) => match &item.kind {
                ItemKind::Struct(_) | ItemKind::Enum(_) => {
                    out.push(item_id);
                }
                ItemKind::Mod(m) => match &m.inline_body {
                    Option::Some(body) => {
                        let mut sub: Vec<ItemId> = Vec::new();
                        for k in 0u32..body.items.len() {
                            sub.push(body.items.at(k));
                        }
                        collect_adt_items(sub.as_slice(), ast, out, next_depth);
                    }
                    Option::None => {}
                },
                _ => {}
            },
            Option::None => {}
        }
    }
}

/// Records the root `LocalId` and field projection path (if any) for a borrowed place `&place`.
fn extract_place_origin(
    expr_id: ExprId,
    ast: &AstArena,
    res_map: &ResolveMap,
    field_path: &mut Vec<u32>,
    depth: usize,
) -> Option<LocalId> with Alloc
    decreases depth
{
    if depth == 0usize {
        return Option::None;
    }
    let next_depth = depth - 1usize;
    match ast.exprs.get(expr_id) {
        Option::None => Option::None,
        Option::Some(expr) => match &expr.kind {
            ExprKind::Path(_) => match res_map.expr_res.get(&expr_id) {
                Option::Some(Resolution::Local(lid)) => Option::Some(*lid),
                _ => Option::None,
            },
            ExprKind::TupleIndex { base, index, .. } => {
                let root = extract_place_origin(*base, ast, res_map, field_path, next_depth);
                if root.is_some() {
                    field_path.push(*index);
                }
                root
            }
            ExprKind::Field { base, member, .. } => {
                let root = extract_place_origin(*base, ast, res_map, field_path, next_depth);
                if root.is_some() {
                    // Use resolved field DefId index if present, otherwise deterministic span hash.
                    let field_idx = match res_map.expr_res.get(&expr_id) {
                        Option::Some(Resolution::Def(_, def)) => def.index,
                        _ => member.lo,
                    };
                    field_path.push(field_idx);
                }
                root
            }
            ExprKind::Index { base, .. } => {
                // Indexing borrows the collection itself (conservative whole-container loan).
                extract_place_origin(*base, ast, res_map, field_path, next_depth)
            }
            ExprKind::Unary { op: UnOp::Deref, operand } => {
                extract_place_origin(*operand, ast, res_map, field_path, next_depth)
            }
            _ => Option::None,
        },
    }
}

/// Checks whether semantic type `ty` is a shared reference `&T` (as opposed to `&mut T` or value).
fn ty_is_shared_ref(ty: TyId, types: &TypeTable) -> bool {
    match types.arena.tys.get(ty) {
        Option::Some(node) => match &node.kind {
            TyKind::Ref { is_mut, .. } => !(*is_mut),
            _ => false,
        },
        Option::None => false,
    }
}

/// Checks whether semantic type `ty` is a raw pointer `*const T` or `*mut T`.
fn ty_is_raw_ptr(ty: TyId, types: &TypeTable) -> bool {
    match types.arena.tys.get(ty) {
        Option::Some(node) => match &node.kind {
            TyKind::RawPtr { .. } => true,
            _ => false,
        },
        Option::None => false,
    }
}

/// Checks whether semantic type `ty` is an unresolved inference variable `TyKind::Infer(_)`.
fn ty_is_infer(ty: TyId, types: &TypeTable) -> bool {
    match types.arena.tys.get(ty) {
        Option::Some(node) => match &node.kind {
            TyKind::Infer(_) => true,
            _ => false,
        },
        Option::None => true,
    }
}

/// Checks whether semantic type `ty` is a bare generic type parameter `TyKind::Param { .. }`.
fn ty_is_param(ty: TyId, types: &TypeTable) -> bool {
    match types.arena.tys.get(ty) {
        Option::Some(node) => match &node.kind {
            TyKind::Param { .. } => true,
            _ => false,
        },
        Option::None => false,
    }
}

/// Checks whether expression `expr_id` has semantic type `&T` (shared ref) or refers to a local
/// known in `ctx.shared_ref_locals` to hold a shared reference.
fn expr_is_shared_ref_ty(expr_id: ExprId, types: &TypeTable) -> bool {
    match types.expr_tys.get(&expr_id) {
        Option::Some(ty) => ty_is_shared_ref(*ty, types),
        Option::None => false,
    }
}

/// Checks whether expression `expr_id` has semantic type `*const T` or `*mut T`.
fn expr_is_raw_ptr_ty(expr_id: ExprId, types: &TypeTable) -> bool {
    match types.expr_tys.get(&expr_id) {
        Option::Some(ty) => ty_is_raw_ptr(*ty, types),
        Option::None => false,
    }
}

/// Checks whether `expr_id` is a shared reference either by semantic type, syntactic `&e`,
/// or local shared-ref tracking (`ctx.shared_ref_locals`).
fn expr_is_shared_ref_in_ctx(
    expr_id: ExprId,
    ast: &AstArena,
    res_map: &ResolveMap,
    types: &TypeTable,
    ctx: &FnLoanCtx,
) -> bool {
    if expr_is_shared_ref_ty(expr_id, types) {
        return true;
    }
    match ast.exprs.get(expr_id) {
        Option::Some(e) => match &e.kind {
            ExprKind::Unary { op: UnOp::Ref, .. } => return true,
            ExprKind::Path(_) => match res_map.expr_res.get(&expr_id) {
                Option::Some(Resolution::Local(lid)) => {
                    if ctx.shared_ref_locals.contains_key(lid)
                        || ctx.param_carried_vars.contains_key(lid)
                    {
                        return true;
                    }
                    match types.local_tys.get(lid) {
                        Option::Some(lt) => ty_is_shared_ref(*lt, types),
                        Option::None => false,
                    }
                }
                _ => false,
            },
            _ => false,
        },
        Option::None => false,
    }
}

/// Walks a place expression (`x.f`, `x.0`, `x[i]`, `*x`) looking for the outermost prefix
/// expression that is a shared reference `&T` (e.g. `self.src` in `&self.src[lo..hi]`,
/// `it` in `&it.kind`, `imp` in `&imp.members[mi].kind`, `ast` in `ast.items.get(...)`).
/// Reborrowing through any shared reference `&T` inherits that reference's loan set without
/// allocating a fresh `LocalLoanOrigin` on the local binding holding the pointer.
fn find_reborrowed_shared_ref_expr(
    place_expr: ExprId,
    ast: &AstArena,
    res_map: &ResolveMap,
    types: &TypeTable,
    ctx: &FnLoanCtx,
    depth: usize,
) -> Option<ExprId>
    decreases depth
{
    if depth == 0usize {
        return Option::None;
    }
    let next_depth = depth - 1usize;
    match ast.exprs.get(place_expr) {
        Option::None => Option::None,
        Option::Some(expr) => match &expr.kind {
            ExprKind::Field { base, .. }
            | ExprKind::TupleIndex { base, .. }
            | ExprKind::Index { base, .. } => {
                if expr_is_shared_ref_in_ctx(*base, ast, res_map, types, ctx) {
                    Option::Some(*base)
                } else {
                    find_reborrowed_shared_ref_expr(*base, ast, res_map, types, ctx, next_depth)
                }
            }
            ExprKind::Unary { op: UnOp::Deref, operand } => {
                if expr_is_shared_ref_in_ctx(*operand, ast, res_map, types, ctx) {
                    Option::Some(*operand)
                } else {
                    find_reborrowed_shared_ref_expr(*operand, ast, res_map, types, ctx, next_depth)
                }
            }
            _ => Option::None,
        },
    }
}

/// Collects all `LocalId`s bound by pattern `pat_id` via `res_map.pat_res`.
fn collect_pat_locals(
    pat_id: PatId,
    ast: &AstArena,
    res_map: &ResolveMap,
    out: &mut Vec<LocalId>,
    depth: usize,
) with Alloc
    decreases depth
{
    if depth == 0usize {
        return;
    }
    let next_depth = depth - 1usize;
    match res_map.pat_res.get(&pat_id) {
        Option::Some(Resolution::Local(lid)) => {
            out.push(*lid);
        }
        _ => {}
    }
    match ast.pats.get(pat_id) {
        Option::None => {}
        Option::Some(pat) => match &pat.kind {
            PatKind::Ident { subpat, .. } => match subpat {
                Option::Some(sp) => collect_pat_locals(*sp, ast, res_map, out, next_depth),
                Option::None => {}
            },
            PatKind::Ref { inner, .. } => {
                collect_pat_locals(*inner, ast, res_map, out, next_depth);
            }
            PatKind::Tuple(elems) | PatKind::Slice(elems) | PatKind::TupleStruct { elems, .. } => {
                for i in 0usize..elems.len() {
                    match &elems[i] {
                        PatElem::Pat { pat: ep, .. } => {
                            collect_pat_locals(*ep, ast, res_map, out, next_depth);
                        }
                        PatElem::Rest { .. } => {}
                    }
                }
            }
            PatKind::Struct { fields, .. } => {
                for i in 0usize..fields.len() {
                    match &fields[i] {
                        FieldPatAst::Field { pat: fpat, .. } => match fpat {
                            Option::Some(fp) => collect_pat_locals(*fp, ast, res_map, out, next_depth),
                            Option::None => {}
                        },
                        FieldPatAst::Splice(_) => {}
                    }
                }
            }
            PatKind::Or(alts) => {
                for i in 0usize..alts.len() {
                    collect_pat_locals(alts[i], ast, res_map, out, next_depth);
                }
            }
            PatKind::Wild
            | PatKind::Lit(_)
            | PatKind::Range { .. }
            | PatKind::Path(_)
            | PatKind::Splice(_)
            | PatKind::Error => {}
        },
    }
}

/// Extracts parameter name spans from `ParamsAst` for matching `from p` clauses.
fn extract_param_spans(params: &ParamsAst, ast: &AstArena) -> Vec<(bool, Span)> with Alloc {
    let mut out: Vec<(bool, Span)> = Vec::new();
    match params.self_param {
        Option::Some(sp) => {
            out.push((true, sp.span));
        }
        Option::None => {}
    }
    for i in 0usize..params.params.len() {
        let p = &params.params[i];
        let name_sp = match ast.pats.get(p.pat) {
            Option::Some(pat) => match &pat.kind {
                PatKind::Ident { name, .. } => *name,
                _ => p.span,
            },
            Option::None => p.span,
        };
        out.push((false, name_sp));
    }
    out
}

/// Per-function intraprocedural loan constraint generation context.
struct FnLoanCtx {
    /// Loan variable for each local binding (parameter, `let`, pattern binder).
    local_vars: HashMap<LocalId, LoanVarId>,
    /// Carried-only loan variable for each `&T` parameter (holds `ParamCarried(p)` without `ParamRef(p)`).
    param_carried_vars: HashMap<LocalId, LoanVarId>,
    /// Locals known to hold a shared reference `&T` (by semantic type or match-ergonomics through `&`).
    shared_ref_locals: HashMap<LocalId, bool>,
    /// `true` iff the current function's return type carries loans (gating `ReturnCheck`).
    returns_loans: bool,
    /// Loan variable assigned to each expression.
    expr_vars: HashMap<ExprId, LoanVarId>,
    /// Ordered list of `(LocalId, LoanVarId)` pairs for deterministic output export.
    local_list: Vec<(LocalId, LoanVarId)>,
    /// Ordered list of `(ExprId, LoanVarId)` pairs for deterministic output export.
    expr_list: Vec<(ExprId, LoanVarId)>,
    /// Stack of enclosing loop result loan variables for `break value` flow.
    loop_break_vars: Vec<LoanVarId>,
}

impl FnLoanCtx {
    fn new(returns_loans: bool) -> FnLoanCtx with Alloc {
        FnLoanCtx {
            local_vars: HashMap::new(),
            param_carried_vars: HashMap::new(),
            shared_ref_locals: HashMap::new(),
            returns_loans,
            expr_vars: HashMap::new(),
            local_list: Vec::new(),
            expr_list: Vec::new(),
            loop_break_vars: Vec::new(),
        }
    }
}

// ---- LoanSolver -------------------------------------------------------------------------------------

/// loan-set constraint generator and least-fixpoint solver.
pub struct LoanSolver {
    mode: LoanMode,
    next_loan: u32,
    next_var: u32,
    constraints: Vec<LoanConstraint>,
    adt_carries_loans: HashMap<DefId, bool>,
    from_param_indices: HashMap<DefId, Vec<(Span, u32)>>,
}

impl LoanSolver {
    /// Ghost view of the solver's operating mode (for `pub` contracts over private fields).
    pub ghost fn solver_mode(&self) -> LoanMode {
        self.mode
    }

    /// Ghost view of the number of allocated local loans.
    pub ghost fn loan_count(&self) -> u32 {
        self.next_loan
    }

    /// Ghost view of the number of accumulated loan constraints.
    pub ghost fn constraint_count(&self) -> usize {
        self.constraints.len()
    }

    /// Creates a new `LoanSolver` in `mode` (`LoanMode::InferredLoanSet` by default).
    pub fn new(mode: LoanMode) -> (s: LoanSolver) with Alloc
        ensures s.solver_mode() == mode && s.loan_count() == 0u32 && s.constraint_count() == 0usize
    {
        LoanSolver {
            mode,
            next_loan: 0u32,
            next_var: 0u32,
            constraints: Vec::new(),
            adt_carries_loans: HashMap::new(),
            from_param_indices: HashMap::new(),
        }
    }

    /// Registers a precomputed carried-loan flag for ADT `def` (used by drivers/tests).
    pub fn register_adt_carries_loans(&mut self, def: DefId, carries: bool) with Alloc {
        let _ = self.adt_carries_loans.insert(def, carries);
    }

    /// Registers an exact `(target_span -> param_index)` mapping for a `from p` source on `def`.
    pub fn register_from_source_param(&mut self, def: DefId, target: Span, param_idx: u32) with Alloc {
        if self.from_param_indices.contains_key(&def) {
            let _ = self.from_param_indices.update(&def, |entries| {
                entries.push((target, param_idx));
            });
        } else {
            let mut entries: Vec<(Span, u32)> = Vec::new();
            entries.push((target, param_idx));
            let _ = self.from_param_indices.insert(def, entries);
        }
    }

    /// Bounded recursive helper checking whether semantic type `ty` carries a shared borrow `&`,
    /// consulting both local `self.adt_carries_loans` and cross-crate `ext_adt_carries`.
    fn type_carries_loans_rec(
        &self,
        ty: TyId,
        types: &TypeTable,
        ext_adt_carries: Option<&HashMap<DefId, bool>>,
        depth: usize,
    ) -> bool
        decreases depth
    {
        if depth == 0usize {
            return false;
        }
        let next_depth = depth - 1usize;
        match types.arena.tys.get(ty) {
            Option::None => false,
            Option::Some(ty_node) => match &ty_node.kind {
                TyKind::Ref { is_mut, is_static, inner, .. } => {
                    if !(*is_mut) {
                        if !(*is_static) {
                            true
                        } else {
                            self.type_carries_loans_rec(*inner, types, ext_adt_carries, next_depth)
                        }
                    } else {
                        self.type_carries_loans_rec(*inner, types, ext_adt_carries, next_depth)
                    }
                }
                TyKind::Slice(elem) | TyKind::Array { elem, .. } => {
                    self.type_carries_loans_rec(*elem, types, ext_adt_carries, next_depth)
                }
                TyKind::Tuple(elems) => {
                    for i in 0usize..elems.len() {
                        if self.type_carries_loans_rec(
                            elems[i],
                            types,
                            ext_adt_carries,
                            next_depth,
                        ) {
                            return true;
                        }
                    }
                    false
                }
                TyKind::Adt { def, args } => {
                    match self.adt_carries_loans.get(def) {
                        Option::Some(carries) => {
                            if *carries {
                                return true;
                            }
                        }
                        Option::None => {}
                    }
                    match ext_adt_carries {
                        Option::Some(ext_map) => match ext_map.get(def) {
                            Option::Some(carries) => {
                                if *carries {
                                    return true;
                                }
                            }
                            Option::None => {}
                        },
                        Option::None => {}
                    }
                    for i in 0usize..args.len() {
                        match &args[i] {
                            GenericArgTy::Type(arg_ty) => {
                                if self.type_carries_loans_rec(
                                    *arg_ty,
                                    types,
                                    ext_adt_carries,
                                    next_depth,
                                ) {
                                    return true;
                                }
                            }
                            GenericArgTy::Const(_)
                            | GenericArgTy::Effect(_)
                            | GenericArgTy::Lifetime(_) => {}
                        }
                    }
                    false
                }
                TyKind::Closure { args, .. } => {
                    for i in 0usize..args.len() {
                        match &args[i] {
                            GenericArgTy::Type(arg_ty) => {
                                if self.type_carries_loans_rec(
                                    *arg_ty,
                                    types,
                                    ext_adt_carries,
                                    next_depth,
                                ) {
                                    return true;
                                }
                            }
                            GenericArgTy::Const(_)
                            | GenericArgTy::Effect(_)
                            | GenericArgTy::Lifetime(_) => {}
                        }
                    }
                    false
                }
                TyKind::ImplTrait { captured_generics, .. } => {
                    for i in 0usize..captured_generics.len() {
                        match &captured_generics[i] {
                            GenericArgTy::Type(arg_ty) => {
                                if self.type_carries_loans_rec(
                                    *arg_ty,
                                    types,
                                    ext_adt_carries,
                                    next_depth,
                                ) {
                                    return true;
                                }
                            }
                            GenericArgTy::Const(_)
                            | GenericArgTy::Effect(_)
                            | GenericArgTy::Lifetime(_) => {}
                        }
                    }
                    false
                }
                TyKind::AssocProj { self_ty, trait_ref, .. } => {
                    if self.type_carries_loans_rec(*self_ty, types, ext_adt_carries, next_depth) {
                        return true;
                    }
                    for i in 0usize..trait_ref.args.len() {
                        match &trait_ref.args[i] {
                            GenericArgTy::Type(arg_ty) => {
                                if self.type_carries_loans_rec(
                                    *arg_ty,
                                    types,
                                    ext_adt_carries,
                                    next_depth,
                                ) {
                                    return true;
                                }
                            }
                            GenericArgTy::Const(_)
                            | GenericArgTy::Effect(_)
                            | GenericArgTy::Lifetime(_) => {}
                        }
                    }
                    false
                }
                // A polymorphic generic parameter `T` may be instantiated with `&U` or a view struct.
                TyKind::Param { .. } => true,
                TyKind::Prim(_)
                | TyKind::Proof { .. }
                | TyKind::RawPtr { .. }
                | TyKind::GhostFn { .. }
                | TyKind::Infer(_)
                | TyKind::IntInfer { .. }
                | TyKind::Error => false,
            },
        }
    }

    /// Checks whether type `ty` carries a shared reference `&` (directly or transitively through
    /// struct/enum/tuple/array fields; structs carry the union over all their fields).
    pub fn type_carries_loans(&self, ty: TyId, types: &TypeTable) -> (carries: bool)
        ensures carries || !carries
    {
        let bound = types.arena.tys.len() + 1usize;
        self.type_carries_loans_rec(ty, types, Option::None, bound)
    }

    /// Checks whether type `ty` carries a concrete shared-borrow carrier (`&T` or an ADT whose own
    /// fields carry `&`, as opposed to carrying loans ONLY through opaque generic `TyKind::Param`s).
    /// By parametricity, a `&self` method returning a type with zero concrete loan carriers (e.g.
    /// `Clone::clone(&self) -> Opnd<MirD<Wo, X>>` or `T`) can only return loans carried inside
    /// `*self`, never a fresh borrow of `self`'s referent.
    fn type_has_concrete_loan_carrier_rec(
        &self,
        ty: TyId,
        types: &TypeTable,
        ext_adt_carries: Option<&HashMap<DefId, bool>>,
        depth: usize,
    ) -> bool
        decreases depth
    {
        if depth == 0usize {
            return false;
        }
        let next_depth = depth - 1usize;
        match types.arena.tys.get(ty) {
            Option::None => false,
            Option::Some(ty_node) => match &ty_node.kind {
                TyKind::Ref { is_mut, is_static, inner, .. } => {
                    if !(*is_mut) && !(*is_static) {
                        true
                    } else {
                        self.type_has_concrete_loan_carrier_rec(*inner, types, ext_adt_carries, next_depth)
                    }
                }
                TyKind::Slice(elem) | TyKind::Array { elem, .. } => {
                    self.type_has_concrete_loan_carrier_rec(*elem, types, ext_adt_carries, next_depth)
                }
                TyKind::Tuple(elems) => {
                    for i in 0usize..elems.len() {
                        if self.type_has_concrete_loan_carrier_rec(
                            elems[i],
                            types,
                            ext_adt_carries,
                            next_depth,
                        ) {
                            return true;
                        }
                    }
                    false
                }
                TyKind::Adt { def, args } => {
                    match self.adt_carries_loans.get(def) {
                        Option::Some(true) => return true,
                        _ => {}
                    }
                    match ext_adt_carries {
                        Option::Some(ext_map) => match ext_map.get(def) {
                            Option::Some(true) => return true,
                            _ => {}
                        },
                        Option::None => {}
                    }
                    for i in 0usize..args.len() {
                        if let GenericArgTy::Type(arg_ty) = &args[i] {
                            if self.type_has_concrete_loan_carrier_rec(
                                *arg_ty,
                                types,
                                ext_adt_carries,
                                next_depth,
                            ) {
                                return true;
                            }
                        }
                    }
                    false
                }
                TyKind::Closure { args, .. } => {
                    for i in 0usize..args.len() {
                        if let GenericArgTy::Type(arg_ty) = &args[i] {
                            if self.type_has_concrete_loan_carrier_rec(
                                *arg_ty,
                                types,
                                ext_adt_carries,
                                next_depth,
                            ) {
                                return true;
                            }
                        }
                    }
                    false
                }
                TyKind::ImplTrait { captured_generics, .. } => {
                    for i in 0usize..captured_generics.len() {
                        if let GenericArgTy::Type(arg_ty) = &captured_generics[i] {
                            if self.type_has_concrete_loan_carrier_rec(
                                *arg_ty,
                                types,
                                ext_adt_carries,
                                next_depth,
                            ) {
                                return true;
                            }
                        }
                    }
                    false
                }
                TyKind::AssocProj { self_ty, trait_ref, .. } => {
                    if self.type_has_concrete_loan_carrier_rec(*self_ty, types, ext_adt_carries, next_depth) {
                        return true;
                    }
                    for i in 0usize..trait_ref.args.len() {
                        if let GenericArgTy::Type(arg_ty) = &trait_ref.args[i] {
                            if self.type_has_concrete_loan_carrier_rec(
                                *arg_ty,
                                types,
                                ext_adt_carries,
                                next_depth,
                            ) {
                                return true;
                            }
                        }
                    }
                    false
                }
                _ => false,
            },
        }
    }

    fn type_has_concrete_loan_carrier(
        &self,
        ty: TyId,
        types: &TypeTable,
        ext: &ExternOwnershipMap,
    ) -> bool {
        let bound = types.arena.tys.len() + 1usize;
        self.type_has_concrete_loan_carrier_rec(ty, types, Option::Some(&ext.adt_carries_loans), bound)
    }

    /// Checks whether type `ty` carries a shared reference `&`, also consulting `ext`.
    fn type_carries_loans_with_ext(
        &self,
        ty: TyId,
        types: &TypeTable,
        ext: &ExternOwnershipMap,
    ) -> bool {
        let bound = types.arena.tys.len() + 1usize;
        self.type_carries_loans_rec(ty, types, Option::Some(&ext.adt_carries_loans), bound)
    }

    /// Looks up a pre-registered `from p` parameter index for `(def, target_span)`.
    fn lookup_registered_from_param(&self, def: DefId, target: Span) -> Option<u32> {
        match self.from_param_indices.get(&def) {
            Option::None => Option::None,
            Option::Some(entries) => {
                for i in 0usize..entries.len() {
                    if entries[i].0 == target {
                        return Option::Some(entries[i].1);
                    }
                }
                Option::None
            }
        }
    }

    /// Computes a function's `FnLoanSig` from its AST `LoanListAst` (if present) and typed
    /// parameters, applying receiver elision (`&self`/`&mut self`) or free-fn param union.
    pub fn compute_fn_loan_sig(
        &self,
        def: DefId,
        explicit_from: Option<&LoanListAst>,
        types: &TypeTable,
    ) -> (sig: FnLoanSig) with Diag + Alloc
        ensures sig.def == def
    {
        let empty_ext = ExternOwnershipMap::new();
        self.compute_fn_loan_sig_with_ext(def, explicit_from, types, &empty_ext)
    }

    /// Computes a function's `FnLoanSig`, consulting cross-crate `ext.adt_carries_loans`.
    fn compute_fn_loan_sig_with_ext(
        &self,
        def: DefId,
        explicit_from: Option<&LoanListAst>,
        types: &TypeTable,
        ext: &ExternOwnershipMap,
    ) -> (sig: FnLoanSig) with Diag + Alloc
        ensures sig.def == def
    {
        let fn_sig = match types.fn_sigs.get(&def) {
            Option::Some(s) => s,
            Option::None => {
                return FnLoanSig {
                    def,
                    has_explicit_from: explicit_from.is_some(),
                    returns_loans: false,
                    return_loans: LoanSet::static_empty(),
                    param_contribs: Vec::new(),
                };
            }
        };

        let returns_loans = self.type_carries_loans_with_ext(fn_sig.exec_ret_ty, types, ext);
        let param_count = fn_sig.param_tys.len();
        let mut param_passings: Vec<ParamPassing> = Vec::new();
        let mut param_inner_carries: Vec<bool> = Vec::new();
        let mut param_contribs: Vec<ParamLoanContribution> = Vec::new();

        for i in 0usize..param_count {
            let is_self_ref = i == 0usize && fn_sig.has_self_ref;
            let is_self_mut_ref = i == 0usize && fn_sig.has_self_mut_ref;
            let (passing, inner_ty) = classify_param_ty(
                fn_sig.param_tys[i],
                is_self_ref,
                is_self_mut_ref,
                types,
            );
            let inner_carries = self.type_carries_loans_with_ext(inner_ty, types, ext);
            let contrib = param_contribution(passing, inner_carries);
            param_passings.push(passing);
            param_inner_carries.push(inner_carries);
            param_contribs.push(contrib);
        }

        let receiver = if fn_sig.has_self_mut_ref {
            Option::Some(ParamPassing::MutRef)
        } else if fn_sig.has_self_ref {
            Option::Some(ParamPassing::SharedRef)
        } else {
            Option::None
        };

        let mut return_loans = LoanSet::static_empty();
        let has_explicit_from = explicit_from.is_some();

        match explicit_from {
            Option::Some(loan_list) => match loan_list {
                LoanListAst::Label(lbl_span) => {
                    // `from 'static` clears the return loan set to empty (`'static`).
                    let _ = lbl_span;
                }
                LoanListAst::Sources(sources, _list_span) => {
                    for s in 0usize..sources.len() {
                        let src = sources[s];
                        let resolved_idx = if src.is_self {
                            if param_count > 0usize {
                                Option::Some(0u32)
                            } else {
                                Option::None
                            }
                        } else {
                            self.lookup_registered_from_param(def, src.target)
                        };

                        match resolved_idx {
                            Option::Some(pidx) => {
                                let p_us = pidx as usize;
                                if p_us < param_count {
                                    match from_source_contribution(
                                        src.deref,
                                        param_passings[p_us],
                                        param_inner_carries[p_us],
                                    ) {
                                        Result::Ok(c) => {
                                            if c.includes_referent {
                                                return_loans.insert(LoanAtom::ParamRef(pidx));
                                            }
                                            if c.includes_carried {
                                                return_loans.insert(LoanAtom::ParamCarried(pidx));
                                            }
                                        }
                                        Result::Err(FromSourceErr::DerefRequiresSharedRef) => {
                                            report_loan_error(
                                                "invalid-from-deref",
                                                "`from *p` requires `p` to be a reference parameter (`&T` or `&mut T`)",
                                                src.span,
                                                Option::Some("for by-value parameters write `from p`, which already borrows only carried loans"),
                                            );
                                        }
                                        Result::Err(FromSourceErr::NonStaticLabelInInferred) => {
                                            report_loan_error(
                                                "non-static-from-label",
                                                "only `'static` is allowed as a lifetime label in `from` clauses",
                                                src.span,
                                                Option::Some("write `from 'static` or name the borrowing parameter `from p`"),
                                            );
                                        }
                                        Result::Err(FromSourceErr::UnknownParam) => {
                                            report_loan_error(
                                                "unknown-from-param",
                                                "unknown parameter named in `from` clause",
                                                src.span,
                                                Option::Some("name a parameter in scope, `self`, `*self`, or `'static`"),
                                            );
                                        }
                                    }
                                } else {
                                    report_loan_error(
                                        "unknown-from-param",
                                        "parameter index out of range in `from` clause",
                                        src.span,
                                        Option::Some("name a parameter in scope, `self`, `*self`, or `'static`"),
                                    );
                                }
                            }
                            Option::None => {
                                report_loan_error(
                                    "unknown-from-param",
                                    "unknown parameter named in `from` clause",
                                    src.span,
                                    Option::Some("name a parameter in scope, `self`, `*self`, or `'static`"),
                                );
                            }
                        }
                    }
                }
            },
            Option::None => {
                if returns_loans {
                    if uses_receiver_elision(receiver) {
                        // Rust-style receiver elision: `&self` / `&mut self` defaults to `self` alone.
                        if param_count > 0usize {
                            let c0 = param_contribs[0usize];
                            if c0.includes_referent {
                                return_loans.insert(LoanAtom::ParamRef(0u32));
                            }
                            if c0.includes_carried {
                                return_loans.insert(LoanAtom::ParamCarried(0u32));
                            }
                        }
                    } else {
                        // Free function or by-value `self`: default is union over all parameters.
                        let mut p_u32: u32 = 0u32;
                        for i in 0usize..param_count {
                            let ci = param_contribs[i];
                            if ci.includes_referent {
                                return_loans.insert(LoanAtom::ParamRef(p_u32));
                            }
                            if ci.includes_carried {
                                return_loans.insert(LoanAtom::ParamCarried(p_u32));
                            }
                            if p_u32 < u32::MAX {
                                p_u32 += 1u32;
                            }
                        }
                    }
                }
            }
        }

        FnLoanSig {
            def,
            has_explicit_from,
            returns_loans,
            return_loans,
            param_contribs,
        }
    }

    /// Allocates a fresh `LoanVarId` in the current function's constraint system.
    fn fresh_var(&mut self) -> LoanVarId {
        let id = LoanVarId(self.next_var);
        if self.next_var < u32::MAX {
            self.next_var += 1u32;
        }
        id
    }

    /// Allocates or retrieves the `LoanVarId` for local variable `lid`.
    fn get_or_alloc_local_var(&mut self, ctx: &mut FnLoanCtx, lid: LocalId) -> LoanVarId with Alloc {
        match ctx.local_vars.get(&lid) {
            Option::Some(v) => *v,
            Option::None => {
                let v = self.fresh_var();
                let _ = ctx.local_vars.insert(lid, v);
                ctx.local_list.push((lid, v));
                v
            }
        }
    }

    /// Allocates a fresh `LoanId` and records its `LocalLoanOrigin` in `table.local_loans`.
    fn alloc_local_loan(
        &mut self,
        root_local: LocalId,
        field_path: Vec<u32>,
        expr: ExprId,
        span: Span,
        table: &mut LoanTable,
    ) -> LoanId with Alloc {
        let id = LoanId(self.next_loan);
        if self.next_loan < u32::MAX {
            self.next_loan += 1u32;
        }
        table.local_loans.push(LocalLoanOrigin {
            id,
            root_local,
            field_path,
            expr,
            span,
        });
        id
    }

    /// Registers heuristic/span-matched `from p` bindings for `fn_item` before calling
    /// `compute_fn_loan_sig_with_ext` when the driver has not pre-registered them from raw source bytes.
    fn bind_fn_from_sources(
        &mut self,
        def: DefId,
        fn_item: &FnItem,
        ast: &AstArena,
        types: &TypeTable,
        ext: &ExternOwnershipMap,
    ) with Alloc {
        let sources = match &fn_item.tail.loans {
            Option::Some(LoanListAst::Sources(srcs, _)) => srcs,
            _ => return,
        };
        let fn_sig = match types.fn_sigs.get(&def) {
            Option::Some(s) => s,
            Option::None => return,
        };
        let param_spans = extract_param_spans(&fn_item.params, ast);
        for s in 0usize..sources.len() {
            let src = sources[s];
            if src.is_self || self.lookup_registered_from_param(def, src.target).is_some() {
                continue;
            }
            let target_len = if src.target.hi >= src.target.lo {
                src.target.hi - src.target.lo
            } else {
                0u32
            };
            // First check exact span match, then unique byte-length + passing-mode match.
            let mut matched: Option<u32> = Option::None;
            let mut match_count: u32 = 0u32;
            let mut fallback_len_match: Option<u32> = Option::None;
            let mut idx_u32: u32 = 0u32;
            for p in 0usize..param_spans.len() {
                let (is_self_p, p_span) = param_spans[p];
                if !is_self_p {
                    if p_span == src.target {
                        matched = Option::Some(idx_u32);
                        match_count = 1u32;
                        break;
                    }
                    let p_len = if p_span.hi >= p_span.lo {
                        p_span.hi - p_span.lo
                    } else {
                        0u32
                    };
                    if p_len == target_len && p < fn_sig.param_tys.len() {
                        if fallback_len_match.is_none() {
                            fallback_len_match = Option::Some(idx_u32);
                        }
                        let (passing, inner_ty) = classify_param_ty(
                            fn_sig.param_tys[p],
                            false,
                            false,
                            types,
                        );
                        let compatible = if src.deref {
                            passing == ParamPassing::SharedRef || passing == ParamPassing::MutRef
                        } else {
                            passing == ParamPassing::SharedRef
                                || self.type_carries_loans_with_ext(inner_ty, types, ext)
                        };
                        if compatible {
                            matched = Option::Some(idx_u32);
                            if match_count < u32::MAX {
                                match_count += 1u32;
                            }
                        }
                    }
                }
                if idx_u32 < u32::MAX {
                    idx_u32 += 1u32;
                }
            }
            if match_count == 1u32 {
                match matched {
                    Option::Some(pidx) => self.register_from_source_param(def, src.target, pidx),
                    Option::None => {}
                }
            } else if match_count == 0u32 {
                match fallback_len_match {
                    Option::Some(pidx) => self.register_from_source_param(def, src.target, pidx),
                    Option::None => {}
                }
            }
        }
    }

    /// Binds pattern locals from `scrut_expr` (loan variable `scrut_var`), preserving per-slot
    /// precision for tuple destructuring `match (e0, e1) { (p0, p1) => .. }` and propagating
    /// shared-reference provenance (`ctx.shared_ref_locals`) for match ergonomics (`match &x`).
    fn bind_pat_loans_from_expr(
        &mut self,
        pat_id: PatId,
        scrut_expr: ExprId,
        scrut_var: LoanVarId,
        span: Span,
        ast: &AstArena,
        res_map: &ResolveMap,
        types: &TypeTable,
        ext: &ExternOwnershipMap,
        ctx: &mut FnLoanCtx,
        depth: usize,
    ) with Alloc
        decreases depth
    {
        if depth == 0usize {
            return;
        }
        let next_depth = depth - 1usize;
        // Per-slot destructuring when both pattern and scrutinee are matching-arity tuples.
        match (ast.pats.get(pat_id), ast.exprs.get(scrut_expr)) {
            (Option::Some(pat), Option::Some(se)) => match (&pat.kind, &se.kind) {
                (PatKind::Tuple(elems), ExprKind::Tuple(args)) => {
                    if elems.len() == args.len() {
                        let mut all_pats = true;
                        for k in 0usize..elems.len() {
                            match &elems[k] {
                                PatElem::Pat { .. } => {}
                                PatElem::Rest { .. } => {
                                    all_pats = false;
                                }
                            }
                        }
                        if all_pats {
                            for k in 0usize..elems.len() {
                                match &elems[k] {
                                    PatElem::Pat { pat: ep, .. } => {
                                        let slot_expr = args[k].expr;
                                        let slot_var = match ctx.expr_vars.get(&slot_expr) {
                                            Option::Some(v) => *v,
                                            Option::None => scrut_var,
                                        };
                                        self.bind_pat_loans_from_expr(
                                            *ep,
                                            slot_expr,
                                            slot_var,
                                            span,
                                            ast,
                                            res_map,
                                            types,
                                            ext,
                                            ctx,
                                            next_depth,
                                        );
                                    }
                                    PatElem::Rest { .. } => {}
                                }
                            }
                            return;
                        }
                    }
                }
                _ => {}
            },
            _ => {}
        }

        let scrut_is_ref = expr_is_shared_ref_in_ctx(scrut_expr, ast, res_map, types, &*ctx);
        let mut bound_locals: Vec<LocalId> = Vec::new();
        collect_pat_locals(pat_id, ast, res_map, &mut bound_locals, next_depth);
        for k in 0usize..bound_locals.len() {
            let lid = bound_locals[k];
            let local_known_loan_free = match types.local_tys.get(&lid) {
                Option::Some(lt) => {
                    if ty_is_shared_ref(*lt, types) {
                        let _ = ctx.shared_ref_locals.insert(lid, true);
                        false
                    } else if !ty_is_infer(*lt, types) {
                        !self.type_carries_loans_with_ext(*lt, types, ext)
                    } else {
                        false
                    }
                }
                Option::None => false,
            };
            if scrut_is_ref && !local_known_loan_free {
                let _ = ctx.shared_ref_locals.insert(lid, true);
            }
            if !local_known_loan_free {
                let lvar = self.get_or_alloc_local_var(ctx, lid);
                self.constraints.push(LoanConstraint::Subset {
                    sub: scrut_var,
                    sup: lvar,
                    span,
                });
            }
        }
    }

    /// Generates intraprocedural loan constraints for block `block_id`, returning the tail
    /// expression's `LoanVarId` (or a fresh empty variable if the block has no tail).
    fn gen_block_constraints(
        &mut self,
        block_id: BlockId,
        ast: &AstArena,
        res_map: &ResolveMap,
        types: &TypeTable,
        ext: &ExternOwnershipMap,
        table: &mut LoanTable,
        ctx: &mut FnLoanCtx,
        depth: usize,
    ) -> LoanVarId with Alloc
        decreases depth
    {
        let block_var = self.fresh_var();
        if depth == 0usize {
            return block_var;
        }
        let next_depth = depth - 1usize;
        let block = match ast.blocks.get(block_id) {
            Option::Some(b) => b,
            Option::None => return block_var,
        };
        for i in 0u32..block.stmts.len() {
            let stmt_id = block.stmts.at(i);
            match ast.stmts.get(stmt_id) {
                Option::None => {}
                Option::Some(stmt) => match &stmt.kind {
                    StmtKind::Let { pat, init, else_block, .. } => {
                        let init_var = self.gen_expr_constraints(
                            *init,
                            ast,
                            res_map,
                            types,
                            ext,
                            table,
                            ctx,
                            next_depth,
                        );
                        self.bind_pat_loans_from_expr(
                            *pat,
                            *init,
                            init_var,
                            stmt.span,
                            ast,
                            res_map,
                            types,
                            ext,
                            ctx,
                            next_depth,
                        );
                        match else_block {
                            Option::Some(eb) => {
                                let _ = self.gen_block_constraints(
                                    *eb,
                                    ast,
                                    res_map,
                                    types,
                                    ext,
                                    table,
                                    ctx,
                                    next_depth,
                                );
                            }
                            Option::None => {}
                        }
                    }
                    StmtKind::Assign { lhs, rhs, .. } | StmtKind::GhostAssign { lhs, rhs, .. } => {
                        let rhs_var = self.gen_expr_constraints(
                            *rhs,
                            ast,
                            res_map,
                            types,
                            ext,
                            table,
                            ctx,
                            next_depth,
                        );
                        let _ = self.gen_expr_constraints(
                            *lhs,
                            ast,
                            res_map,
                            types,
                            ext,
                            table,
                            ctx,
                            next_depth,
                        );
                        let mut fp: Vec<u32> = Vec::new();
                        match extract_place_origin(*lhs, ast, res_map, &mut fp, next_depth) {
                            Option::Some(root_lid) => {
                                // Assigning a `&`-carrying value into a local or its field unions
                                // its loans into the local's carried loan set (handling loops).
                                let lvar = self.get_or_alloc_local_var(ctx, root_lid);
                                self.constraints.push(LoanConstraint::Subset {
                                    sub: rhs_var,
                                    sup: lvar,
                                    span: stmt.span,
                                });
                            }
                            Option::None => {}
                        }
                    }
                    StmtKind::Expr { expr, .. }
                    | StmtKind::GhostBlock(expr)
                    | StmtKind::GhostExpr { expr, .. } => {
                        let _ = self.gen_expr_constraints(
                            *expr,
                            ast,
                            res_map,
                            types,
                            ext,
                            table,
                            ctx,
                            next_depth,
                        );
                    }
                    StmtKind::Defer(db) => {
                        let _ = self.gen_block_constraints(
                            *db,
                            ast,
                            res_map,
                            types,
                            ext,
                            table,
                            ctx,
                            next_depth,
                        );
                    }
                    StmtKind::Assert { pred, .. } => {
                        let _ = self.gen_expr_constraints(
                            *pred,
                            ast,
                            res_map,
                            types,
                            ext,
                            table,
                            ctx,
                            next_depth,
                        );
                    }
                    StmtKind::Empty | StmtKind::LocalItem(_) => {}
                },
            }
        }
        match block.tail {
            Option::Some(tail_expr) => {
                let tail_var = self.gen_expr_constraints(
                    tail_expr,
                    ast,
                    res_map,
                    types,
                    ext,
                    table,
                    ctx,
                    next_depth,
                );
                self.constraints.push(LoanConstraint::Subset {
                    sub: tail_var,
                    sup: block_var,
                    span: block.span,
                });
            }
            Option::None => {}
        }
        block_var
    }

    /// Computes both the full loan variable (referent + carried) and the carried-only loan variable
    /// for a call argument or receiver expression, ensuring `from *self` / `&mut self` never freeze
    /// the argument itself.
    fn eval_call_arg_loans(
        &mut self,
        arg_expr: ExprId,
        is_implicit_ref_receiver: bool,
        ast: &AstArena,
        res_map: &ResolveMap,
        types: &TypeTable,
        ext: &ExternOwnershipMap,
        table: &mut LoanTable,
        ctx: &mut FnLoanCtx,
        depth: usize,
    ) -> (LoanVarId, LoanVarId) with Alloc
        decreases depth
    {
        if depth == 0usize {
            let v = self.fresh_var();
            return (v, v);
        }
        let next_depth = depth - 1usize;
        match ast.exprs.get(arg_expr) {
            Option::Some(expr) => match &expr.kind {
                ExprKind::Unary { op: UnOp::Ref | UnOp::RefMut, operand } => {
                    let ref_var = self.gen_expr_constraints(
                        arg_expr,
                        ast,
                        res_map,
                        types,
                        ext,
                        table,
                        ctx,
                        next_depth,
                    );
                    let carried_var = match ctx.expr_vars.get(operand) {
                        Option::Some(ov) => *ov,
                        Option::None => ref_var,
                    };
                    (ref_var, carried_var)
                }
                _ => {
                    let val_var = self.gen_expr_constraints(
                        arg_expr,
                        ast,
                        res_map,
                        types,
                        ext,
                        table,
                        ctx,
                        next_depth,
                    );
                    if is_implicit_ref_receiver && !expr_is_raw_ptr_ty(arg_expr, types) {
                        // Method receiver `recv.m(..)`:
                        // - `carried_var` carries ONLY `recv`'s carried loans (for `from *self` / `&mut self`);
                        // - `ref_var` ALSO borrows `recv` itself (for `&self` methods like `map.get(&k)`).
                        let carried_var = match res_map.expr_res.get(&arg_expr) {
                            Option::Some(Resolution::Local(lid)) => {
                                match ctx.param_carried_vars.get(lid) {
                                    Option::Some(cv) => *cv,
                                    Option::None => val_var,
                                }
                            }
                            _ => val_var,
                        };
                        let ref_var = self.fresh_var();
                        self.constraints.push(LoanConstraint::Subset {
                            sub: val_var,
                            sup: ref_var,
                            span: expr.span,
                        });
                        if !expr_is_shared_ref_in_ctx(arg_expr, ast, res_map, types, &*ctx) {
                            // If `recv` projects through an existing shared ref `&T` (e.g.
                            // `ast.items.get(..)` where `ast: &AstArena`), inherit that shared
                            // ref's loans instead of allocating a spurious local loan on `ast`.
                            match find_reborrowed_shared_ref_expr(
                                arg_expr,
                                ast,
                                res_map,
                                types,
                                &*ctx,
                                next_depth,
                            ) {
                                Option::Some(ref_base) => {
                                    match ctx.expr_vars.get(&ref_base) {
                                        Option::Some(rbv) => {
                                            self.constraints.push(LoanConstraint::Subset {
                                                sub: *rbv,
                                                sup: ref_var,
                                                span: expr.span,
                                            });
                                        }
                                        Option::None => {}
                                    }
                                }
                                Option::None => {
                                    let mut fp: Vec<u32> = Vec::new();
                                    match extract_place_origin(arg_expr, ast, res_map, &mut fp, next_depth) {
                                        Option::Some(root_lid) => {
                                            let root_is_shared_ref =
                                                ctx.param_carried_vars.contains_key(&root_lid)
                                                    || ctx.shared_ref_locals.contains_key(&root_lid)
                                                    || match types.local_tys.get(&root_lid) {
                                                        Option::Some(lt) => ty_is_shared_ref(*lt, types),
                                                        Option::None => false,
                                                    };
                                            if root_is_shared_ref {
                                                let rvar = self.get_or_alloc_local_var(ctx, root_lid);
                                                self.constraints.push(LoanConstraint::Subset {
                                                    sub: rvar,
                                                    sup: ref_var,
                                                    span: expr.span,
                                                });
                                            } else {
                                                let loan_id = self.alloc_local_loan(
                                                    root_lid,
                                                    fp,
                                                    arg_expr,
                                                    expr.span,
                                                    table,
                                                );
                                                self.constraints.push(LoanConstraint::AddAtom {
                                                    var: ref_var,
                                                    atom: LoanAtom::Local(loan_id),
                                                    span: expr.span,
                                                });
                                            }
                                        }
                                        Option::None => {}
                                    }
                                }
                            }
                        }
                        (ref_var, carried_var)
                    } else {
                        let carried_var = match res_map.expr_res.get(&arg_expr) {
                            Option::Some(Resolution::Local(lid)) => {
                                match ctx.param_carried_vars.get(lid) {
                                    Option::Some(cv) => *cv,
                                    Option::None => val_var,
                                }
                            }
                            _ => val_var,
                        };
                        (val_var, carried_var)
                    }
                }
            },
            Option::None => {
                let v = self.fresh_var();
                (v, v)
            }
        }
    }

    /// Generates intraprocedural loan constraints for expression `expr_id` and records its `LoanVarId`.
    fn gen_expr_constraints(
        &mut self,
        expr_id: ExprId,
        ast: &AstArena,
        res_map: &ResolveMap,
        types: &TypeTable,
        ext: &ExternOwnershipMap,
        table: &mut LoanTable,
        ctx: &mut FnLoanCtx,
        depth: usize,
    ) -> LoanVarId with Alloc
        decreases depth
    {
        match ctx.expr_vars.get(&expr_id) {
            Option::Some(existing) => return *existing,
            Option::None => {}
        }
        let expr_var = self.fresh_var();
        let _ = ctx.expr_vars.insert(expr_id, expr_var);
        ctx.expr_list.push((expr_id, expr_var));

        if depth == 0usize {
            return expr_var;
        }
        let next_depth = depth - 1usize;

        let expr = match ast.exprs.get(expr_id) {
            Option::Some(e) => e,
            Option::None => return expr_var,
        };
        let sp = expr.span;

        match &expr.kind {
            ExprKind::Lit(_) | ExprKind::Error | ExprKind::Continue { .. } => {}

            ExprKind::Path(_) | ExprKind::QualPath(_) => {
                match res_map.expr_res.get(&expr_id) {
                    Option::Some(Resolution::Local(lid)) => {
                        let lvar = self.get_or_alloc_local_var(ctx, *lid);
                        self.constraints.push(LoanConstraint::Subset {
                            sub: lvar,
                            sup: expr_var,
                            span: sp,
                        });
                    }
                    _ => {}
                }
            }

            ExprKind::Unary { op, operand } => {
                let op_var = self.gen_expr_constraints(
                    *operand,
                    ast,
                    res_map,
                    types,
                    ext,
                    table,
                    ctx,
                    next_depth,
                );
                match op {
                    UnOp::Ref => {
                        // `&place`:
                        // Reborrowing through ANY existing `&T` / `&[T]` (local or parameter,
                        // explicit `*r`, slice index `&self.src[lo..hi]`, or field auto-deref
                        // `&it.kind` / `&imp.members[mi].kind`) inherits that `&T`'s loans
                        // without allocating a local loan on the pointer binding.
                        // Borrowing an owned local or `&mut` parameter allocates a `LocalLoanOrigin`.
                        match find_reborrowed_shared_ref_expr(
                            *operand,
                            ast,
                            res_map,
                            types,
                            &*ctx,
                            next_depth,
                        ) {
                            Option::Some(ref_base) => {
                                let rb_var = match ctx.expr_vars.get(&ref_base) {
                                    Option::Some(v) => *v,
                                    Option::None => op_var,
                                };
                                self.constraints.push(LoanConstraint::Subset {
                                    sub: rb_var,
                                    sup: expr_var,
                                    span: sp,
                                });
                            }
                            Option::None => {
                                self.constraints.push(LoanConstraint::Subset {
                                    sub: op_var,
                                    sup: expr_var,
                                    span: sp,
                                });
                                let mut fp: Vec<u32> = Vec::new();
                                match extract_place_origin(*operand, ast, res_map, &mut fp, next_depth) {
                                    Option::Some(root_lid) => {
                                        let root_is_shared_ref =
                                            ctx.param_carried_vars.contains_key(&root_lid)
                                                || ctx.shared_ref_locals.contains_key(&root_lid)
                                                || match types.local_tys.get(&root_lid) {
                                                    Option::Some(lt) => ty_is_shared_ref(*lt, types),
                                                    Option::None => false,
                                                };
                                        if root_is_shared_ref {
                                            let rvar = self.get_or_alloc_local_var(ctx, root_lid);
                                            self.constraints.push(LoanConstraint::Subset {
                                                sub: rvar,
                                                sup: expr_var,
                                                span: sp,
                                            });
                                        } else {
                                            let loan_id = self.alloc_local_loan(
                                                root_lid,
                                                fp,
                                                expr_id,
                                                sp,
                                                table,
                                            );
                                            self.constraints.push(LoanConstraint::AddAtom {
                                                var: expr_var,
                                                atom: LoanAtom::Local(loan_id),
                                                span: sp,
                                            });
                                        }
                                    }
                                    Option::None => {}
                                }
                            }
                        }
                    }
                    UnOp::Deref => {
                        // `*p`: projecting through a `&T` yields ONLY carried loans (and zero
                        // loans when the dereferenced value type is concretely loan-free).
                        let deref_loan_free = match types.expr_tys.get(&expr_id) {
                            Option::Some(ety) => {
                                !ty_is_infer(*ety, types)
                                    && !self.type_carries_loans_with_ext(*ety, types, ext)
                            }
                            Option::None => false,
                        };
                        if !deref_loan_free {
                            let deref_src = match res_map.expr_res.get(operand) {
                                Option::Some(Resolution::Local(lid)) => {
                                    match ctx.param_carried_vars.get(lid) {
                                        Option::Some(cv) => *cv,
                                        Option::None => op_var,
                                    }
                                }
                                _ => op_var,
                            };
                            self.constraints.push(LoanConstraint::Subset {
                                sub: deref_src,
                                sup: expr_var,
                                span: sp,
                            });
                        }
                    }
                    UnOp::RefMut | UnOp::Neg | UnOp::Not => {
                        self.constraints.push(LoanConstraint::Subset {
                            sub: op_var,
                            sup: expr_var,
                            span: sp,
                        });
                    }
                }
            }

            ExprKind::Field { base, .. } | ExprKind::TupleIndex { base, .. } => {
                let base_var = self.gen_expr_constraints(
                    *base,
                    ast,
                    res_map,
                    types,
                    ext,
                    table,
                    ctx,
                    next_depth,
                );
                let field_known_loan_free = match types.expr_tys.get(&expr_id) {
                    Option::Some(fty) => {
                        !ty_is_infer(*fty, types)
                            && !self.type_carries_loans_with_ext(*fty, types, ext)
                    }
                    Option::None => false,
                };
                if !field_known_loan_free {
                    // Reading a `&`-carrying field (e.g. `self.src: &[u8]`) through `&self` projects
                    // `*self`'s carried loans without freezing `self` (`Lexer::text` / `from *self`).
                    let field_carries = match types.expr_tys.get(&expr_id) {
                        Option::Some(fty) => self.type_carries_loans_with_ext(*fty, types, ext),
                        Option::None => false,
                    };
                    let src_var = if field_carries && expr_is_shared_ref_ty(*base, types) {
                        match res_map.expr_res.get(base) {
                            Option::Some(Resolution::Local(lid)) => {
                                match ctx.param_carried_vars.get(lid) {
                                    Option::Some(cv) => *cv,
                                    Option::None => base_var,
                                }
                            }
                            _ => base_var,
                        }
                    } else {
                        base_var
                    };
                    self.constraints.push(LoanConstraint::Subset {
                        sub: src_var,
                        sup: expr_var,
                        span: sp,
                    });
                }
            }

            ExprKind::Index { base, index } => {
                let base_var = self.gen_expr_constraints(
                    *base,
                    ast,
                    res_map,
                    types,
                    ext,
                    table,
                    ctx,
                    next_depth,
                );
                let _ = self.gen_expr_constraints(
                    *index,
                    ast,
                    res_map,
                    types,
                    ext,
                    table,
                    ctx,
                    next_depth,
                );
                // Only propagate the container's loans when the indexed element type actually
                // has a concrete loan carrier (`&T` or `&`-holding ADT); an opaque generic value
                // (e.g. `args[i]: Opnd<MirD<Wo, X>>` inside `&[Opnd<MirD<Wo, X>>]`) cannot hold a
                // borrow pointing to the local container itself.
                let elem_known_loan_free = match types.expr_tys.get(&expr_id) {
                    Option::Some(ety) => {
                        !ty_is_infer(*ety, types)
                            && !self.type_has_concrete_loan_carrier(*ety, types, ext)
                    }
                    Option::None => false,
                };
                if !elem_known_loan_free {
                    self.constraints.push(LoanConstraint::Subset {
                        sub: base_var,
                        sup: expr_var,
                        span: sp,
                    });
                }
            }

            ExprKind::StructLit { fields, base, .. } => {
                // Struct-carried loan propagation: `S { f: r, .. }` unions every field's loans
                // into the struct's unified carried-loan set.
                for i in 0usize..fields.len() {
                    match &fields[i] {
                        FieldInitAst::Field { value, .. } => match value {
                            Option::Some(v_expr) => {
                                let fv = self.gen_expr_constraints(
                                    *v_expr,
                                    ast,
                                    res_map,
                                    types,
                                    ext,
                                    table,
                                    ctx,
                                    next_depth,
                                );
                                self.constraints.push(LoanConstraint::Subset {
                                    sub: fv,
                                    sup: expr_var,
                                    span: sp,
                                });
                            }
                            Option::None => {}
                        },
                        FieldInitAst::Splice(_) => {}
                    }
                }
                match base {
                    Option::Some(b_expr) => {
                        let bv = self.gen_expr_constraints(
                            *b_expr,
                            ast,
                            res_map,
                            types,
                            ext,
                            table,
                            ctx,
                            next_depth,
                        );
                        self.constraints.push(LoanConstraint::Subset {
                            sub: bv,
                            sup: expr_var,
                            span: sp,
                        });
                    }
                    Option::None => {}
                }
            }

            ExprKind::Tuple(args) => {
                for i in 0usize..args.len() {
                    let av = self.gen_expr_constraints(
                        args[i].expr,
                        ast,
                        res_map,
                        types,
                        ext,
                        table,
                        ctx,
                        next_depth,
                    );
                    self.constraints.push(LoanConstraint::Subset {
                        sub: av,
                        sup: expr_var,
                        span: sp,
                    });
                }
            }

            ExprKind::Array(elems) => {
                for i in 0usize..elems.len() {
                    let ev = self.gen_expr_constraints(
                        elems[i],
                        ast,
                        res_map,
                        types,
                        ext,
                        table,
                        ctx,
                        next_depth,
                    );
                    self.constraints.push(LoanConstraint::Subset {
                        sub: ev,
                        sup: expr_var,
                        span: sp,
                    });
                }
            }

            ExprKind::Repeat { elem, count } => {
                let ev = self.gen_expr_constraints(
                    *elem,
                    ast,
                    res_map,
                    types,
                    ext,
                    table,
                    ctx,
                    next_depth,
                );
                let _ = self.gen_expr_constraints(
                    *count,
                    ast,
                    res_map,
                    types,
                    ext,
                    table,
                    ctx,
                    next_depth,
                );
                self.constraints.push(LoanConstraint::Subset {
                    sub: ev,
                    sup: expr_var,
                    span: sp,
                });
            }

            ExprKind::Call { callee, args } => {
                let _ = self.gen_expr_constraints(
                    *callee,
                    ast,
                    res_map,
                    types,
                    ext,
                    table,
                    ctx,
                    next_depth,
                );
                let mut arg_ref_vars: Vec<LoanVarId> = Vec::new();
                let mut arg_carried_vars: Vec<LoanVarId> = Vec::new();
                for i in 0usize..args.len() {
                    let (rv, cv) = self.eval_call_arg_loans(
                        args[i].expr,
                        false,
                        ast,
                        res_map,
                        types,
                        ext,
                        table,
                        ctx,
                        next_depth,
                    );
                    arg_ref_vars.push(rv);
                    arg_carried_vars.push(cv);
                }
                let callee_def = match res_map.expr_res.get(callee) {
                    Option::Some(Resolution::Def(_, d)) => Option::Some(*d),
                    _ => match res_map.expr_res.get(&expr_id) {
                        Option::Some(Resolution::Def(_, d)) => Option::Some(*d),
                        _ => Option::None,
                    },
                };
                self.apply_callee_loan_summary(
                    callee_def,
                    false,
                    Option::None,
                    expr_id,
                    expr_var,
                    sp,
                    arg_ref_vars.as_slice(),
                    arg_carried_vars.as_slice(),
                    types,
                    ext,
                    table,
                );
            }

            ExprKind::MethodCall { receiver, args, .. } => {
                let callee_def = match res_map.expr_res.get(&expr_id) {
                    Option::Some(Resolution::Def(_, d)) => Option::Some(*d),
                    _ => match types.resolved_method_defs.get(&expr_id) {
                        Option::Some(d) => Option::Some(*d),
                        Option::None => Option::None,
                    },
                };
                let by_val_self = if expr_is_raw_ptr_ty(*receiver, types) {
                    true
                } else {
                    match types.method_self_passing.get(&expr_id) {
                        Option::Some(1u8) => true,
                        Option::Some(2u8) | Option::Some(3u8) => false,
                        _ => match callee_def {
                            Option::Some(def) => match types.fn_sigs.get(&def) {
                                Option::Some(sig) => !sig.has_self_ref && !sig.has_self_mut_ref,
                                Option::None => match ext.fn_self_passing.get(&def) {
                                    Option::Some(ParamPassing::ByValue) => true,
                                    _ => false,
                                },
                            },
                            Option::None => false,
                        },
                    }
                };
                let mut arg_ref_vars: Vec<LoanVarId> = Vec::new();
                let mut arg_carried_vars: Vec<LoanVarId> = Vec::new();
                let (recv_ref, recv_carried) = self.eval_call_arg_loans(
                    *receiver,
                    !by_val_self,
                    ast,
                    res_map,
                    types,
                    ext,
                    table,
                    ctx,
                    next_depth,
                );
                arg_ref_vars.push(recv_ref);
                arg_carried_vars.push(recv_carried);
                for i in 0usize..args.len() {
                    let (rv, cv) = self.eval_call_arg_loans(
                        args[i].expr,
                        false,
                        ast,
                        res_map,
                        types,
                        ext,
                        table,
                        ctx,
                        next_depth,
                    );
                    arg_ref_vars.push(rv);
                    arg_carried_vars.push(cv);
                }
                self.apply_callee_loan_summary(
                    callee_def,
                    true,
                    Option::Some(*receiver),
                    expr_id,
                    expr_var,
                    sp,
                    arg_ref_vars.as_slice(),
                    arg_carried_vars.as_slice(),
                    types,
                    ext,
                    table,
                );
            }

            ExprKind::Try(inner) | ExprKind::Cast { expr: inner, .. } => {
                let iv = self.gen_expr_constraints(
                    *inner,
                    ast,
                    res_map,
                    types,
                    ext,
                    table,
                    ctx,
                    next_depth,
                );
                self.constraints.push(LoanConstraint::Subset {
                    sub: iv,
                    sup: expr_var,
                    span: sp,
                });
            }

            ExprKind::Binary { lhs, rhs, .. } => {
                let _ = self.gen_expr_constraints(*lhs, ast, res_map, types, ext, table, ctx, next_depth);
                let _ = self.gen_expr_constraints(*rhs, ast, res_map, types, ext, table, ctx, next_depth);
            }

            ExprKind::Range { lo, hi, .. } => {
                match lo {
                    Option::Some(e) => {
                        let _ = self.gen_expr_constraints(*e, ast, res_map, types, ext, table, ctx, next_depth);
                    }
                    Option::None => {}
                }
                match hi {
                    Option::Some(e) => {
                        let _ = self.gen_expr_constraints(*e, ast, res_map, types, ext, table, ctx, next_depth);
                    }
                    Option::None => {}
                }
            }

            ExprKind::Return(opt_val) => match opt_val {
                Option::Some(v) => {
                    let vv = self.gen_expr_constraints(
                        *v,
                        ast,
                        res_map,
                        types,
                        ext,
                        table,
                        ctx,
                        next_depth,
                    );
                    if ctx.returns_loans {
                        self.constraints.push(LoanConstraint::ReturnCheck {
                            actual: vv,
                            span: sp,
                        });
                    }
                }
                Option::None => {}
            },

            ExprKind::Break { value, .. } => match value {
                Option::Some(v) => {
                    let vv = self.gen_expr_constraints(
                        *v,
                        ast,
                        res_map,
                        types,
                        ext,
                        table,
                        ctx,
                        next_depth,
                    );
                    match ctx.loop_break_vars.last() {
                        Option::Some(lvar) => {
                            self.constraints.push(LoanConstraint::Subset {
                                sub: vv,
                                sup: *lvar,
                                span: sp,
                            });
                        }
                        Option::None => {}
                    }
                }
                Option::None => {}
            },

            ExprKind::Resume(opt_val) => match opt_val {
                Option::Some(v) => {
                    let vv = self.gen_expr_constraints(
                        *v,
                        ast,
                        res_map,
                        types,
                        ext,
                        table,
                        ctx,
                        next_depth,
                    );
                    self.constraints.push(LoanConstraint::Subset {
                        sub: vv,
                        sup: expr_var,
                        span: sp,
                    });
                }
                Option::None => {}
            },

            ExprKind::Block(bid) => {
                let bv = self.gen_block_constraints(
                    *bid,
                    ast,
                    res_map,
                    types,
                    ext,
                    table,
                    ctx,
                    next_depth,
                );
                self.constraints.push(LoanConstraint::Subset {
                    sub: bv,
                    sup: expr_var,
                    span: sp,
                });
            }

            ExprKind::Labeled { body, .. } => {
                let bv = self.gen_expr_constraints(
                    *body,
                    ast,
                    res_map,
                    types,
                    ext,
                    table,
                    ctx,
                    next_depth,
                );
                self.constraints.push(LoanConstraint::Subset {
                    sub: bv,
                    sup: expr_var,
                    span: sp,
                });
            }

            ExprKind::If { cond, then_block, else_expr } => {
                let _ = self.gen_expr_constraints(
                    *cond,
                    ast,
                    res_map,
                    types,
                    ext,
                    table,
                    ctx,
                    next_depth,
                );
                let tv = self.gen_block_constraints(
                    *then_block,
                    ast,
                    res_map,
                    types,
                    ext,
                    table,
                    ctx,
                    next_depth,
                );
                self.constraints.push(LoanConstraint::Subset {
                    sub: tv,
                    sup: expr_var,
                    span: sp,
                });
                match else_expr {
                    Option::Some(ee) => {
                        let ev = self.gen_expr_constraints(
                            *ee,
                            ast,
                            res_map,
                            types,
                            ext,
                            table,
                            ctx,
                            next_depth,
                        );
                        self.constraints.push(LoanConstraint::Subset {
                            sub: ev,
                            sup: expr_var,
                            span: sp,
                        });
                    }
                    Option::None => {}
                }
            }

            ExprKind::CondLet { pat, scrutinee } => {
                let sv = self.gen_expr_constraints(
                    *scrutinee,
                    ast,
                    res_map,
                    types,
                    ext,
                    table,
                    ctx,
                    next_depth,
                );
                self.bind_pat_loans_from_expr(
                    *pat,
                    *scrutinee,
                    sv,
                    sp,
                    ast,
                    res_map,
                    types,
                    ext,
                    ctx,
                    next_depth,
                );
            }

            ExprKind::Match { scrutinee, arms } => {
                let sv = self.gen_expr_constraints(
                    *scrutinee,
                    ast,
                    res_map,
                    types,
                    ext,
                    table,
                    ctx,
                    next_depth,
                );
                for i in 0u32..arms.len() {
                    let arm_id = arms.at(i);
                    match ast.arms.get(arm_id) {
                        Option::Some(MatchArm::Arm { pat, guard, body, .. }) => {
                            self.bind_pat_loans_from_expr(
                                *pat,
                                *scrutinee,
                                sv,
                                sp,
                                ast,
                                res_map,
                                types,
                                ext,
                                ctx,
                                next_depth,
                            );
                            match guard {
                                Option::Some(g) => {
                                    let _ = self.gen_expr_constraints(
                                        *g,
                                        ast,
                                        res_map,
                                        types,
                                        ext,
                                        table,
                                        ctx,
                                        next_depth,
                                    );
                                }
                                Option::None => {}
                            }
                            match body {
                                ArmBody::Expr(ae) => {
                                    let av = self.gen_expr_constraints(
                                        *ae,
                                        ast,
                                        res_map,
                                        types,
                                        ext,
                                        table,
                                        ctx,
                                        next_depth,
                                    );
                                    self.constraints.push(LoanConstraint::Subset {
                                        sub: av,
                                        sup: expr_var,
                                        span: sp,
                                    });
                                }
                                ArmBody::Assign { lhs, rhs, .. } => {
                                    let rv = self.gen_expr_constraints(
                                        *rhs,
                                        ast,
                                        res_map,
                                        types,
                                        ext,
                                        table,
                                        ctx,
                                        next_depth,
                                    );
                                    let _ = self.gen_expr_constraints(
                                        *lhs,
                                        ast,
                                        res_map,
                                        types,
                                        ext,
                                        table,
                                        ctx,
                                        next_depth,
                                    );
                                    let mut fp: Vec<u32> = Vec::new();
                                    match extract_place_origin(*lhs, ast, res_map, &mut fp, next_depth) {
                                        Option::Some(lid) => {
                                            let lv = self.get_or_alloc_local_var(ctx, lid);
                                            self.constraints.push(LoanConstraint::Subset {
                                                sub: rv,
                                                sup: lv,
                                                span: sp,
                                            });
                                        }
                                        Option::None => {}
                                    }
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }

            ExprKind::Loop { body, .. } => {
                ctx.loop_break_vars.push(expr_var);
                let _ = self.gen_block_constraints(
                    *body,
                    ast,
                    res_map,
                    types,
                    ext,
                    table,
                    ctx,
                    next_depth,
                );
                let _ = ctx.loop_break_vars.pop();
            }

            ExprKind::While { cond, body, .. } => {
                let _ = self.gen_expr_constraints(*cond, ast, res_map, types, ext, table, ctx, next_depth);
                ctx.loop_break_vars.push(expr_var);
                let _ = self.gen_block_constraints(
                    *body,
                    ast,
                    res_map,
                    types,
                    ext,
                    table,
                    ctx,
                    next_depth,
                );
                let _ = ctx.loop_break_vars.pop();
            }

            ExprKind::For { pat, iter_expr, body, .. } => {
                let iv = self.gen_expr_constraints(
                    *iter_expr,
                    ast,
                    res_map,
                    types,
                    ext,
                    table,
                    ctx,
                    next_depth,
                );
                let mut bound_locals: Vec<LocalId> = Vec::new();
                collect_pat_locals(*pat, ast, res_map, &mut bound_locals, next_depth);
                for k in 0usize..bound_locals.len() {
                    let lid = bound_locals[k];
                    let loan_free = match types.local_tys.get(&lid) {
                        Option::Some(lt) => {
                            !ty_is_infer(*lt, types)
                                && !self.type_carries_loans_with_ext(*lt, types, ext)
                        }
                        Option::None => false,
                    };
                    if !loan_free {
                        let lvar = self.get_or_alloc_local_var(ctx, lid);
                        self.constraints.push(LoanConstraint::Subset {
                            sub: iv,
                            sup: lvar,
                            span: sp,
                        });
                    }
                }
                ctx.loop_break_vars.push(expr_var);
                let _ = self.gen_block_constraints(
                    *body,
                    ast,
                    res_map,
                    types,
                    ext,
                    table,
                    ctx,
                    next_depth,
                );
                let _ = ctx.loop_break_vars.pop();
            }

            ExprKind::Handle { scrutinee, arms, .. } => {
                let sv = self.gen_expr_constraints(
                    *scrutinee,
                    ast,
                    res_map,
                    types,
                    ext,
                    table,
                    ctx,
                    next_depth,
                );
                self.constraints.push(LoanConstraint::Subset {
                    sub: sv,
                    sup: expr_var,
                    span: sp,
                });
                for i in 0u32..arms.len() {
                    let arm_id = arms.at(i);
                    match ast.handler_arms.get(arm_id) {
                        Option::Some(arm) => match &arm.body {
                            ArmBody::Expr(ae) => {
                                let av = self.gen_expr_constraints(
                                    *ae,
                                    ast,
                                    res_map,
                                    types,
                                    ext,
                                    table,
                                    ctx,
                                    next_depth,
                                );
                                self.constraints.push(LoanConstraint::Subset {
                                    sub: av,
                                    sup: expr_var,
                                    span: sp,
                                });
                            }
                            ArmBody::Assign { lhs, rhs, .. } => {
                                let _ = self.gen_expr_constraints(
                                    *rhs,
                                    ast,
                                    res_map,
                                    types,
                                    ext,
                                    table,
                                    ctx,
                                    next_depth,
                                );
                                let _ = self.gen_expr_constraints(
                                    *lhs,
                                    ast,
                                    res_map,
                                    types,
                                    ext,
                                    table,
                                    ctx,
                                    next_depth,
                                );
                            }
                        },
                        Option::None => {}
                    }
                }
            }

            ExprKind::Closure { body, .. } => match body {
                ClosureBody::TypedBlock { body: bid, .. } => {
                    let _ = self.gen_block_constraints(
                        *bid,
                        ast,
                        res_map,
                        types,
                        ext,
                        table,
                        ctx,
                        next_depth,
                    );
                }
                ClosureBody::Expr(ce) => {
                    let _ = self.gen_expr_constraints(
                        *ce,
                        ast,
                        res_map,
                        types,
                        ext,
                        table,
                        ctx,
                        next_depth,
                    );
                }
                ClosureBody::Assign { lhs, rhs, .. } => {
                    let _ = self.gen_expr_constraints(*rhs, ast, res_map, types, ext, table, ctx, next_depth);
                    let _ = self.gen_expr_constraints(*lhs, ast, res_map, types, ext, table, ctx, next_depth);
                }
            },

            ExprKind::Quant { body, .. } => {
                let _ = self.gen_block_constraints(*body, ast, res_map, types, ext, table, ctx, next_depth);
            }
            ExprKind::Calc { start, steps } => {
                let _ = self.gen_expr_constraints(*start, ast, res_map, types, ext, table, ctx, next_depth);
                for i in 0usize..steps.len() {
                    let _ = self.gen_expr_constraints(
                        steps[i].rhs,
                        ast,
                        res_map,
                        types,
                        ext,
                        table,
                        ctx,
                        next_depth,
                    );
                }
            }
            ExprKind::Induction { .. }
            | ExprKind::Quote { .. }
            | ExprKind::Splice(_)
            | ExprKind::ByExpr(_) => {}
        }

        expr_var
    }

    /// Instantiates a callee's `FnLoanSig` at a call/method-call site, flowing only the loans
    /// permitted by the callee's summary (respecting receiver elision, cross-crate `ext.fn_loan_sigs`,
    /// raw-pointer by-value receivers, and `from *self` / `from p`).
    fn apply_callee_loan_summary(
        &mut self,
        callee_def: Option<DefId>,
        is_method: bool,
        receiver_expr: Option<ExprId>,
        call_expr: ExprId,
        result_var: LoanVarId,
        span: Span,
        arg_ref_vars: &[LoanVarId],
        arg_carried_vars: &[LoanVarId],
        types: &TypeTable,
        ext: &ExternOwnershipMap,
        table: &LoanTable,
    ) with Alloc {
        let sig_opt = match callee_def {
            Option::Some(def) => match table.fn_sigs.get(&def) {
                Option::Some(s) => Option::Some(s),
                Option::None => ext.fn_loan_sigs.get(&def),
            },
            Option::None => Option::None,
        };
        match sig_opt {
            Option::Some(callee_sig) => {
                if !callee_sig.returns_loans {
                    return;
                }
                let atoms = callee_sig.return_loans.as_slice();
                for i in 0usize..atoms.len() {
                    match atoms[i] {
                        LoanAtom::ParamRef(p) => {
                            let pu = p as usize;
                            if pu < arg_ref_vars.len() {
                                self.constraints.push(LoanConstraint::Subset {
                                    sub: arg_ref_vars[pu],
                                    sup: result_var,
                                    span,
                                });
                            }
                        }
                        LoanAtom::ParamCarried(p) => {
                            let pu = p as usize;
                            if pu < arg_carried_vars.len() {
                                self.constraints.push(LoanConstraint::Subset {
                                    sub: arg_carried_vars[pu],
                                    sup: result_var,
                                    span,
                                });
                            }
                        }
                        LoanAtom::Local(_) => {}
                    }
                }
                return;
            }
            Option::None => {}
        }

        // External / unresolved callee fallback: apply default rule iff return type carries loans.
        let ret_ty_opt = types.expr_tys.get(&call_expr);
        let ret_carries = match ret_ty_opt {
            Option::Some(rt) => self.type_carries_loans_with_ext(*rt, types, ext),
            Option::None => true,
        };
        if !ret_carries {
            return;
        }
        if is_method && arg_ref_vars.len() > 0usize {
            let recv_is_raw = match receiver_expr {
                Option::Some(re) => expr_is_raw_ptr_ty(re, types),
                Option::None => false,
            };
            if recv_is_raw {
                // Raw-pointer receivers (`*const T` / `*mut T`) are by-value `Copy` handles that
                // carry no loans; flow only carried loans from any non-receiver arguments.
                for i in 1usize..arg_carried_vars.len() {
                    self.constraints.push(LoanConstraint::Subset {
                        sub: arg_carried_vars[i],
                        sup: result_var,
                        span,
                    });
                }
                return;
            }
            // By the parameter-contribution rule (`param_contribution(MutRef, _) => includes_referent = false`), `&mut self`
            // methods return only loans carried inside `*self`, NEVER a borrow of `self` itself.
            // Likewise, by parametricity, a method returning a type with zero concrete loan carriers
            // (`&T` or a `&`-holding ADT — i.e. carrying loans ONLY through opaque generic `Param`s,
            // such as `Copy::copy`, `Clone::clone`, `Opnd<MirD<Wo, X>>::clone`) can ONLY return
            // loans carried inside `*self`, never a fresh borrow of `self`'s referent (`ParamRef(0)`).
            let is_mut_self = match types.method_self_passing.get(&call_expr) {
                Option::Some(p) => *p == 3u8,
                Option::None => false,
            };
            let ret_has_concrete_carrier = match ret_ty_opt {
                Option::Some(rt) => self.type_has_concrete_loan_carrier(*rt, types, ext),
                Option::None => true,
            };
            if (is_mut_self || !ret_has_concrete_carrier) && arg_carried_vars.len() > 0usize {
                self.constraints.push(LoanConstraint::Subset {
                    sub: arg_carried_vars[0usize],
                    sup: result_var,
                    span,
                });
            } else {
                // Standard receiver elision fallback: only receiver flows into method result.
                self.constraints.push(LoanConstraint::Subset {
                    sub: arg_ref_vars[0usize],
                    sup: result_var,
                    span,
                });
            }
        } else {
            for i in 0usize..arg_ref_vars.len() {
                self.constraints.push(LoanConstraint::Subset {
                    sub: arg_ref_vars[i],
                    sup: result_var,
                    span,
                });
            }
        }
    }

    /// Runs intraprocedural loan constraint generation and least-fixpoint solving for one body.
    fn solve_fn_body(
        &mut self,
        def: DefId,
        fn_item: &FnItem,
        ast: &AstArena,
        res_map: &ResolveMap,
        types: &TypeTable,
        ext: &ExternOwnershipMap,
        table: &mut LoanTable,
    ) with Diag + Alloc {
        let body_id = match fn_item.body {
            Option::Some(b) => b,
            Option::None => return,
        };
        if let Option::Some(ty_sig) = types.fn_sigs.get(&def) {
            if ty_sig.is_ghost_fn || ty_sig.is_law {
                return;
            }
        }
        let sig = match table.fn_sigs.get(&def) {
            Option::Some(s) => s,
            Option::None => return,
        };
        let allowed_return = sig.return_loans.clone_set();
        let returns_loans = sig.returns_loans;
        let has_explicit_from = sig.has_explicit_from;
        let param_contribs_len = sig.param_contribs.len();

        // Snapshot param_contribs locally so we can mutate `table` during constraint generation.
        let mut contribs: Vec<ParamLoanContribution> = Vec::new();
        for i in 0usize..param_contribs_len {
            contribs.push(sig.param_contribs[i]);
        }

        // Reset per-function constraint worklist.
        self.constraints.clear();
        self.next_var = 0u32;
        let mut ctx = FnLoanCtx::new(returns_loans);

        // Seed parameter loan variables from `param_contribs`.
        let mut p_idx: u32 = 0u32;
        let mut p_us: usize = 0usize;
        let pat_depth = ast.pats.len() + 1usize;
        if fn_item.params.self_param.is_some() {
            let self_local = find_self_local_id(fn_item, body_id, ast, res_map, pat_depth);
            let self_var = self.get_or_alloc_local_var(&mut ctx, self_local);
            let carried_var = self.fresh_var();
            if p_us < contribs.len() {
                let c0 = contribs[p_us];
                if c0.includes_referent {
                    self.constraints.push(LoanConstraint::AddAtom {
                        var: self_var,
                        atom: LoanAtom::ParamRef(0u32),
                        span: fn_item.params.span,
                    });
                }
                if c0.includes_carried {
                    self.constraints.push(LoanConstraint::AddAtom {
                        var: self_var,
                        atom: LoanAtom::ParamCarried(0u32),
                        span: fn_item.params.span,
                    });
                    self.constraints.push(LoanConstraint::AddAtom {
                        var: carried_var,
                        atom: LoanAtom::ParamCarried(0u32),
                        span: fn_item.params.span,
                    });
                }
                if c0.includes_referent {
                    let _ = ctx.param_carried_vars.insert(self_local, carried_var);
                    let _ = ctx.shared_ref_locals.insert(self_local, true);
                }
            }
            p_idx = 1u32;
            p_us = 1usize;
        }

        for i in 0usize..fn_item.params.params.len() {
            let vp = &fn_item.params.params[i];
            let mut plocals: Vec<LocalId> = Vec::new();
            collect_pat_locals(vp.pat, ast, res_map, &mut plocals, pat_depth);
            for k in 0usize..plocals.len() {
                let lid = plocals[k];
                let lvar = self.get_or_alloc_local_var(&mut ctx, lid);
                if p_us < contribs.len() {
                    let cp = contribs[p_us];
                    if cp.includes_referent {
                        self.constraints.push(LoanConstraint::AddAtom {
                            var: lvar,
                            atom: LoanAtom::ParamRef(p_idx),
                            span: vp.span,
                        });
                        let carried_var = self.fresh_var();
                        if cp.includes_carried {
                            self.constraints.push(LoanConstraint::AddAtom {
                                var: carried_var,
                                atom: LoanAtom::ParamCarried(p_idx),
                                span: vp.span,
                            });
                        }
                        let _ = ctx.param_carried_vars.insert(lid, carried_var);
                        let _ = ctx.shared_ref_locals.insert(lid, true);
                    }
                    if cp.includes_carried {
                        self.constraints.push(LoanConstraint::AddAtom {
                            var: lvar,
                            atom: LoanAtom::ParamCarried(p_idx),
                            span: vp.span,
                        });
                    }
                }
            }
            if p_idx < u32::MAX {
                p_idx += 1u32;
            }
            p_us += 1usize;
        }

        // Walk body AST to populate `self.constraints` and `table.local_loans`.
        let expr_depth = ast.exprs.len() + ast.blocks.len() + 4usize;
        let body_var = self.gen_block_constraints(
            body_id,
            ast,
            res_map,
            types,
            ext,
            table,
            &mut ctx,
            expr_depth,
        );
        if returns_loans {
            let body_span = match ast.blocks.get(body_id) {
                Option::Some(b) => b.span,
                Option::None => fn_item.params.span,
            };
            self.constraints.push(LoanConstraint::ReturnCheck {
                actual: body_var,
                span: body_span,
            });
        }

        // Least-fixpoint solver over `self.constraints`.
        let num_vars = self.next_var as usize;
        let mut var_sets: Vec<LoanSet> = Vec::new();
        for _ in 0usize..num_vars {
            var_sets.push(LoanSet::static_empty());
        }

        // Seed `AddAtom` constraints and record fallback outlives constraints when in fallback mode.
        for i in 0usize..self.constraints.len() {
            match &self.constraints[i] {
                LoanConstraint::AddAtom { var, atom, .. } => {
                    let vu = var.index() as usize;
                    if vu < var_sets.len() {
                        var_sets[vu].insert(*atom);
                    }
                }
                LoanConstraint::Subset { sub, sup, span } => {
                    if self.mode == LoanMode::NamedFallback {
                        let longer = if sub.index() < u32::MAX {
                            LifetimeId(sub.index() + 1u32)
                        } else {
                            LifetimeId(u32::MAX)
                        };
                        let shorter = if sup.index() < u32::MAX {
                            LifetimeId(sup.index() + 1u32)
                        } else {
                            LifetimeId(u32::MAX)
                        };
                        table.fallback_outlives.push(OutlivesConstraint {
                            longer,
                            shorter,
                            span: *span,
                        });
                    }
                }
                LoanConstraint::ReturnCheck { .. } => {}
            }
        }

        // Fixed-point propagation of `Subset { sub, sup }` until quiescence.
        let max_iters = (num_vars + 1usize) * 8usize + 4usize;
        let mut iter: usize = 0usize;
        let mut changed = true;
        while changed && iter < max_iters
            invariant iter <= max_iters
            decreases max_iters - iter
        {
            changed = false;
            for i in 0usize..self.constraints.len() {
                match &self.constraints[i] {
                    LoanConstraint::Subset { sub, sup, .. } => {
                        let sub_u = sub.index() as usize;
                        let sup_u = sup.index() as usize;
                        if sub_u < var_sets.len() && sup_u < var_sets.len() && sub_u != sup_u {
                            let sub_copy = var_sets[sub_u].clone_set();
                            if var_sets[sup_u].union_changed(&sub_copy) {
                                changed = true;
                            }
                        }
                    }
                    LoanConstraint::AddAtom { .. } | LoanConstraint::ReturnCheck { .. } => {}
                }
            }
            iter += 1usize;
        }

        // Verify all `ReturnCheck` obligations against `allowed_return` and no escaping locals.
        let mut fn_rejected = false;
        for i in 0usize..self.constraints.len() {
            match &self.constraints[i] {
                LoanConstraint::ReturnCheck { actual, span } => {
                    let au = actual.index() as usize;
                    if au < var_sets.len() {
                        match var_sets[au].first_local_loan() {
                            Option::Some(_) => {
                                fn_rejected = true;
                                report_loan_error(
                                    "escaping-local-loan",
                                    "cannot return reference borrowing a local variable",
                                    *span,
                                    Option::Some("return an owned value (e.g. `Vec<T>` or `String`) or borrow from a function parameter"),
                                );
                            }
                            Option::None => {
                                if !var_sets[au].is_subset_of(&allowed_return) {
                                    fn_rejected = true;
                                    let help = if has_explicit_from {
                                        "widen the `from` clause to include the borrowed parameter (e.g. `from self, p` or `from *self`)"
                                    } else {
                                        "methods default to borrowing `self` only; add an explicit `from p` or `from *self` clause on the return type"
                                    };
                                    report_loan_error(
                                        "loan-not-in-return-set",
                                        "returned value carries a loan not permitted by the function's return loan set",
                                        *span,
                                        Option::Some(help),
                                    );
                                }
                            }
                        }
                    }
                }
                LoanConstraint::Subset { .. } | LoanConstraint::AddAtom { .. } => {}
            }
        }

        // Update loan-inference adoption telemetry counters.
        if returns_loans {
            if fn_rejected {
                if table.stats.rejected_by_inferred < u32::MAX {
                    table.stats.rejected_by_inferred += 1u32;
                }
            } else if table.stats.accepted_by_inferred < u32::MAX {
                table.stats.accepted_by_inferred += 1u32;
            }
        }

        // Export solved loan sets into `table.expr_loans` and `table.local_var_loans`.
        for i in 0usize..ctx.expr_list.len() {
            let (eid, lvar) = ctx.expr_list[i];
            let vu = lvar.index() as usize;
            if vu < var_sets.len() && !var_sets[vu].is_static() {
                let _ = table.expr_loans.insert(eid, var_sets[vu].clone_set());
            }
        }
        for i in 0usize..ctx.local_list.len() {
            let (lid, lvar) = ctx.local_list[i];
            let vu = lvar.index() as usize;
            if vu < var_sets.len() && !var_sets[vu].is_static() {
                let _ = table.local_var_loans.insert(lid, var_sets[vu].clone_set());
            }
        }
    }

    /// Collects and infers `FnLoanSig` for every function, method, and effect op in `items`.
    fn collect_fn_sigs_in_items(
        &mut self,
        items: &[ItemId],
        ast: &AstArena,
        res_map: &ResolveMap,
        types: &TypeTable,
        ext: &ExternOwnershipMap,
        span_to_def: &HashMap<(u32, u32, u32), DefId>,
        table: &mut LoanTable,
        depth: usize,
    ) with Diag + Alloc
        decreases depth
    {
        if depth == 0usize {
            return;
        }
        let next_depth = depth - 1usize;
        for i in 0usize..items.len() {
            let item_id = items[i];
            match ast.items.get(item_id) {
                Option::None => {}
                Option::Some(item) => match &item.kind {
                    ItemKind::Fn(fn_item) => {
                        match res_map.item_defs.get(&item_id) {
                            Option::Some(def) => {
                                self.bind_fn_from_sources(*def, fn_item, ast, types, ext);
                                let sig = self.compute_fn_loan_sig_with_ext(
                                    *def,
                                    fn_item.tail.loans.as_ref(),
                                    types,
                                    ext,
                                );
                                if sig.returns_loans && table.stats.view_returning_fns < u32::MAX {
                                    table.stats.view_returning_fns += 1u32;
                                }
                                let _ = table.fn_sigs.insert(*def, sig);
                            }
                            Option::None => {}
                        }
                    }
                    ItemKind::Impl(impl_item) => {
                        for m in 0usize..impl_item.members.len() {
                            match &impl_item.members[m].kind {
                                ImplMemberKind::Fn(fn_item) => {
                                    match find_member_def(impl_item.members[m].span, span_to_def) {
                                        Option::Some(def) => {
                                            self.bind_fn_from_sources(def, fn_item, ast, types, ext);
                                            let sig = self.compute_fn_loan_sig_with_ext(
                                                def,
                                                fn_item.tail.loans.as_ref(),
                                                types,
                                                ext,
                                            );
                                            if sig.returns_loans && table.stats.view_returning_fns < u32::MAX {
                                                table.stats.view_returning_fns += 1u32;
                                            }
                                            let _ = table.fn_sigs.insert(def, sig);
                                        }
                                        Option::None => {}
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                    ItemKind::Trait(trait_item) => {
                        for m in 0usize..trait_item.members.len() {
                            match &trait_item.members[m].kind {
                                TraitMemberKind::Fn(fn_item) => {
                                    match find_member_def(trait_item.members[m].span, span_to_def) {
                                        Option::Some(def) => {
                                            self.bind_fn_from_sources(def, fn_item, ast, types, ext);
                                            let sig = self.compute_fn_loan_sig_with_ext(
                                                def,
                                                fn_item.tail.loans.as_ref(),
                                                types,
                                                ext,
                                            );
                                            if sig.returns_loans && table.stats.view_returning_fns < u32::MAX {
                                                table.stats.view_returning_fns += 1u32;
                                            }
                                            let _ = table.fn_sigs.insert(def, sig);
                                        }
                                        Option::None => {}
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                    ItemKind::Effect(eff_item) => {
                        for m in 0usize..eff_item.members.len() {
                            match &eff_item.members[m].kind {
                                EffectMemberKind::Op(op) => {
                                    match find_member_def(op.span, span_to_def) {
                                        Option::Some(def) => {
                                            let sig = self.compute_fn_loan_sig_with_ext(
                                                def,
                                                Option::None,
                                                types,
                                                ext,
                                            );
                                            let _ = table.fn_sigs.insert(def, sig);
                                        }
                                        Option::None => {}
                                    }
                                }
                                EffectMemberKind::GhostFn { func, .. } => {
                                    match find_member_def(eff_item.members[m].span, span_to_def) {
                                        Option::Some(def) => {
                                            let sig = self.compute_fn_loan_sig_with_ext(
                                                def,
                                                func.tail.loans.as_ref(),
                                                types,
                                                ext,
                                            );
                                            let _ = table.fn_sigs.insert(def, sig);
                                        }
                                        Option::None => {}
                                    }
                                }
                            }
                        }
                    }
                    ItemKind::Mod(m) => match &m.inline_body {
                        Option::Some(body) => {
                            let mut sub: Vec<ItemId> = Vec::new();
                            for k in 0u32..body.items.len() {
                                sub.push(body.items.at(k));
                            }
                            self.collect_fn_sigs_in_items(
                                sub.as_slice(),
                                ast,
                                res_map,
                                types,
                                ext,
                                span_to_def,
                                table,
                                next_depth,
                            );
                        }
                        Option::None => {}
                    },
                    _ => {}
                },
            }
        }
    }

    /// Solves every function and method body contained inside `items`.
    fn solve_fn_bodies_in_items(
        &mut self,
        items: &[ItemId],
        ast: &AstArena,
        res_map: &ResolveMap,
        types: &TypeTable,
        ext: &ExternOwnershipMap,
        span_to_def: &HashMap<(u32, u32, u32), DefId>,
        table: &mut LoanTable,
        depth: usize,
    ) with Diag + Alloc
        decreases depth
    {
        if depth == 0usize {
            return;
        }
        let next_depth = depth - 1usize;
        for i in 0usize..items.len() {
            let item_id = items[i];
            match ast.items.get(item_id) {
                Option::None => {}
                Option::Some(item) => match &item.kind {
                    ItemKind::Fn(fn_item) => match res_map.item_defs.get(&item_id) {
                        Option::Some(def) => {
                            self.solve_fn_body(*def, fn_item, ast, res_map, types, ext, table);
                        }
                        Option::None => {}
                    },
                    ItemKind::Impl(impl_item) => {
                        for m in 0usize..impl_item.members.len() {
                            match &impl_item.members[m].kind {
                                ImplMemberKind::Fn(fn_item) => {
                                    match find_member_def(impl_item.members[m].span, span_to_def) {
                                        Option::Some(def) => {
                                            self.solve_fn_body(def, fn_item, ast, res_map, types, ext, table);
                                        }
                                        Option::None => {}
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                    ItemKind::Trait(trait_item) => {
                        for m in 0usize..trait_item.members.len() {
                            match &trait_item.members[m].kind {
                                TraitMemberKind::Fn(fn_item) => {
                                    match find_member_def(trait_item.members[m].span, span_to_def) {
                                        Option::Some(def) => {
                                            self.solve_fn_body(def, fn_item, ast, res_map, types, ext, table);
                                        }
                                        Option::None => {}
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                    ItemKind::Mod(m) => match &m.inline_body {
                        Option::Some(body) => {
                            let mut sub: Vec<ItemId> = Vec::new();
                            for k in 0u32..body.items.len() {
                                sub.push(body.items.at(k));
                            }
                            self.solve_fn_bodies_in_items(
                                sub.as_slice(),
                                ast,
                                res_map,
                                types,
                                ext,
                                span_to_def,
                                table,
                                next_depth,
                            );
                        }
                        Option::None => {}
                    },
                    _ => {}
                },
            }
        }
    }

    /// Solves loan sets (or named-lifetime fallback named lifetimes) across every function in the crate,
    /// rejecting any local loan escaping a function return or outliving its borrowed root.
    pub fn solve_crate(
        &mut self,
        files: &[AstFile],
        ast: &AstArena,
        res_map: &ResolveMap,
        types: &TypeTable,
    ) -> (table: LoanTable) with Diag + Alloc
        requires files.len() > 0usize
        ensures table.mode == self.solver_mode()
    {
        let empty_ext = ExternOwnershipMap::new();
        self.solve_crate_with_extern(files, ast, res_map, types, &empty_ext)
    }

    /// Solves loan sets across every function in the crate using cross-crate `ext` metadata
    /// (view-holding external ADTs, method receiver passing modes, and external `FnLoanSig`s).
    pub fn solve_crate_with_extern(
        &mut self,
        files: &[AstFile],
        ast: &AstArena,
        res_map: &ResolveMap,
        types: &TypeTable,
        ext: &ExternOwnershipMap,
    ) -> (table: LoanTable) with Diag + Alloc
        requires files.len() > 0usize
        ensures table.mode == self.solver_mode()
    {
        let mut table = LoanTable {
            mode: self.mode,
            fn_sigs: HashMap::new(),
            adt_carries_loans: HashMap::new(),
            local_loans: Vec::new(),
            expr_loans: HashMap::new(),
            local_var_loans: HashMap::new(),
            fallback_outlives: Vec::new(),
            stats: LoanMeasurementStats {
                view_holding_fields: 0u32,
                view_returning_fns: 0u32,
                accepted_by_inferred: 0u32,
                rejected_by_inferred: 0u32,
            },
        };

        // Gather all top-level item IDs across all files.
        let mut top_items: Vec<ItemId> = Vec::new();
        for f in 0usize..files.len() {
            let file = &files[f];
            for k in 0u32..file.items.len() {
                top_items.push(file.items.at(k));
            }
        }

        // Phase 1: Transitive struct/enum carried-loan least fixpoint.
        let mod_depth = ast.items.len() + 2usize;
        let type_depth = ast.types.len() + 2usize;
        let mut adt_items: Vec<ItemId> = Vec::new();
        collect_adt_items(top_items.as_slice(), ast, &mut adt_items, mod_depth);

        let max_adt_iters = adt_items.len() + 2usize;
        let mut adt_iter: usize = 0usize;
        let mut adt_changed = true;
        while adt_changed && adt_iter < max_adt_iters
            invariant adt_iter <= max_adt_iters
            decreases max_adt_iters - adt_iter
        {
            adt_changed = false;
            for i in 0usize..adt_items.len() {
                let item_id = adt_items[i];
                let def = match res_map.item_defs.get(&item_id) {
                    Option::Some(d) => *d,
                    Option::None => continue,
                };
                let already = match self.adt_carries_loans.get(&def) {
                    Option::Some(v) => *v,
                    Option::None => false,
                };
                if already {
                    continue;
                }
                let carries = match ast.items.get(item_id) {
                    Option::Some(item) => match &item.kind {
                        ItemKind::Struct(s) => {
                            let (c, _) = struct_body_loan_scan(
                                &s.body,
                                ast,
                                res_map,
                                &self.adt_carries_loans,
                                &ext.adt_carries_loans,
                                type_depth,
                            );
                            c
                        }
                        ItemKind::Enum(e) => {
                            let (c, _) = enum_loan_scan(
                                e,
                                ast,
                                res_map,
                                &self.adt_carries_loans,
                                &ext.adt_carries_loans,
                                type_depth,
                            );
                            c
                        }
                        _ => false,
                    },
                    Option::None => false,
                };
                if carries {
                    let _ = self.adt_carries_loans.insert(def, true);
                    adt_changed = true;
                }
            }
            adt_iter += 1usize;
        }

        // Count total view-holding fields once the ADT fixpoint has converged and export flags.
        for i in 0usize..adt_items.len() {
            match res_map.item_defs.get(&adt_items[i]) {
                Option::Some(def) => match self.adt_carries_loans.get(def) {
                    Option::Some(true) => {
                        let _ = table.adt_carries_loans.insert(*def, true);
                    }
                    _ => {}
                },
                Option::None => {}
            }
            match ast.items.get(adt_items[i]) {
                Option::Some(item) => match &item.kind {
                    ItemKind::Struct(s) => {
                        let (_, vf) = struct_body_loan_scan(
                            &s.body,
                            ast,
                            res_map,
                            &self.adt_carries_loans,
                            &ext.adt_carries_loans,
                            type_depth,
                        );
                        if table.stats.view_holding_fields <= u32::MAX - vf {
                            table.stats.view_holding_fields += vf;
                        }
                    }
                    ItemKind::Enum(e) => {
                        let (_, vf) = enum_loan_scan(
                            e,
                            ast,
                            res_map,
                            &self.adt_carries_loans,
                            &ext.adt_carries_loans,
                            type_depth,
                        );
                        if table.stats.view_holding_fields <= u32::MAX - vf {
                            table.stats.view_holding_fields += vf;
                        }
                    }
                    _ => {}
                },
                Option::None => {}
            }
        }

        // Build a one-pass O(D) declaration-span index for O(1) impl/trait/effect member lookup.
        let span_to_def = build_span_def_index(res_map);

        // Phase 2: Infer function/method/effect-op loan signatures.
        self.collect_fn_sigs_in_items(
            top_items.as_slice(),
            ast,
            res_map,
            types,
            ext,
            &span_to_def,
            &mut table,
            mod_depth,
        );

        // Phase 3: Intraprocedural constraint generation & least-fixpoint solving per body.
        self.solve_fn_bodies_in_items(
            top_items.as_slice(),
            ast,
            res_map,
            types,
            ext,
            &span_to_def,
            &mut table,
            mod_depth,
        );

        table
    }
}

/// Packs a `Span` into a hashable `(file_id, lo, hi)` tuple key for O(1) span-to-def indexing.
fn span_key(sp: Span) -> (u32, u32, u32) {
    (sp.file.index(), sp.lo, sp.hi)
}

/// Builds a one-pass O(D) declaration-span index mapping each first-seen `DefInfo.span` to its `DefId`.
fn build_span_def_index(res_map: &ResolveMap) -> HashMap<(u32, u32, u32), DefId> with Alloc {
    let mut index: HashMap<(u32, u32, u32), DefId> = HashMap::new();
    for i in 0usize..res_map.defs.len() {
        let key = span_key(res_map.defs[i].span);
        if !index.contains_key(&key) {
            let _ = index.insert(key, res_map.defs[i].id);
        }
    }
    index
}

/// Resolves an impl/trait/effect member `DefId` by its declaration span in O(1).
fn find_member_def(
    span: Span,
    span_to_def: &HashMap<(u32, u32, u32), DefId>,
) -> Option<DefId> {
    match span_to_def.get(&span_key(span)) {
        Option::Some(def) => Option::Some(*def),
        Option::None => Option::None,
    }
}

/// Recursively walks block `block_id` looking for the first `self` path resolving to a `LocalId`,
/// visiting only this body's own AST nodes (O(body_size), stopping immediately on the first hit).
fn find_self_local_in_block(
    block_id: BlockId,
    ast: &AstArena,
    res_map: &ResolveMap,
    depth: usize,
) -> Option<LocalId>
    decreases depth
{
    if depth == 0usize {
        return Option::None;
    }
    let next_depth = depth - 1usize;
    let block = match ast.blocks.get(block_id) {
        Option::Some(b) => b,
        Option::None => return Option::None,
    };
    for i in 0u32..block.stmts.len() {
        match ast.stmts.get(block.stmts.at(i)) {
            Option::None => {}
            Option::Some(stmt) => match &stmt.kind {
                StmtKind::Let { init, else_block, .. } => {
                    match find_self_local_in_expr(*init, ast, res_map, next_depth) {
                        Option::Some(lid) => return Option::Some(lid),
                        Option::None => {}
                    }
                    match else_block {
                        Option::Some(eb) => {
                            match find_self_local_in_block(*eb, ast, res_map, next_depth) {
                                Option::Some(lid) => return Option::Some(lid),
                                Option::None => {}
                            }
                        }
                        Option::None => {}
                    }
                }
                StmtKind::Assign { lhs, rhs, .. } | StmtKind::GhostAssign { lhs, rhs, .. } => {
                    match find_self_local_in_expr(*lhs, ast, res_map, next_depth) {
                        Option::Some(lid) => return Option::Some(lid),
                        Option::None => {}
                    }
                    match find_self_local_in_expr(*rhs, ast, res_map, next_depth) {
                        Option::Some(lid) => return Option::Some(lid),
                        Option::None => {}
                    }
                }
                StmtKind::Expr { expr, .. }
                | StmtKind::GhostBlock(expr)
                | StmtKind::GhostExpr { expr, .. }
                | StmtKind::Assert { pred: expr, .. } => {
                    match find_self_local_in_expr(*expr, ast, res_map, next_depth) {
                        Option::Some(lid) => return Option::Some(lid),
                        Option::None => {}
                    }
                }
                StmtKind::Defer(db) => {
                    match find_self_local_in_block(*db, ast, res_map, next_depth) {
                        Option::Some(lid) => return Option::Some(lid),
                        Option::None => {}
                    }
                }
                StmtKind::Empty | StmtKind::LocalItem(_) => {}
            },
        }
    }
    match block.tail {
        Option::Some(te) => find_self_local_in_expr(te, ast, res_map, next_depth),
        Option::None => Option::None,
    }
}

/// Recursively walks expression `expr_id` looking for the first `self` path resolving to a `LocalId`.
fn find_self_local_in_expr(
    expr_id: ExprId,
    ast: &AstArena,
    res_map: &ResolveMap,
    depth: usize,
) -> Option<LocalId>
    decreases depth
{
    if depth == 0usize {
        return Option::None;
    }
    let next_depth = depth - 1usize;
    let expr = match ast.exprs.get(expr_id) {
        Option::Some(e) => e,
        Option::None => return Option::None,
    };
    match &expr.kind {
        ExprKind::Path(tp) => {
            if tp.segs.len() == 1usize {
                match tp.segs[0usize].kind {
                    PathSegKind::SelfLower(_) => match res_map.expr_res.get(&expr_id) {
                        Option::Some(Resolution::Local(lid)) => return Option::Some(*lid),
                        _ => {}
                    },
                    _ => {}
                }
            }
            Option::None
        }
        ExprKind::Field { base, .. }
        | ExprKind::TupleIndex { base, .. }
        | ExprKind::Try(base)
        | ExprKind::Unary { operand: base, .. }
        | ExprKind::Cast { expr: base, .. }
        | ExprKind::Labeled { body: base, .. }
        | ExprKind::CondLet { scrutinee: base, .. } => {
            find_self_local_in_expr(*base, ast, res_map, next_depth)
        }
        ExprKind::Binary { lhs, rhs, .. }
        | ExprKind::Index { base: lhs, index: rhs }
        | ExprKind::Repeat { elem: lhs, count: rhs } => {
            match find_self_local_in_expr(*lhs, ast, res_map, next_depth) {
                Option::Some(lid) => Option::Some(lid),
                Option::None => find_self_local_in_expr(*rhs, ast, res_map, next_depth),
            }
        }
        ExprKind::Range { lo, hi, .. } => {
            match lo {
                Option::Some(e) => match find_self_local_in_expr(*e, ast, res_map, next_depth) {
                    Option::Some(lid) => return Option::Some(lid),
                    Option::None => {}
                },
                Option::None => {}
            }
            match hi {
                Option::Some(e) => find_self_local_in_expr(*e, ast, res_map, next_depth),
                Option::None => Option::None,
            }
        }
        ExprKind::Call { callee, args } => {
            match find_self_local_in_expr(*callee, ast, res_map, next_depth) {
                Option::Some(lid) => return Option::Some(lid),
                Option::None => {}
            }
            for i in 0usize..args.len() {
                match find_self_local_in_expr(args[i].expr, ast, res_map, next_depth) {
                    Option::Some(lid) => return Option::Some(lid),
                    Option::None => {}
                }
            }
            Option::None
        }
        ExprKind::MethodCall { receiver, args, .. } => {
            match find_self_local_in_expr(*receiver, ast, res_map, next_depth) {
                Option::Some(lid) => return Option::Some(lid),
                Option::None => {}
            }
            for i in 0usize..args.len() {
                match find_self_local_in_expr(args[i].expr, ast, res_map, next_depth) {
                    Option::Some(lid) => return Option::Some(lid),
                    Option::None => {}
                }
            }
            Option::None
        }
        ExprKind::Tuple(args) => {
            for i in 0usize..args.len() {
                match find_self_local_in_expr(args[i].expr, ast, res_map, next_depth) {
                    Option::Some(lid) => return Option::Some(lid),
                    Option::None => {}
                }
            }
            Option::None
        }
        ExprKind::Array(elems) => {
            for i in 0usize..elems.len() {
                match find_self_local_in_expr(elems[i], ast, res_map, next_depth) {
                    Option::Some(lid) => return Option::Some(lid),
                    Option::None => {}
                }
            }
            Option::None
        }
        ExprKind::StructLit { fields, base, .. } => {
            for i in 0usize..fields.len() {
                match &fields[i] {
                    FieldInitAst::Field { value: Option::Some(v), .. } => {
                        match find_self_local_in_expr(*v, ast, res_map, next_depth) {
                            Option::Some(lid) => return Option::Some(lid),
                            Option::None => {}
                        }
                    }
                    _ => {}
                }
            }
            match base {
                Option::Some(b) => find_self_local_in_expr(*b, ast, res_map, next_depth),
                Option::None => Option::None,
            }
        }
        ExprKind::Return(opt) | ExprKind::Break { value: opt, .. } | ExprKind::Resume(opt) => {
            match opt {
                Option::Some(e) => find_self_local_in_expr(*e, ast, res_map, next_depth),
                Option::None => Option::None,
            }
        }
        ExprKind::Block(bid) | ExprKind::Loop { body: bid, .. } | ExprKind::Quant { body: bid, .. } => {
            find_self_local_in_block(*bid, ast, res_map, next_depth)
        }
        ExprKind::While { cond, body, .. } => {
            match find_self_local_in_expr(*cond, ast, res_map, next_depth) {
                Option::Some(lid) => Option::Some(lid),
                Option::None => find_self_local_in_block(*body, ast, res_map, next_depth),
            }
        }
        ExprKind::For { iter_expr, body, .. } => {
            match find_self_local_in_expr(*iter_expr, ast, res_map, next_depth) {
                Option::Some(lid) => Option::Some(lid),
                Option::None => find_self_local_in_block(*body, ast, res_map, next_depth),
            }
        }
        ExprKind::If { cond, then_block, else_expr } => {
            match find_self_local_in_expr(*cond, ast, res_map, next_depth) {
                Option::Some(lid) => return Option::Some(lid),
                Option::None => {}
            }
            match find_self_local_in_block(*then_block, ast, res_map, next_depth) {
                Option::Some(lid) => return Option::Some(lid),
                Option::None => {}
            }
            match else_expr {
                Option::Some(ee) => find_self_local_in_expr(*ee, ast, res_map, next_depth),
                Option::None => Option::None,
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            match find_self_local_in_expr(*scrutinee, ast, res_map, next_depth) {
                Option::Some(lid) => return Option::Some(lid),
                Option::None => {}
            }
            for i in 0u32..arms.len() {
                match ast.arms.get(arms.at(i)) {
                    Option::Some(MatchArm::Arm { guard, body, .. }) => {
                        match guard {
                            Option::Some(g) => {
                                match find_self_local_in_expr(*g, ast, res_map, next_depth) {
                                    Option::Some(lid) => return Option::Some(lid),
                                    Option::None => {}
                                }
                            }
                            Option::None => {}
                        }
                        match body {
                            ArmBody::Expr(e) => {
                                match find_self_local_in_expr(*e, ast, res_map, next_depth) {
                                    Option::Some(lid) => return Option::Some(lid),
                                    Option::None => {}
                                }
                            }
                            ArmBody::Assign { lhs, rhs, .. } => {
                                match find_self_local_in_expr(*lhs, ast, res_map, next_depth) {
                                    Option::Some(lid) => return Option::Some(lid),
                                    Option::None => {}
                                }
                                match find_self_local_in_expr(*rhs, ast, res_map, next_depth) {
                                    Option::Some(lid) => return Option::Some(lid),
                                    Option::None => {}
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
            Option::None
        }
        ExprKind::Handle { scrutinee, arms, .. } => {
            match find_self_local_in_expr(*scrutinee, ast, res_map, next_depth) {
                Option::Some(lid) => return Option::Some(lid),
                Option::None => {}
            }
            for i in 0u32..arms.len() {
                match ast.handler_arms.get(arms.at(i)) {
                    Option::Some(arm) => match &arm.body {
                        ArmBody::Expr(e) => {
                            match find_self_local_in_expr(*e, ast, res_map, next_depth) {
                                Option::Some(lid) => return Option::Some(lid),
                                Option::None => {}
                            }
                        }
                        ArmBody::Assign { lhs, rhs, .. } => {
                            match find_self_local_in_expr(*lhs, ast, res_map, next_depth) {
                                Option::Some(lid) => return Option::Some(lid),
                                Option::None => {}
                            }
                            match find_self_local_in_expr(*rhs, ast, res_map, next_depth) {
                                Option::Some(lid) => return Option::Some(lid),
                                Option::None => {}
                            }
                        }
                    },
                    Option::None => {}
                }
            }
            Option::None
        }
        ExprKind::Closure { body, .. } => match body {
            ClosureBody::TypedBlock { body: bid, .. } => {
                find_self_local_in_block(*bid, ast, res_map, next_depth)
            }
            ClosureBody::Expr(ce) => find_self_local_in_expr(*ce, ast, res_map, next_depth),
            ClosureBody::Assign { lhs, rhs, .. } => {
                match find_self_local_in_expr(*lhs, ast, res_map, next_depth) {
                    Option::Some(lid) => Option::Some(lid),
                    Option::None => find_self_local_in_expr(*rhs, ast, res_map, next_depth),
                }
            }
        },
        ExprKind::Calc { start, steps } => {
            match find_self_local_in_expr(*start, ast, res_map, next_depth) {
                Option::Some(lid) => return Option::Some(lid),
                Option::None => {}
            }
            for i in 0usize..steps.len() {
                match find_self_local_in_expr(steps[i].rhs, ast, res_map, next_depth) {
                    Option::Some(lid) => return Option::Some(lid),
                    Option::None => {}
                }
            }
            Option::None
        }
        ExprKind::Lit(_)
        | ExprKind::QualPath(_)
        | ExprKind::Continue { .. }
        | ExprKind::Induction { .. }
        | ExprKind::Quote { .. }
        | ExprKind::Splice(_)
        | ExprKind::ByExpr(_)
        | ExprKind::Error => Option::None,
    }
}

/// Locates the `LocalId` assigned to a method's `self` receiver by walking `body_id`'s AST
/// (O(body_size), stopping on the first `self` path), falling back to the slot preceding
/// the first value parameter.
fn find_self_local_id(
    fn_item: &FnItem,
    body_id: BlockId,
    ast: &AstArena,
    res_map: &ResolveMap,
    pat_depth: usize,
) -> LocalId with Alloc {
    let body_depth = ast.exprs.len() + ast.blocks.len() + 8usize;
    match find_self_local_in_block(body_id, ast, res_map, body_depth) {
        Option::Some(lid) => return lid,
        Option::None => {}
    }
    if fn_item.params.params.len() > 0usize {
        let mut first_pl: Vec<LocalId> = Vec::new();
        collect_pat_locals(fn_item.params.params[0usize].pat, ast, res_map, &mut first_pl, pat_depth);
        if first_pl.len() > 0usize && first_pl[0usize].index() > 0u32 {
            return LocalId(first_pl[0usize].index() - 1u32);
        }
    }
    LocalId(0u32)
}

// ---- Laws -------------------------------------------------------------------------------------------

/// A `&mut` parameter NEVER contributes its referent to a return loan set.
#[simp]
pub law mut_ref_never_contributes_referent(carries: bool)
    ensures !param_contribution(ParamPassing::MutRef, carries).includes_referent
    by simp([param_contribution]);

/// `from *p` on a `&T` or `&mut T` parameter borrows ONLY `*p`'s carried loans and NEVER freezes
/// `p`'s referent (`Lexer::text(&self, sp: Span) -> &[u8] from *self`,
/// `NdjsonReader::next_line_raw(&mut self) -> Option<&[u8]> from *self`).
#[simp]
pub law from_deref_shared_ref_never_freezes_param(carries: bool)
    ensures from_source_contribution(true, ParamPassing::SharedRef, carries)
        == Result::Ok(ParamLoanContribution {
            includes_referent: false,
            includes_carried: carries,
        })
        && from_source_contribution(true, ParamPassing::MutRef, carries)
        == Result::Ok(ParamLoanContribution {
            includes_referent: false,
            includes_carried: carries,
        })
    by simp([from_source_contribution]);

/// `from *p` on a by-value parameter is always rejected (`FromSourceErr::DerefRequiresSharedRef`).
#[simp]
pub law from_deref_non_shared_ref_err(carries: bool)
    ensures from_source_contribution(true, ParamPassing::ByValue, carries)
        == Result::Err(FromSourceErr::DerefRequiresSharedRef)
    by simp([from_source_contribution]);

/// Both `&self` and `&mut self` methods use receiver elision; free functions and by-value `self`
/// methods default to the union over all parameters.
#[simp]
pub law receiver_elision_cases()
    ensures uses_receiver_elision(Option::Some(ParamPassing::SharedRef))
        && uses_receiver_elision(Option::Some(ParamPassing::MutRef))
        && !uses_receiver_elision(Option::Some(ParamPassing::ByValue))
        && !uses_receiver_elision(Option::None)
    by simp([uses_receiver_elision]);
