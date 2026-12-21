//! Declarative `lean4lean` specification of kernel environments, declarations, quotient
//! constants, and the strict two-axiom structured-name allowlist (`kernel/spec/env.tl`).
//!
//! Pure ghost metatheory corresponding to `Lean4Lean/Theory/{VEnv,VDecl,Quot,ProjectionInfo,
//! ProjectionFieldType}.lean` and the patterns of `Theory/Typing/Pattern.lean`. The dependent types
//! of the patterns (`Path`, `RHS p`, `Check p`) are tl types with a well-formedness predicate.

use crate::spec::expr::{VExpr};
use crate::spec::expr::{vexpr_beq_refl, vexpr_beq_sound};
use crate::spec::level::{VLevel, VName};
use std::alloc::string::String;
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::ghost_num::{Nat, Prop};
use lang::option::Option;
use lang::seq::Seq;
use std::spec::map::Map;
use std::spec::set::Set;
use tactics_api::attrs::simp;

/// Typed constant entry in the abstract environment.
pub ghost struct VConstant {
    pub uvars: Nat,
    pub r#type: VExpr,
}

impl Copy for VConstant {
    open(pub) fn copy(&self) -> (r: VConstant) ensures r == *self { *self }
}

/// Closed definitional-equality axiom in the environment (`lhs ≡ rhs : ty` under `uvars` levels).
pub ghost struct VDefEq {
    pub uvars: Nat,
    pub lhs: VExpr,
    pub rhs: VExpr,
    pub r#type: VExpr,
}

impl Copy for VDefEq {
    open(pub) fn copy(&self) -> (r: VDefEq) ensures r == *self { *self }
}

impl VDefEq {
    /// Constructive structural equality on definitional equations.
    pub open(pub) ghost fn beq(self, other: VDefEq) -> bool {
        self.uvars == other.uvars
            && self.lhs.beq(other.lhs)
            && self.rhs.beq(other.rhs)
            && self.r#type.beq(other.r#type)
    }
}

pub law vdefeq_beq_unfold(a: VDefEq, b: VDefEq)
    ensures a.beq(b) == (a.uvars == b.uvars && a.lhs.beq(b.lhs) && a.rhs.beq(b.rhs) && a.r#type.beq(b.r#type))
{ by crush([VDefEq::beq]) }

pub law vdefeq_conjuncts(u: Nat, v: Nat, p: bool, q: bool, s: bool, r: bool)
    requires r == true
    requires r == (u == v && p && q && s)
    ensures u == v
    ensures p == true
    ensures q == true
    ensures s == true
{ by crush }

pub law vdefeq_eta(a: VDefEq)
    ensures a == (VDefEq { uvars: a.uvars, lhs: a.lhs, rhs: a.rhs, r#type: a.r#type })
{
    match a { VDefEq { uvars, lhs, rhs, r#type } => by crush }
}

pub law vdefeq_mk(u1: Nat, l1: VExpr, r1: VExpr, t1: VExpr, u2: Nat, l2: VExpr, r2: VExpr, t2: VExpr)
    requires u1 == u2
    requires l1 == l2
    requires r1 == r2
    requires t1 == t2
    ensures (VDefEq { uvars: u1, lhs: l1, rhs: r1, r#type: t1 }) == (VDefEq { uvars: u2, lhs: l2, rhs: r2, r#type: t2 })
{ by crush }

pub law vdefeq_chain(a: VDefEq, x: VDefEq, y: VDefEq, b: VDefEq)
    requires a == x
    requires x == y
    requires b == y
    ensures a == b
{ by crush }

pub law vdefeq_beq_sound(a: VDefEq, b: VDefEq)
    ensures a.beq(b) == true ==> a == b
{
    if a.beq(b) {
        vdefeq_beq_unfold(a, b);
        vdefeq_conjuncts(a.uvars, b.uvars, a.lhs.beq(b.lhs), a.rhs.beq(b.rhs), a.r#type.beq(b.r#type), a.beq(b));
        vexpr_beq_sound(a.lhs, b.lhs);
        vexpr_beq_sound(a.rhs, b.rhs);
        vexpr_beq_sound(a.r#type, b.r#type);
        assert(a.lhs == b.lhs) by crush;
        assert(a.rhs == b.rhs) by crush;
        assert(a.r#type == b.r#type) by crush;
        vdefeq_mk(a.uvars, a.lhs, a.rhs, a.r#type, b.uvars, b.lhs, b.rhs, b.r#type);
        vdefeq_eta(a);
        vdefeq_eta(b);
        vdefeq_chain(a, VDefEq { uvars: a.uvars, lhs: a.lhs, rhs: a.rhs, r#type: a.r#type },
            VDefEq { uvars: b.uvars, lhs: b.lhs, rhs: b.rhs, r#type: b.r#type }, b);
        by crush
    } else { by crush }
}

pub law vdefeq_beq_complete(a: VDefEq, b: VDefEq)
    ensures a == b ==> a.beq(b) == true
{
    vexpr_beq_refl(a.lhs);
    vexpr_beq_refl(a.rhs);
    vexpr_beq_refl(a.r#type);
    by crush([VDefEq::beq])
}

impl Eq for VDefEq {
    open(pub) fn eq(&self, other: &VDefEq) -> bool { self.beq(*other) }
    law eq_spec(a, b) {
        vdefeq_beq_sound(a, b);
        vdefeq_beq_complete(a, b);
        by crush([Self::eq])
    }
}

// ---- Projections (`Theory/ProjectionInfo.lean`, `Theory/ProjectionFieldType.lean`) ----------------

/// The data of a structure's primitive projections (`Lean4Lean.VProjectionInfo`).
pub ghost struct VProjectionInfo {
    pub uvars: Nat,
    pub nparams: Nat,
    pub nindices: Nat,
    pub resultLevel: VLevel,
    pub ctorName: VName,
    pub ctorType: VExpr,
}

impl Copy for VProjectionInfo {
    open(pub) fn copy(&self) -> (r: VProjectionInfo) ensures r == *self { *self }
}

/// A registered structure (`Lean4Lean.VProjectionEntry`).
pub ghost struct VProjectionEntry {
    pub typeName: VName,
    pub info: VProjectionInfo,
}

impl Copy for VProjectionEntry {
    open(pub) fn copy(&self) -> (r: VProjectionEntry) ensures r == *self { *self }
}

impl VProjectionInfo {
    /// The constructor's fields: its `forall` arity beyond the parameters (truncated, as `Nat`).
    pub open(pub) ghost fn numFields(self) -> Nat {
        if self.ctorType.forallArity() >= self.nparams { self.ctorType.forallArity() - self.nparams } else { 0 }
    }

    /// The type of field `index` of `major`, a value of the structure at `levels` and `params`.
    pub open(pub) ghost fn fieldType(
        self, typeName: VName, levels: Seq<VLevel>, params: Seq<VExpr>, index: Nat, major: VExpr,
    ) -> Option<VExpr> {
        if levels.len() != self.uvars || params.len() != self.nparams {
            Option::None
        } else {
            match instantiateProjectionParameters(self.ctorType.instL(levels), params) {
                Option::None => Option::None,
                Option::Some(rest) => instantiateProjectionFields(typeName, major, index, 0, index + 1, rest),
            }
        }
    }
}

/// Instantiates the leading `forall`s of `ty` with `params`.
pub open(pub) ghost fn instantiateProjectionParameters(ty: VExpr, params: Seq<VExpr>) -> Option<VExpr>
    decreases params.len()
{
    if params.len() == 0 {
        Option::Some(ty)
    } else {
        match ty {
            VExpr::forallE(_, body) =>
                instantiateProjectionParameters(body.inst(params.index_at(0)), params.subrange(1, params.len())),
            _ => Option::None,
        }
    }
}

/// The domain of field `wanted`, each earlier field instantiated by its projection of `major`.
pub open(pub) ghost fn instantiateProjectionFields(
    typeName: VName, major: VExpr, wanted: Nat, current: Nat, fuel: Nat, ty: VExpr,
) -> Option<VExpr>
    decreases fuel
{
    if fuel == 0 {
        Option::None
    } else {
        match ty {
            VExpr::forallE(domain, body) =>
                if wanted == current {
                    Option::Some(domain)
                } else {
                    instantiateProjectionFields(
                        typeName, major, wanted, current + 1, fuel - 1,
                        body.inst(VExpr::proj(typeName, current, major)),
                    )
                },
            _ => Option::None,
        }
    }
}

/// The projections of the first `n` fields of `e`, which `structEta` applies the constructor to.
pub open(pub) ghost fn proj_fields(typeName: VName, e: VExpr, n: Nat) -> Seq<VExpr>
    decreases n
{
    if n == 0 {
        Seq::empty()
    } else {
        proj_fields(typeName, e, n - 1).push(VExpr::proj(typeName, n - 1, e))
    }
}

// ---- Reduction rules (`Theory/Typing/Pattern.lean`) -----------------------------------------------

/// One typed side condition of a reduction rule instance.
pub ghost struct VPatCheck {
    pub lhs: VExpr,
    pub rhs: VExpr,
    pub ty: VExpr,
}

impl Copy for VPatCheck {
    open(pub) fn copy(&self) -> (r: VPatCheck) ensures r == *self { *self }
}

/// The shape of a reduction rule's redex (`Lean4Lean.Pattern`).
pub ghost enum Pattern {
    r#const(VName),
    app(Pattern, Pattern),
    var(Pattern),
}

impl Copy for Pattern {
    open(pub) fn copy(&self) -> (r: Pattern) ensures r == *self { *self }
}

/// A hole of a pattern. `Lean4Lean.Pattern.Path` computes the type of one pattern's holes (empty at
/// a `const`, a `Sum` at an `app`, an `Option` at a `var`); tl has no types computed from a value,
/// so this is the type of all holes, with the `Sum` and `Option` constructors, and `Pattern.Path`
/// says which are the pattern's.
pub ghost enum PatPath {
    inl(PatPath),
    inr(PatPath),
    none,
    some(PatPath),
}

impl Copy for PatPath {
    open(pub) fn copy(&self) -> (r: PatPath) ensures r == *self { *self }
}

impl Pattern {
    /// `x` is a hole of `self`.
    pub open(pub) ghost fn Path(self, x: PatPath) -> Prop {
        match self {
            Pattern::r#const(_) => false,
            Pattern::app(f, a) => match x {
                PatPath::inl(y) => f.Path(y),
                PatPath::inr(y) => a.Path(y),
                _ => false,
            },
            Pattern::var(f) => match x {
                PatPath::none => true,
                PatPath::some(y) => f.Path(y),
                _ => false,
            },
        }
    }
}

// The hole values `m2 : p.Path → VExpr` of a match are a function on all holes, `None` off the
// pattern's: the three below are lean4lean's `nofun`, `(·.elim a g)` and `Sum.elim g1 g2`.

pub open(pub) ghost fn holes_const() -> ghost fn(PatPath) -> Option<VExpr> {
    |_x: PatPath| Option::None
}

pub open(pub) ghost fn holes_var(g: ghost fn(PatPath) -> Option<VExpr>, a: VExpr) -> ghost fn(PatPath) -> Option<VExpr> {
    |x: PatPath| match x {
        PatPath::none => Option::Some(a),
        PatPath::some(y) => g(y),
        _ => Option::None,
    }
}

pub open(pub) ghost fn holes_app(g1: ghost fn(PatPath) -> Option<VExpr>, g2: ghost fn(PatPath) -> Option<VExpr>) -> ghost fn(PatPath) -> Option<VExpr> {
    |x: PatPath| match x {
        PatPath::inl(y) => g1(y),
        PatPath::inr(y) => g2(y),
        _ => Option::None,
    }
}

/// `p` matches `e` with head levels `m1` and hole values `m2` (`Lean4Lean.Pattern.Matches`).
pub ghost enum Matches(p: Pattern, e: VExpr, m1: Seq<VLevel>, m2: ghost fn(PatPath) -> Option<VExpr>) -> Prop {
    r#const(c: VName, ls: Seq<VLevel>)
        ensures Matches(Pattern::r#const(c), VExpr::r#const(c, ls), ls, holes_const()),
    var(f: Pattern, fe: VExpr, f1: Seq<VLevel>, g1: ghost fn(PatPath) -> Option<VExpr>, ae: VExpr)
        requires Matches(f, fe, f1, g1)
        ensures Matches(Pattern::var(f), VExpr::app(fe, ae), f1, holes_var(g1, ae)),
    app(f: Pattern, fe: VExpr, f1: Seq<VLevel>, g1: ghost fn(PatPath) -> Option<VExpr>, a: Pattern, ae: VExpr,
        f2: Seq<VLevel>, g2: ghost fn(PatPath) -> Option<VExpr>)
        requires Matches(f, fe, f1, g1)
        requires Matches(a, ae, f2, g2)
        ensures Matches(Pattern::app(f, a), VExpr::app(fe, ae), f1, holes_app(g1, g2)),
}

/// The value of a hole; `bvar 0` off the pattern's holes, which a `WF` template never reads on a match.
pub open(pub) ghost fn hole_value(o: Option<VExpr>) -> VExpr {
    match o {
        Option::Some(e) => e,
        Option::None => VExpr::bvar(0),
    }
}

/// A rule's reduct: a template over the pattern's holes (`Lean4Lean.Pattern.RHS p`). What the
/// dependent type of lean4lean says, that the holes are the pattern's and `fixed` is closed, is `WF`.
pub ghost enum PatRHS {
    fixed(VExpr),
    app(PatRHS, PatRHS),
    var(PatPath),
}

impl Copy for PatRHS {
    open(pub) fn copy(&self) -> (r: PatRHS) ensures r == *self { *self }
}

impl PatRHS {
    pub open(pub) ghost fn WF(self, p: Pattern) -> Prop {
        match self {
            PatRHS::fixed(c) => c.ClosedN(0),
            PatRHS::app(f, a) => f.WF(p) && a.WF(p),
            PatRHS::var(x) => p.Path(x),
        }
    }

    /// The reduct for a match with head levels `m1` and hole values `m2`.
    pub open(pub) ghost fn apply(self, m1: Seq<VLevel>, m2: ghost fn(PatPath) -> Option<VExpr>) -> VExpr {
        match self {
            PatRHS::fixed(c) => c.instL(m1),
            PatRHS::var(x) => hole_value(m2(x)),
            PatRHS::app(f, a) => VExpr::app(f.apply(m1, m2), a.apply(m1, m2)),
        }
    }

    /// The holes `self` mentions (`Lean4Lean.Pattern.RHS.Uses`).
    pub open(pub) ghost fn Uses(self, x: PatPath) -> Prop {
        match self {
            PatRHS::fixed(_) => false,
            PatRHS::var(y) => x == y,
            PatRHS::app(f, a) => f.Uses(x) || a.Uses(x),
        }
    }

    /// `m2` sends the holes `self` uses to the variables of a context of length `n`, a different one
    /// each and all of them (`Lean4Lean.Pattern.RHS.Generic`).
    pub open(pub) ghost fn Generic(self, m2: ghost fn(PatPath) -> Option<VExpr>, n: Nat) -> Prop {
        (forall x: PatPath { self.Uses(x) ==> exists i: Nat { i < n && m2(x) == Option::Some(VExpr::bvar(i)) } })
            && (forall x: PatPath, y: PatPath { self.Uses(x) && self.Uses(y) && m2(x) == m2(y) ==> x == y })
            && (forall i: Nat { i < n ==> exists x: PatPath { self.Uses(x) && m2(x) == Option::Some(VExpr::bvar(i)) } })
    }
}

/// A closed λ-template applied to arguments, the shape of a reduct
/// (`Lean4Lean.Pattern.RHS.TemplateHeaded`).
pub ghost enum TemplateHeaded(r: PatRHS) -> Prop {
    lam(dom: VExpr, body: VExpr)
        ensures TemplateHeaded(PatRHS::fixed(VExpr::lam(dom, body))),
    app(f: PatRHS, a: PatRHS)
        requires TemplateHeaded(f)
        ensures TemplateHeaded(PatRHS::app(f, a)),
}

/// A rule's side conditions (`Lean4Lean.Pattern.Check p`).
pub ghost enum PatCheck {
    r#true,
    defeq(PatRHS, PatRHS, PatCheck),
    nonzero(VLevel, PatCheck),
}

impl Copy for PatCheck {
    open(pub) fn copy(&self) -> (r: PatCheck) ensures r == *self { *self }
}

impl PatCheck {
    pub open(pub) ghost fn WF(self, p: Pattern) -> Prop {
        match self {
            PatCheck::r#true => true,
            PatCheck::defeq(a, b, rest) => a.WF(p) && b.WF(p) && rest.WF(p),
            PatCheck::nonzero(_, rest) => rest.WF(p),
        }
    }

    /// `chk` lists the side conditions of a match, one typed triple per `defeq`
    /// (`Lean4Lean.Pattern.Check.Realizes`).
    pub open(pub) ghost fn Realizes(self, m1: Seq<VLevel>, m2: ghost fn(PatPath) -> Option<VExpr>, chk: Seq<VPatCheck>) -> Prop {
        match self {
            PatCheck::r#true => chk.len() == 0,
            PatCheck::defeq(a, b, rest) => chk.len() != 0
                && chk.index_at(0).lhs == a.apply(m1, m2)
                && chk.index_at(0).rhs == b.apply(m1, m2)
                && rest.Realizes(m1, m2, chk.subrange(1, chk.len())),
            PatCheck::nonzero(_, _) => false,
        }
    }
}

/// A rule of `Lean4Lean.VEnv.pats`, lean4lean's `pats p r`: the pattern, the reduct and the side
/// conditions.
pub ghost struct VPatRule {
    pub pattern: Pattern,
    pub rhs: PatRHS,
    pub check: PatCheck,
}

impl Copy for VPatRule {
    open(pub) fn copy(&self) -> (r: VPatRule) ensures r == *self { *self }
}

/// The redex shapes the theory registers (`Lean4Lean.SimplePattern`): a recursor applied to `major`
/// arguments and then a constructor applied to `args`, or a definition's head.
pub ghost enum SimplePattern {
    iota(VName, Nat, VName, Nat),
    defn(VName),
}

impl Pattern {
    /// `self` applied to `n` holes (`Lean4Lean.Pattern.varN`).
    pub open(pub) ghost fn varN(self, n: Nat) -> Pattern
        decreases n
    {
        if n == 0 { self } else { Pattern::var(Pattern::varN(self, n - 1)) }
    }
}

impl SimplePattern {
    pub open(pub) ghost fn toPattern(self) -> Pattern {
        match self {
            SimplePattern::iota(r, m, c, n) => Pattern::app(Pattern::r#const(r).varN(m), Pattern::r#const(c).varN(n)),
            SimplePattern::defn(c) => Pattern::r#const(c),
        }
    }
}

/// The hole of argument `i < k` of a `varN k` spine (`Lean4Lean.Pattern.varN_pathOf`).
pub open(pub) ghost fn varN_pathOf(k: Nat, i: Nat) -> PatPath
    decreases k
{
    if k == 0 {
        PatPath::none
    } else if i == k - 1 {
        PatPath::none
    } else {
        PatPath::some(varN_pathOf(k - 1, i))
    }
}

/// The holes of the first `n` of the `m` arguments of an ι redex's recursor spine.
pub open(pub) ghost fn iota_rec_paths(m: Nat, n: Nat) -> Seq<PatPath>
    decreases n
{
    if n == 0 { Seq::empty() } else { iota_rec_paths(m, n - 1).push(PatPath::inl(varN_pathOf(m, n - 1))) }
}

/// The holes of the first `n` arguments after the `cnp` parameters of the constructor spine of `m`.
pub open(pub) ghost fn iota_ctor_paths(m: Nat, cnp: Nat, n: Nat) -> Seq<PatPath>
    decreases n
{
    if n == 0 { Seq::empty() } else { iota_ctor_paths(m, cnp, n - 1).push(PatPath::inr(varN_pathOf(m, cnp + (n - 1)))) }
}

/// The holes of an ι reduct (`Lean4Lean.SimplePattern.iotaPaths`): the recursor spine's first `k`
/// arguments of `k + nind`, then the constructor spine's last `nf` of `cnp + nf`.
pub open(pub) ghost fn iotaPaths(k: Nat, nind: Nat, cnp: Nat, nf: Nat) -> Seq<PatPath> {
    iota_rec_paths(k + nind, k) ++ iota_ctor_paths(cnp + nf, cnp, nf)
}

/// `base` applied to the holes `paths`, left to right (a `foldl`, written as the recursion it is).
pub open(pub) ghost fn iota_fold(base: PatRHS, paths: Seq<PatPath>) -> PatRHS
    decreases paths.len()
{
    if paths.len() == 0 {
        base
    } else {
        iota_fold(PatRHS::app(base, PatRHS::var(paths.index_at(0))), paths.subrange(1, paths.len()))
    }
}

/// The closed template `rhs` applied to the holes of `iotaPaths` (`Lean4Lean.SimplePattern.iotaRHS'`).
pub open(pub) ghost fn iotaRHS_prime(k: Nat, nind: Nat, cnp: Nat, nf: Nat, rhs: VExpr) -> PatRHS {
    iota_fold(PatRHS::fixed(rhs), iotaPaths(k, nind, cnp, nf))
}

/// The ι reduct of a recursor with `np` parameters, `nm` motives, `nmin` minors and `nind` indices
/// on a constructor with `cnp` parameters and `nf` fields (`Lean4Lean.SimplePattern.iotaRHS`).
pub open(pub) ghost fn iotaRHS(np: Nat, nm: Nat, nmin: Nat, nind: Nat, cnp: Nat, nf: Nat, rhs: VExpr) -> PatRHS {
    iotaRHS_prime(np + nm + nmin, nind, cnp, nf, rhs)
}

// ---- Environments (`Theory/VEnv.lean`) --------------------------------------------------------------

/// Abstract Lean 4 environment (`Lean4Lean.VEnv`): constants, definitional equations, reduction
/// rules and structures with primitive projections.
pub ghost struct VEnv {
    pub constants: Map<VName, VConstant>,
    pub defeqs: Set<VDefEq>,
    pub pats: Set<VPatRule>,
    pub projections: Set<VProjectionEntry>,
}

impl Copy for VEnv {
    open(pub) fn copy(&self) -> (r: VEnv) ensures r == *self { *self }
}

impl VEnv {
    /// Empty kernel environment.
    pub open(pub) ghost fn empty() -> VEnv {
        VEnv { constants: Map::empty(), defeqs: Set::empty(), pats: Set::empty(), projections: Set::empty() }
    }

    /// Propositional membership of a constant declaration name in `self`.
    pub open(pub) ghost fn contains(self, name: VName) -> Prop {
        self.constants.contains_key(name)
    }

    /// Adds a fresh constant (fails with `Option::None` on duplicate name).
    pub open(pub) ghost fn add_const(self, name: VName, ci: VConstant) -> Option<VEnv> {
        match self.constants.get(name) {
            Option::Some(_) => Option::None,
            Option::None => Option::Some(VEnv {
                constants: self.constants.insert(name, ci),
                defeqs: self.defeqs,
                pats: self.pats,
                projections: self.projections,
            }),
        }
    }

    /// Adjoins a definitional equation (`def` unfolding, recursor `iota`, or `Quot.lift`).
    pub open(pub) ghost fn add_defeq(self, df: VDefEq) -> VEnv {
        VEnv { constants: self.constants, defeqs: self.defeqs.insert(df), pats: self.pats, projections: self.projections }
    }

    /// Registers a reduction rule (`Lean4Lean.VEnv.addPat`).
    pub open(pub) ghost fn add_pat(self, p: Pattern, rhs: PatRHS, check: PatCheck) -> VEnv {
        VEnv {
            constants: self.constants,
            defeqs: self.defeqs,
            pats: self.pats.insert(VPatRule { pattern: p, rhs: rhs, check: check }),
            projections: self.projections,
        }
    }

    /// Registers a structure's projection entry (`Lean4Lean.VEnv.addProjection`).
    pub open(pub) ghost fn add_projection(self, entry: VProjectionEntry) -> VEnv {
        VEnv { constants: self.constants, defeqs: self.defeqs, pats: self.pats, projections: self.projections.insert(entry) }
    }

    /// `add_projection` for each entry in order (`Lean4Lean.VEnv.addProjections`).
    pub open(pub) ghost fn add_projections(self, entries: Seq<VProjectionEntry>) -> VEnv {
        entries.fold(self, |env, entry| env.add_projection(entry))
    }

    /// Adds the constants of a block, without their defining equations (`Lean4Lean.VEnv.addConsts`).
    pub open(pub) ghost fn add_consts(self, cis: Seq<VDefVal>) -> Option<VEnv> {
        cis.fold(Option::Some(self), |acc: Option<VEnv>, ci: VDefVal| match acc {
            Option::None => Option::None,
            Option::Some(env) => env.add_const(ci.toVConstVal.name, ci.toVConstVal.toVConstant),
        })
    }

    /// The defining equations of a block, after all of its constants (`Lean4Lean.VEnv.addDefEqs`).
    pub open(pub) ghost fn add_defeqs(self, cis: Seq<VDefVal>) -> VEnv {
        cis.fold(self, |env: VEnv, ci: VDefVal| env.add_defeq(ci.toDefEq()))
    }

    /// Monotone environment extension (`self <= other`).
    pub open(pub) ghost fn le(self, other: VEnv) -> Prop {
        (forall n: VName, ci: VConstant {
            self.constants.get(n) == Option::Some(ci) ==> other.constants.get(n) == Option::Some(ci)
        }) && self.defeqs.subset(other.defeqs)
            && self.pats.subset(other.pats) && self.projections.subset(other.projections)
    }
}

// ---- Kernel declarations (`Lean4Lean/Theory/VDecl.lean`) --------------------------------------------

pub ghost struct VConstVal {
    pub toVConstant: VConstant,
    pub name: VName,
}

pub ghost struct VDefVal {
    pub toVConstVal: VConstVal,
    pub value: VExpr,
}

impl VDefVal {
    pub open(pub) ghost fn toDefEq(self) -> VDefEq {
        VDefEq {
            uvars: self.toVConstVal.toVConstant.uvars,
            lhs: VExpr::r#const(self.toVConstVal.name, VLevel::params(self.toVConstVal.toVConstant.uvars)),
            rhs: self.value,
            r#type: self.toVConstVal.toVConstant.r#type,
        }
    }
}

/// One recursor computation (ι) rule (`Lean4Lean.VRecRule`, mirroring `Lean.RecursorRule`): firing on
/// constructor `ctor` (with `ctorParams` parameters and `nfields` non-parameter arguments) rewrites
/// to the closed reduct template `rhs`.
pub ghost struct VRecRule {
    pub ctor: VName,
    pub ctorParams: Nat,
    pub nfields: Nat,
    pub rhs: VExpr,
}

/// One type former of an inductive block, with its constructors (`Lean4Lean.VInductiveType`).
pub ghost struct VInductiveType {
    pub toVConstVal: VConstVal,
    pub numIndices: Nat,
    pub resultLevel: VLevel,
    pub ctors: Seq<VConstVal>,
}

/// A recursor (`Lean4Lean.VRecursor`, mirroring `Lean.RecursorVal`).
pub ghost struct VRecursor {
    pub toVConstVal: VConstVal,
    pub all: Seq<VName>,
    pub numParams: Nat,
    pub numMotives: Nat,
    pub numMinors: Nat,
    pub numIndices: Nat,
    pub k: bool,
    pub rules: Seq<VRecRule>,
}

impl VRecursor {
    /// The argument index of the major premise.
    pub open(pub) ghost fn getMajorIdx(self) -> Nat {
        self.numParams + self.numMotives + self.numMinors + self.numIndices
    }

    /// The argument index of the first index.
    pub open(pub) ghost fn getFirstIndexIdx(self) -> Nat {
        self.numParams + self.numMotives + self.numMinors
    }
}

/// An inductive declaration (`Lean4Lean.VInductDecl`).
pub ghost struct VInductDecl {
    pub uvars: Nat,
    pub nparams: Nat,
    pub types: Seq<VInductiveType>,
    pub isUnsafe: bool,
    pub recs: Seq<VRecursor>,
}

/// The names of `cs`.
pub open(pub) ghost fn const_names(cs: Seq<VConstVal>) -> Seq<VName> {
    cs.fold(Seq::empty(), |acc: Seq<VName>, c: VConstVal| acc.push(c.name))
}

/// The variables of the `n` common parameters beneath `depth` binders, first parameter first.
pub open(pub) ghost fn param_vars(n: Nat, depth: Nat) -> Seq<VExpr>
    decreases n
{
    if n == 0 { Seq::empty() } else { Seq::cons(VExpr::bvar(depth + (n - 1)), param_vars(n - 1, depth)) }
}

impl VInductDecl {
    pub open(pub) ghost fn typeConstants(self) -> Seq<VConstVal> {
        self.types.fold(Seq::empty(), |acc: Seq<VConstVal>, t: VInductiveType| acc.push(t.toVConstVal))
    }

    pub open(pub) ghost fn constructorConstants(self) -> Seq<VConstVal> {
        self.types.fold(Seq::empty(), |acc: Seq<VConstVal>, t: VInductiveType| acc ++ t.ctors)
    }

    pub open(pub) ghost fn sourceNames(self) -> Seq<VName> {
        const_names(self.typeConstants()) ++ const_names(self.constructorConstants())
    }

    /// Projection metadata, of the families with one constructor.
    pub open(pub) ghost fn projectionEntries(self) -> Seq<VProjectionEntry> {
        self.types.fold(Seq::empty(), |acc: Seq<VProjectionEntry>, t: VInductiveType|
            if t.ctors.len() == 1 {
                acc.push(VProjectionEntry {
                    typeName: t.toVConstVal.name,
                    info: VProjectionInfo {
                        uvars: self.uvars,
                        nparams: self.nparams,
                        nindices: t.numIndices,
                        resultLevel: t.resultLevel,
                        ctorName: t.ctors.index_at(0).name,
                        ctorType: t.ctors.index_at(0).toVConstant.r#type,
                    },
                })
            } else {
                acc
            })
    }

    pub open(pub) ghost fn paramVars(self, depth: Nat) -> Seq<VExpr> { param_vars(self.nparams, depth) }
}

/// The output of compiling an inductive declaration (`Lean4Lean.VInductBlock`).
pub ghost struct VInductBlock {
    pub types: Seq<VConstVal>,
    pub ctors: Seq<VConstVal>,
    pub recursors: Seq<VConstVal>,
    pub rules: Seq<VDefEq>,
    pub projections: Seq<VProjectionEntry>,
}

/// Top-level kernel declaration (`Lean4Lean.VDecl`).
pub ghost enum VDecl {
    axiom(VConstVal),
    def(VDefVal),
    opaque(VDefVal),
    example(VDefVal),
    quot,
    induct(VInductDecl),
    mutualDef(Seq<VDefVal>),
}

// ---- Concrete Quotient names, constants & strict two-axiom allowlist --------------------------------

pub open(pub) ghost fn eq_name() -> VName { VName::str(VName::anonymous, String::from_str("Eq")) }
pub open(pub) ghost fn quot_name() -> VName { VName::str(VName::anonymous, String::from_str("Quot")) }
pub open(pub) ghost fn quot_mk_name() -> VName { VName::str(VName::str(VName::anonymous, String::from_str("Quot")), String::from_str("mk")) }
pub open(pub) ghost fn quot_lift_name() -> VName { VName::str(VName::str(VName::anonymous, String::from_str("Quot")), String::from_str("lift")) }
pub open(pub) ghost fn quot_ind_name() -> VName { VName::str(VName::str(VName::anonymous, String::from_str("Quot")), String::from_str("ind")) }
pub open(pub) ghost fn quot_sound_name() -> VName { VName::str(VName::str(VName::anonymous, String::from_str("Quot")), String::from_str("sound")) }
pub open(pub) ghost fn propext_name() -> VName { VName::str(VName::anonymous, String::from_str("propext")) }

/// Strict structured-name two-axiom allowlist: only `{propext, Quot.sound}` are permitted.
pub open(pub) ghost fn AllowedAxiomName(n: VName) -> Prop {
    n == propext_name() || n == quot_sound_name()
}

pub open(pub) ghost fn quot_rel() -> VExpr {
    VExpr::forallE(VExpr::bvar(0), VExpr::forallE(VExpr::bvar(1), VExpr::sort(VLevel::zero)))
}

pub open(pub) ghost fn quot_app(u: VLevel, alpha: VExpr, r: VExpr) -> VExpr {
    VExpr::app(VExpr::app(VExpr::r#const(quot_name(), Seq::singleton(u)), alpha), r)
}

pub open(pub) ghost fn quot_mk_app(u: VLevel, alpha: VExpr, r: VExpr, a: VExpr) -> VExpr {
    VExpr::app(VExpr::app(VExpr::app(VExpr::r#const(quot_mk_name(), Seq::singleton(u)), alpha), r), a)
}

pub open(pub) ghost fn eq_app(v: VLevel, beta: VExpr, x: VExpr, y: VExpr) -> VExpr {
    VExpr::app(VExpr::app(VExpr::app(VExpr::r#const(eq_name(), Seq::singleton(v)), beta), x), y)
}

pub open(pub) ghost fn quot_const() -> VConstant {
    let u = VLevel::param(0);
    VConstant { uvars: 1, r#type: VExpr::forallE(VExpr::sort(u), VExpr::forallE(quot_rel(), VExpr::sort(u))) }
}

pub open(pub) ghost fn quot_mk_const() -> VConstant {
    let u = VLevel::param(0);
    VConstant {
        uvars: 1,
        r#type: VExpr::forallE(VExpr::sort(u), VExpr::forallE(quot_rel(), VExpr::forallE(VExpr::bvar(1), quot_app(u, VExpr::bvar(2), VExpr::bvar(1))))),
    }
}

pub open(pub) ghost fn quot_lift_tele(u: VLevel, v: VLevel) -> Seq<VExpr> {
    let hyp = VExpr::forallE(
        VExpr::bvar(3),
        VExpr::forallE(
            VExpr::bvar(4),
            VExpr::forallE(
                VExpr::app(VExpr::app(VExpr::bvar(4), VExpr::bvar(1)), VExpr::bvar(0)),
                eq_app(v, VExpr::bvar(4), VExpr::app(VExpr::bvar(3), VExpr::bvar(2)), VExpr::app(VExpr::bvar(3), VExpr::bvar(1))),
            ),
        ),
    );
    Seq::empty().push(VExpr::sort(u)).push(quot_rel()).push(VExpr::sort(v)).push(VExpr::forallE(VExpr::bvar(2), VExpr::bvar(1))).push(hyp)
}

pub open(pub) ghost fn quot_lift_const() -> VConstant {
    let (u, v) = (VLevel::param(0), VLevel::param(1));
    VConstant { uvars: 2, r#type: VExpr::wrapForalls(quot_lift_tele(u, v).push(quot_app(u, VExpr::bvar(4), VExpr::bvar(3))), VExpr::bvar(3)) }
}

pub open(pub) ghost fn quot_ind_const() -> VConstant {
    let u = VLevel::param(0);
    let ind_hyp = VExpr::forallE(VExpr::bvar(2), VExpr::app(VExpr::bvar(1), quot_mk_app(u, VExpr::bvar(3), VExpr::bvar(2), VExpr::bvar(0))));
    let tele = Seq::empty()
        .push(VExpr::sort(u))
        .push(quot_rel())
        .push(VExpr::forallE(quot_app(u, VExpr::bvar(1), VExpr::bvar(0)), VExpr::sort(VLevel::zero)))
        .push(ind_hyp)
        .push(quot_app(u, VExpr::bvar(3), VExpr::bvar(2)));
    VConstant { uvars: 1, r#type: VExpr::wrapForalls(tele, VExpr::app(VExpr::bvar(2), VExpr::bvar(0))) }
}

/// Closed `Quot.lift` computation equation:
/// `fun α r β f c a => Quot.lift α r β f c (Quot.mk α r a)  ≡  fun α r β f c a => f a`.
pub open(pub) ghost fn quot_lift_defeq() -> VDefEq {
    let (u, v) = (VLevel::param(0), VLevel::param(1));
    let binders = quot_lift_tele(u, v).push(VExpr::bvar(4));
    let mk_a = quot_mk_app(u, VExpr::bvar(5), VExpr::bvar(4), VExpr::bvar(0));
    let lift_c = VExpr::r#const(quot_lift_name(), Seq::empty().push(u).push(v));
    let lhs_body = VExpr::app(VExpr::app(VExpr::app(VExpr::app(VExpr::app(VExpr::app(lift_c, VExpr::bvar(5)), VExpr::bvar(4)), VExpr::bvar(3)), VExpr::bvar(2)), VExpr::bvar(1)), mk_a);
    VDefEq { uvars: 2, lhs: VExpr::wrapLams(binders, lhs_body), rhs: VExpr::wrapLams(binders, VExpr::app(VExpr::bvar(2), VExpr::bvar(0))), r#type: VExpr::wrapForalls(binders, VExpr::bvar(3)) }
}

/// Quotient readiness (`Lean4Lean.VEnv.QuotReady`): `Eq` is declared with the type the
/// `Quot.lift` statement applies it at, `Sort u`-polymorphic `{α} → α → α → Prop`. That the
/// four `Quot*` names are fresh is `add_quot`'s to check: it refuses a taken name.
pub open(pub) ghost fn quot_ready(env: VEnv) -> Prop {
    env.constants.get(eq_name()) == Option::Some(VConstant {
        uvars: 1,
        r#type: VExpr::forallE(VExpr::sort(VLevel::param(0)),
            VExpr::forallE(VExpr::bvar(0), VExpr::forallE(VExpr::bvar(1), VExpr::sort(VLevel::zero)))),
    })
}

/// Inserts `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`, and `quot_lift_defeq` into `env`.
pub open(pub) ghost fn add_quot(env: VEnv) -> Option<VEnv> {
    match env.add_const(quot_name(), quot_const()) {
        Option::None => Option::None,
        Option::Some(e1) => match e1.add_const(quot_mk_name(), quot_mk_const()) {
            Option::None => Option::None,
            Option::Some(e2) => match e2.add_const(quot_lift_name(), quot_lift_const()) {
                Option::None => Option::None,
                Option::Some(e3) => match e3.add_const(quot_ind_name(), quot_ind_const()) {
                    Option::None => Option::None,
                    Option::Some(e4) => Option::Some(e4.add_defeq(quot_lift_defeq())),
                },
            },
        },
    }
}

/// Inserts a sequence of `VConstVal` constants into `env` (failing on duplicate name).
pub open(pub) ghost fn add_const_vals(env: VEnv, cvs: Seq<VConstVal>) -> Option<VEnv> {
    cvs.fold(Option::Some(env), |acc, cv| match acc {
        Option::None => Option::None,
        Option::Some(e) => e.add_const(cv.name, cv.toVConstant),
    })
}

impl VEnv {
    /// The defining equations of a list, left to right (`Lean4Lean.VEnv.addDefEqRules`).
    pub open(pub) ghost fn add_defeq_rules(self, dfs: Seq<VDefEq>) -> VEnv {
        dfs.fold(self, |env: VEnv, df: VDefEq| env.add_defeq(df))
    }
}

impl VInductBlock {
    /// Adds a compiled block in dependency order (`Lean4Lean.VInductBlock.install`).
    pub open(pub) ghost fn install(self, env: VEnv) -> Option<VEnv> {
        match add_const_vals(env, self.types) {
            Option::None => Option::None,
            Option::Some(e1) => match add_const_vals(e1, self.ctors) {
                Option::None => Option::None,
                Option::Some(e2) => match add_const_vals(e2.add_projections(self.projections), self.recursors) {
                    Option::None => Option::None,
                    Option::Some(e3) => Option::Some(e3.add_defeq_rules(self.rules)),
                },
            },
        }
    }
}

// ---- Inductive declarations (`Theory/Inductive/AddInduct.lean`) -------------------------------------

impl VEnv {
    /// Registers rule `ru` of recursor `r` as an ι rule (`Lean4Lean.VEnv.addRecRule`): the recursor's
    /// spine applied to the constructor's, reducing to the rule's template on the parameters,
    /// motives, minors and fields. `None` unless the template is closed.
    pub open(pub) ghost fn add_rec_rule(self, r: VRecursor, ru: VRecRule) -> Option<VEnv> {
        if ru.rhs.closedN_dec(0) {
            Option::Some(self.add_pat(
                SimplePattern::iota(r.toVConstVal.name, r.getMajorIdx(), ru.ctor, ru.ctorParams + ru.nfields).toPattern(),
                iotaRHS(r.numParams, r.numMotives, r.numMinors, r.numIndices, ru.ctorParams, ru.nfields, ru.rhs),
                PatCheck::r#true,
            ))
        } else {
            Option::None
        }
    }
}

impl VInductDecl {
    /// Stage 0: the type formers.
    pub open(pub) ghost fn addTypes(self, env: VEnv) -> Option<VEnv> { add_const_vals(env, self.typeConstants()) }

    /// Stage 1: the constructors, in block order.
    pub open(pub) ghost fn addCtors(self, env: VEnv) -> Option<VEnv> { add_const_vals(env, self.constructorConstants()) }

    /// Stage 2: the projection entries of the structures.
    pub open(pub) ghost fn addProjs(self, env: VEnv) -> VEnv { env.add_projections(self.projectionEntries()) }

    /// Stage 3: the recursors.
    pub open(pub) ghost fn addRecs(self, env: VEnv) -> Option<VEnv> {
        add_const_vals(env, self.recs.fold(Seq::empty(), |acc: Seq<VConstVal>, r: VRecursor| acc.push(r.toVConstVal)))
    }

    /// Stage 4: every recursor rule as an ι rule.
    pub open(pub) ghost fn addRules(self, env: VEnv) -> Option<VEnv> {
        self.recs.fold(Option::Some(env), |acc: Option<VEnv>, r: VRecursor| add_rules_of(acc, r))
    }

    pub open(pub) ghost fn addTypesCtors(self, env: VEnv) -> Option<VEnv> {
        match self.addTypes(env) { Option::None => Option::None, Option::Some(e) => self.addCtors(e) }
    }

    pub open(pub) ghost fn addTypesCtorsProjs(self, env: VEnv) -> Option<VEnv> {
        match self.addTypesCtors(env) { Option::None => Option::None, Option::Some(e) => Option::Some(self.addProjs(e)) }
    }

    pub open(pub) ghost fn addTypesCtorsProjsRecs(self, env: VEnv) -> Option<VEnv> {
        match self.addTypesCtorsProjs(env) { Option::None => Option::None, Option::Some(e) => self.addRecs(e) }
    }
}

/// The rules of recursor `r`, onto `env`.
pub open(pub) ghost fn add_rules_of(env: Option<VEnv>, r: VRecursor) -> Option<VEnv> {
    r.rules.fold(env, |acc: Option<VEnv>, ru: VRecRule| match acc {
        Option::None => Option::None,
        Option::Some(e) => e.add_rec_rule(r, ru),
    })
}

/// Adds an inductive declaration's constants, projections and ι rules (`Lean4Lean.VEnv.addInduct`):
/// `None` on a name clash or a template that is not closed.
pub open(pub) ghost fn add_induct(env: VEnv, decl: VInductDecl) -> Option<VEnv> {
    match decl.addTypesCtorsProjsRecs(env) { Option::None => Option::None, Option::Some(e) => decl.addRules(e) }
}

// ---- Environment & strict-axiom laws (3 laws) -------------------------------------------------------

#[simp]
pub law env_le_refl(env: VEnv)
    ensures env.le(env)
    by crush([VEnv::le, Set::subset_refl]);

pub law env_le_trans(e1: VEnv, e2: VEnv, e3: VEnv)
    requires e1.le(e2) && e2.le(e3)
    ensures e1.le(e3)
    by crush([VEnv::le, Set::subset_trans]);

/// 1-segment spoofed `"Quot.sound"` (`Str(Anon, b"Quot.sound")`) is strictly rejected.
pub law allowed_axiom_rejects_flat_spoof()
    ensures !AllowedAxiomName(VName::str(VName::anonymous, String::from_str("Quot.sound")))
    by crush([
        AllowedAxiomName, propext_name, quot_sound_name,
    ]);
