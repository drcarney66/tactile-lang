//! Declarative `lean4lean` specification of Lean 4 names and de Bruijn universe levels (`kernel/spec/level.tl`).
//!
//! Pure ghost metatheory corresponding to `Lean4Lean/Theory/VLevel.lean`:
//! hierarchical kernel names (`VName`), universe level expressions (`VLevel`),
//! semantic evaluation/ordering/equivalence, universe parameter instantiation, and 11 algebraic laws.

use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::ghost_num::{Nat, Prop};
use lang::int::u8;
use lang::seq::Seq;
use tactics_api::attrs::simp;

/// Structural equality on byte sequences (`Seq<u8>`).
pub open(pub) ghost fn seq_u8_beq(a: Seq<u8>, b: Seq<u8>) -> bool
    decreases a.len()
{
    if a.len() != b.len() { false }
    else if a.len() == 0 { true }
    else { a.index_at(0) == b.index_at(0) && seq_u8_beq(a.subrange(1, a.len()), b.subrange(1, b.len())) }
}

/// Hierarchical kernel identifier (`Lean.Name`).
pub ghost enum VName {
    Anon,
    Str(VName, Seq<u8>),
    Num(VName, Nat),
}

impl Copy for VName {
    open(pub) fn copy(&self) -> (r: VName) ensures r == *self { *self }
}

impl VName {
    /// Constructive structural equality on hierarchical names.
    pub open(pub) ghost fn beq(self, other: VName) -> bool {
        match (self, other) {
            (VName::Anon, VName::Anon) => true,
            (VName::Str(p1, s1), VName::Str(p2, s2)) => p1.beq(p2) && seq_u8_beq(s1, s2),
            (VName::Num(p1, n1), VName::Num(p2, n2)) => p1.beq(p2) && n1 == n2,
            _ => false,
        }
    }
}

impl Eq for VName {
    open(pub) fn eq(&self, other: &VName) -> bool { self.beq(*other) }
    law eq_spec(a, b) by crush([Self::eq, VName::beq, seq_u8_beq]);
}

/// De Bruijn-indexed universe level (`Lean4Lean.VLevel`).
pub ghost enum VLevel {
    Zero,
    Succ(VLevel),
    Max(VLevel, VLevel),
    IMax(VLevel, VLevel),
    Param(Nat),
}

impl Copy for VLevel {
    open(pub) fn copy(&self) -> (r: VLevel) ensures r == *self { *self }
}

/// Mathematical `max` over `Nat`.
pub open(pub) ghost fn nat_max(a: Nat, b: Nat) -> Nat {
    if a <= b { b } else { a }
}

/// Impredicative `imax` over `Nat`: `0` when the codomain is in `Prop` (`b == 0`), else `max(a, b)`.
pub open(pub) ghost fn nat_imax(a: Nat, b: Nat) -> Nat {
    if b == 0 { 0 } else { nat_max(a, b) }
}

/// Total `Nat` sequence lookup defaulting to `0` out of bounds.
pub open(pub) ghost fn seq_nat_get_or(ls: Seq<Nat>, i: Nat) -> Nat {
    if i < ls.len() { ls.index_at(i) } else { 0 }
}

/// Total `VLevel` sequence lookup defaulting to `VLevel::Zero` out of bounds.
pub open(pub) ghost fn seq_level_get_or(ls: Seq<VLevel>, i: Nat) -> VLevel {
    if i < ls.len() { ls.index_at(i) } else { VLevel::Zero }
}

/// Structural equality on `Seq<VLevel>`.
pub open(pub) ghost fn levels_beq(a: Seq<VLevel>, b: Seq<VLevel>) -> bool
    decreases a.len()
{
    if a.len() != b.len() { false }
    else if a.len() == 0 { true }
    else { a.index_at(0).beq(b.index_at(0)) && levels_beq(a.subrange(1, a.len()), b.subrange(1, b.len())) }
}

/// Pointwise evaluation of a universe argument sequence under assignment `ns`.
pub open(pub) ghost fn levels_eval(ls: Seq<VLevel>, ns: Seq<Nat>) -> (out: Seq<Nat>)
    ensures out.len() == ls.len() && forall i: Nat { i < ls.len() ==> out.index_at(i) == ls.index_at(i).eval(ns) }
    decreases ls.len()
{
    if ls.len() == 0 { Seq::empty() }
    else { Seq::cons(ls.index_at(0).eval(ns), levels_eval(ls.subrange(1, ls.len()), ns)) }
}

/// Pointwise instantiation of a universe argument sequence `us` by `ls`.
pub open(pub) ghost fn levels_inst(us: Seq<VLevel>, ls: Seq<VLevel>) -> (out: Seq<VLevel>)
    ensures out.len() == us.len() && forall i: Nat { i < us.len() ==> out.index_at(i) == us.index_at(i).inst(ls) }
    decreases us.len()
{
    if us.len() == 0 { Seq::empty() }
    else { Seq::cons(us.index_at(0).inst(ls), levels_inst(us.subrange(1, us.len()), ls)) }
}

impl VLevel {
    /// Constructive structural equality on universe levels.
    pub open(pub) ghost fn beq(self, other: VLevel) -> bool {
        match (self, other) {
            (VLevel::Zero, VLevel::Zero) => true,
            (VLevel::Succ(a), VLevel::Succ(b)) => a.beq(b),
            (VLevel::Max(a1, b1), VLevel::Max(a2, b2)) => a1.beq(a2) && b1.beq(b2),
            (VLevel::IMax(a1, b1), VLevel::IMax(a2, b2)) => a1.beq(a2) && b1.beq(b2),
            (VLevel::Param(i), VLevel::Param(j)) => i == j,
            _ => false,
        }
    }

    /// Every universe parameter index in `self` is `< uvars`.
    pub open(pub) ghost fn wf(self, uvars: Nat) -> Prop {
        match self {
            VLevel::Zero => true,
            VLevel::Succ(l) => l.wf(uvars),
            VLevel::Max(l1, l2) => l1.wf(uvars) && l2.wf(uvars),
            VLevel::IMax(l1, l2) => l1.wf(uvars) && l2.wf(uvars),
            VLevel::Param(i) => i < uvars,
        }
    }

    /// Evaluates a universe level under concrete `Nat` assignment `ls`.
    pub open(pub) ghost fn eval(self, ls: Seq<Nat>) -> Nat {
        match self {
            VLevel::Zero => 0,
            VLevel::Succ(l) => l.eval(ls) + 1,
            VLevel::Max(l1, l2) => nat_max(l1.eval(ls), l2.eval(ls)),
            VLevel::IMax(l1, l2) => nat_imax(l1.eval(ls), l2.eval(ls)),
            VLevel::Param(i) => seq_nat_get_or(ls, i),
        }
    }

    /// Semantic level ordering: `self <= other` under all assignments.
    pub open(pub) ghost fn le(self, other: VLevel) -> Prop {
        forall ls: Seq<Nat> { self.eval(ls) <= other.eval(ls) }
    }

    /// Semantic level equivalence: `self ≈ other` under all assignments.
    pub open(pub) ghost fn equiv(self, other: VLevel) -> Prop {
        forall ls: Seq<Nat> { self.eval(ls) == other.eval(ls) }
    }

    /// Never evaluates to `0` (`Prop`), justifying `imax(a, b) ≈ max(a, b)`.
    pub open(pub) ghost fn is_never_zero(self) -> Prop {
        forall ls: Seq<Nat> { self.eval(ls) != 0 }
    }

    /// Substitutes universe parameters with `ls`.
    pub open(pub) ghost fn inst(self, ls: Seq<VLevel>) -> VLevel {
        match self {
            VLevel::Zero => VLevel::Zero,
            VLevel::Succ(l) => VLevel::Succ(l.inst(ls)),
            VLevel::Max(l1, l2) => VLevel::Max(l1.inst(ls), l2.inst(ls)),
            VLevel::IMax(l1, l2) => VLevel::IMax(l1.inst(ls), l2.inst(ls)),
            VLevel::Param(i) => seq_level_get_or(ls, i),
        }
    }
}

impl Eq for VLevel {
    open(pub) fn eq(&self, other: &VLevel) -> bool { self.beq(*other) }
    law eq_spec(a, b) by crush([Self::eq, VLevel::beq]);
}

/// Identity parameter list `[Param(0), ..., Param(n - 1)]`.
pub open(pub) ghost fn level_params(n: Nat) -> (out: Seq<VLevel>)
    ensures out.len() == n && forall i: Nat { i < n ==> out.index_at(i) == VLevel::Param(i) }
    decreases n
{
    if n == 0 { Seq::empty() }
    else { level_params(n.saturating_sub(1)).push(VLevel::Param(n.saturating_sub(1))) }
}

/// Pointwise well-formedness of a universe argument list.
pub open(pub) ghost fn levels_wf(ls: Seq<VLevel>, uvars: Nat) -> Prop {
    forall i: Nat { i < ls.len() ==> ls.index_at(i).wf(uvars) }
}

/// Pointwise semantic equivalence of two universe argument lists.
pub open(pub) ghost fn levels_equiv(ls1: Seq<VLevel>, ls2: Seq<VLevel>) -> Prop {
    ls1.len() == ls2.len()
        && forall i: Nat { i < ls1.len() ==> ls1.index_at(i).equiv(ls2.index_at(i)) }
}

// ---- Core algebraic laws of `VLevel` (11 laws) ------------------------------------------------------

#[simp]
pub law level_equiv_refl(a: VLevel)
    ensures a.equiv(a)
    by crush([VLevel::equiv]);

pub law level_equiv_symm(a: VLevel, b: VLevel)
    requires a.equiv(b)
    ensures b.equiv(a)
    by crush([VLevel::equiv]);

pub law level_equiv_trans(a: VLevel, b: VLevel, c: VLevel)
    requires a.equiv(b) && b.equiv(c)
    ensures a.equiv(c)
    by crush([VLevel::equiv]);

pub law level_equiv_antisymm(a: VLevel, b: VLevel)
    ensures a.equiv(b) <==> (a.le(b) && b.le(a))
    by crush([VLevel::equiv, VLevel::le]);

#[simp]
pub law level_imax_zero(a: VLevel)
    ensures VLevel::IMax(a, VLevel::Zero).equiv(VLevel::Zero)
    by crush([VLevel::equiv, VLevel::eval, nat_imax]);

#[simp]
pub law level_zero_imax(a: VLevel)
    ensures VLevel::IMax(VLevel::Zero, a).equiv(a)
    by crush([VLevel::equiv, VLevel::eval, nat_imax, nat_max]);

pub law level_imax_eq_max(a: VLevel, b: VLevel)
    requires b.is_never_zero()
    ensures VLevel::IMax(a, b).equiv(VLevel::Max(a, b))
    by crush([VLevel::equiv, VLevel::eval, VLevel::is_never_zero, nat_imax, nat_max]);

pub law level_eval_inst(l: VLevel, ls: Seq<VLevel>, ns: Seq<Nat>)
    ensures l.inst(ls).eval(ns) == l.eval(levels_eval(ls, ns))
{
    match l {
        VLevel::Zero => by crush([VLevel::inst, VLevel::eval]),
        VLevel::Succ(a) => { level_eval_inst(a, ls, ns); by crush([VLevel::inst, VLevel::eval]) }
        VLevel::Max(a, b) => { level_eval_inst(a, ls, ns); level_eval_inst(b, ls, ns); by crush([VLevel::inst, VLevel::eval, nat_max]) }
        VLevel::IMax(a, b) => { level_eval_inst(a, ls, ns); level_eval_inst(b, ls, ns); by crush([VLevel::inst, VLevel::eval, nat_imax, nat_max]) }
        VLevel::Param(_) => by crush([VLevel::inst, VLevel::eval, seq_level_get_or, seq_nat_get_or, levels_eval]),
    }
}

pub law level_inst_id(l: VLevel, uvars: Nat)
    requires l.wf(uvars)
    ensures l.inst(level_params(uvars)) == l
{
    match l {
        VLevel::Zero => by crush([VLevel::inst]),
        VLevel::Succ(a) => { level_inst_id(a, uvars); by crush([VLevel::inst, VLevel::wf]) }
        VLevel::Max(a, b) => { level_inst_id(a, uvars); level_inst_id(b, uvars); by crush([VLevel::inst, VLevel::wf]) }
        VLevel::IMax(a, b) => { level_inst_id(a, uvars); level_inst_id(b, uvars); by crush([VLevel::inst, VLevel::wf]) }
        VLevel::Param(_) => by crush([VLevel::inst, VLevel::wf, seq_level_get_or, level_params]),
    }
}

#[simp]
pub law levels_equiv_refl(ls: Seq<VLevel>)
    ensures levels_equiv(ls, ls)
    by crush([levels_equiv, level_equiv_refl]);

pub law level_wf_inst(l: VLevel, ls: Seq<VLevel>, uvars: Nat)
    requires l.wf(ls.len()) && levels_wf(ls, uvars)
    ensures l.inst(ls).wf(uvars)
{
    match l {
        VLevel::Zero => by crush([VLevel::inst, VLevel::wf]),
        VLevel::Succ(a) => { level_wf_inst(a, ls, uvars); by crush([VLevel::inst, VLevel::wf]) }
        VLevel::Max(a, b) => { level_wf_inst(a, ls, uvars); level_wf_inst(b, ls, uvars); by crush([VLevel::inst, VLevel::wf]) }
        VLevel::IMax(a, b) => { level_wf_inst(a, ls, uvars); level_wf_inst(b, ls, uvars); by crush([VLevel::inst, VLevel::wf]) }
        VLevel::Param(_) => by crush([VLevel::inst, VLevel::wf, seq_level_get_or, levels_wf]),
    }
}
