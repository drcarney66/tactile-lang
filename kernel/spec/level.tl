//! Declarative `lean4lean` specification of Lean 4 names and de Bruijn universe levels (`kernel/spec/level.tl`).
//!
//! `kernel/spec` mirrors lean4lean definition for definition. The levels here are
//! `Lean4Lean/Theory/VLevel.lean` (lean4lean pinned in flake.nix) with its constructors and names;
//! `tools/mirror` checks each definition against lean4lean's. Where the lean4lean function takes the
//! level after another argument (`eval ls l`, `WF n l`, `inst ls l`), the level is `self` here.
//! `Lean.Name` is `VName`, constructor for constructor, and the `Seq` helpers stand for the `List`
//! functions lean4lean writes inline. The laws are the tl proofs' own.

use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::ghost_num::{Nat, Prop};
use lang::option::Option;
use lang::seq::Seq;
use std::alloc::string::String;
use tactics_api::attrs::simp;

/// Hierarchical kernel identifier (`Lean.Name`).
pub ghost enum VName {
    anonymous,
    str(VName, String),
    num(VName, Nat),
}

impl Copy for VName {
    open(pub) fn copy(&self) -> (r: VName) ensures r == *self { *self }
}

impl VName {
    /// Constructive structural equality on hierarchical names.
    pub open(pub) ghost fn beq(self, other: VName) -> bool {
        match (self, other) {
            (VName::anonymous, VName::anonymous) => true,
            (VName::str(p1, s1), VName::str(p2, s2)) => p1.beq(p2) && s1 == s2,
            (VName::num(p1, n1), VName::num(p2, n2)) => p1.beq(p2) && n1 == n2,
            _ => false,
        }
    }
}

/// A level as `Lean.Level` writes it: parameters by name, and metavariables.
pub ghost enum LeanLevel {
    zero,
    succ(LeanLevel),
    max(LeanLevel, LeanLevel),
    imax(LeanLevel, LeanLevel),
    param(VName),
    mvar(VName),
}

/// The position of the first `n` in `ls`, its length if there is none (`List.idxOf`).
pub open(pub) ghost fn name_idx(ls: Seq<VName>, n: VName) -> Nat
    decreases ls.len()
{
    if ls.len() == 0 {
        0
    } else {
        if ls.index_at(0).beq(n) { 0 } else { name_idx(ls.subrange(1, ls.len()), n) + 1 }
    }
}

pub law vname_beq_refl(a: VName)
    ensures a.beq(a) == true
{
    match a {
        VName::anonymous => by crush([VName::beq]),
        VName::str(p, _) => {
            vname_beq_refl(p);
            by crush([VName::beq])
        }
        VName::num(p, _) => {
            vname_beq_refl(p);
            by crush([VName::beq])
        }
    }
}

pub law vname_beq_sound(a: VName, b: VName)
    ensures a.beq(b) == true ==> a == b
{
    match a {
        VName::anonymous => match b { VName::anonymous => by crush, _ => by crush([VName::beq]) },
        VName::str(p1, _) => match b {
            VName::str(p2, _) => {
                vname_beq_sound(p1, p2);
                by crush([VName::beq])
            }
            _ => by crush([VName::beq]),
        },
        VName::num(p1, _) => match b {
            VName::num(p2, _) => {
                vname_beq_sound(p1, p2);
                by crush([VName::beq])
            }
            _ => by crush([VName::beq]),
        },
    }
}

pub law vname_beq_complete(a: VName, b: VName)
    ensures a == b ==> a.beq(b) == true
{
    vname_beq_refl(a);
    by crush
}

impl Eq for VName {
    open(pub) fn eq(&self, other: &VName) -> bool { self.beq(*other) }
    law eq_spec(a, b) {
        vname_beq_sound(a, b);
        vname_beq_complete(a, b);
        by crush([Self::eq])
    }
}

/// De Bruijn-indexed universe level (`Lean4Lean.VLevel`).
pub ghost enum VLevel {
    zero,
    succ(VLevel),
    max(VLevel, VLevel),
    imax(VLevel, VLevel),
    param(Nat),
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

/// Total `VLevel` sequence lookup defaulting to `VLevel::zero` out of bounds.
pub open(pub) ghost fn seq_level_get_or(ls: Seq<VLevel>, i: Nat) -> VLevel {
    if i < ls.len() { ls.index_at(i) } else { VLevel::zero }
}

/// Structural equality on `Seq<VLevel>`.
pub open(pub) ghost fn levels_beq(a: Seq<VLevel>, b: Seq<VLevel>) -> bool
    decreases a.len()
{
    if a.len() == 0 { b.len() == 0 }
    else {
        if b.len() == 0 { false }
        else { a.index_at(0).beq(b.index_at(0)) && levels_beq(a.subrange(1, a.len()), b.subrange(1, b.len())) }
    }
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
            (VLevel::zero, VLevel::zero) => true,
            (VLevel::succ(a), VLevel::succ(b)) => a.beq(b),
            (VLevel::max(a1, b1), VLevel::max(a2, b2)) => a1.beq(a2) && b1.beq(b2),
            (VLevel::imax(a1, b1), VLevel::imax(a2, b2)) => a1.beq(a2) && b1.beq(b2),
            (VLevel::param(i), VLevel::param(j)) => i == j,
            _ => false,
        }
    }

    /// Every universe parameter index in `self` is `< uvars`.
    pub open(pub) ghost fn WF(self, uvars: Nat) -> Prop {
        match self {
            VLevel::zero => true,
            VLevel::succ(l) => l.WF(uvars),
            VLevel::max(l1, l2) => l1.WF(uvars) && l2.WF(uvars),
            VLevel::imax(l1, l2) => l1.WF(uvars) && l2.WF(uvars),
            VLevel::param(i) => i < uvars,
        }
    }

    /// Evaluates a universe level under concrete `Nat` assignment `ls`.
    pub open(pub) ghost fn eval(self, ls: Seq<Nat>) -> Nat {
        match self {
            VLevel::zero => 0,
            VLevel::succ(l) => l.eval(ls) + 1,
            VLevel::max(l1, l2) => nat_max(l1.eval(ls), l2.eval(ls)),
            VLevel::imax(l1, l2) => nat_imax(l1.eval(ls), l2.eval(ls)),
            VLevel::param(i) => seq_nat_get_or(ls, i),
        }
    }

    /// Semantic level ordering: `self <= other` under all assignments.
    pub open(pub) ghost fn LE(self, other: VLevel) -> Prop {
        forall ls: Seq<Nat> { self.eval(ls) <= other.eval(ls) }
    }

    /// Semantic level equivalence: `self ≈ other` under all assignments.
    pub open(pub) ghost fn Equiv(self, other: VLevel) -> Prop {
        forall ls: Seq<Nat> { self.eval(ls) == other.eval(ls) }
    }

    /// Never evaluates to `0` (`Prop`), justifying `imax(a, b) ≈ max(a, b)`.
    pub open(pub) ghost fn IsNeverZero(self) -> Prop {
        forall ls: Seq<Nat> { self.eval(ls) != 0 }
    }

    /// Substitutes universe parameters with `ls`.
    pub open(pub) ghost fn inst(self, ls: Seq<VLevel>) -> VLevel {
        match self {
            VLevel::zero => VLevel::zero,
            VLevel::succ(l) => VLevel::succ(l.inst(ls)),
            VLevel::max(l1, l2) => VLevel::max(l1.inst(ls), l2.inst(ls)),
            VLevel::imax(l1, l2) => VLevel::imax(l1.inst(ls), l2.inst(ls)),
            VLevel::param(i) => seq_level_get_or(ls, i),
        }
    }

    /// The level `l` names, its parameters by position in `ls`; `None` for a parameter not in
    /// `ls` or a metavariable (`VLevel.ofLevel`).
    pub open(pub) ghost fn ofLevel(ls: Seq<VName>, l: LeanLevel) -> Option<VLevel>
        decreases l
    {
        match l {
            LeanLevel::zero => Option::Some(VLevel::zero),
            LeanLevel::succ(a) => match VLevel::ofLevel(ls, a) {
                Option::None => Option::None,
                Option::Some(x) => Option::Some(VLevel::succ(x)),
            },
            LeanLevel::max(a, b) => match VLevel::ofLevel(ls, a) {
                Option::None => Option::None,
                Option::Some(x) => match VLevel::ofLevel(ls, b) {
                    Option::None => Option::None,
                    Option::Some(y) => Option::Some(VLevel::max(x, y)),
                },
            },
            LeanLevel::imax(a, b) => match VLevel::ofLevel(ls, a) {
                Option::None => Option::None,
                Option::Some(x) => match VLevel::ofLevel(ls, b) {
                    Option::None => Option::None,
                    Option::Some(y) => Option::Some(VLevel::imax(x, y)),
                },
            },
            LeanLevel::param(n) => if name_idx(ls, n) < ls.len() {
                Option::Some(VLevel::param(name_idx(ls, n)))
            } else {
                Option::None
            },
            LeanLevel::mvar(_) => Option::None,
        }
    }

    /// The identity argument list `[param(0), ..., param(n - 1)]` (`VLevel.params`).
    pub open(pub) ghost fn params(n: Nat) -> (out: Seq<VLevel>)
        ensures out.len() == n && forall i: Nat { i < n ==> out.index_at(i) == VLevel::param(i) }
        decreases n
    {
        if n == 0 { Seq::empty() }
        else { VLevel::params(n.saturating_sub(1)).push(VLevel::param(n.saturating_sub(1))) }
    }

    /// The substitution shifting every universe parameter up by one, `[param(1), ..., param(n)]`
    /// (`VLevel.prependShift`).
    pub open(pub) ghost fn prependShift(n: Nat) -> (out: Seq<VLevel>)
        decreases n
    {
        if n == 0 { Seq::empty() }
        else { VLevel::prependShift(n.saturating_sub(1)).push(VLevel::param(n)) }
    }
}

pub law vlevel_beq_refl(a: VLevel)
    ensures a.beq(a) == true
{
    match a {
        VLevel::zero => by crush([VLevel::beq]),
        VLevel::succ(x) => {
            vlevel_beq_refl(x);
            by crush([VLevel::beq])
        }
        VLevel::max(x, y) => {
            vlevel_beq_refl(x);
            vlevel_beq_refl(y);
            by crush([VLevel::beq])
        }
        VLevel::imax(x, y) => {
            vlevel_beq_refl(x);
            vlevel_beq_refl(y);
            by crush([VLevel::beq])
        }
        VLevel::param(_) => by crush([VLevel::beq]),
    }
}

pub law vlevel_beq_sound(a: VLevel, b: VLevel)
    ensures a.beq(b) == true ==> a == b
{
    match a {
        VLevel::zero => match b { VLevel::zero => by crush, _ => by crush([VLevel::beq]) },
        VLevel::succ(x) => match b {
            VLevel::succ(y) => {
                vlevel_beq_sound(x, y);
                by crush([VLevel::beq])
            }
            _ => by crush([VLevel::beq]),
        },
        VLevel::max(x1, y1) => match b {
            VLevel::max(x2, y2) => {
                vlevel_beq_sound(x1, x2);
                vlevel_beq_sound(y1, y2);
                by crush([VLevel::beq])
            }
            _ => by crush([VLevel::beq]),
        },
        VLevel::imax(x1, y1) => match b {
            VLevel::imax(x2, y2) => {
                vlevel_beq_sound(x1, x2);
                vlevel_beq_sound(y1, y2);
                by crush([VLevel::beq])
            }
            _ => by crush([VLevel::beq]),
        },
        VLevel::param(_) => match b { VLevel::param(_) => by crush([VLevel::beq]), _ => by crush([VLevel::beq]) },
    }
}

pub law vlevel_beq_complete(a: VLevel, b: VLevel)
    ensures a == b ==> a.beq(b) == true
{
    vlevel_beq_refl(a);
    by crush
}

pub law and_split(q: bool, p: bool, r: bool)
    requires r == true
    requires r == (q && p)
    ensures q == true
    ensures p == true
{ by crush }

pub law seq_level_nil(a: Seq<VLevel>)
    ensures a.len() == 0 ==> a == Seq::empty()
{
    if a.len() == 0 { by crush([Seq::empty, Seq::len]) } else { by crush }
}

pub law seq_level_decomp(a: Seq<VLevel>)
    requires a.len() != 0
    ensures a == Seq::cons(a.index_at(0), a.subrange(1, a.len()))
{
    if a.len() == 0 { by crush } else { by crush([Seq::cons, Seq::subrange]) }
}

pub law levels_beq_unfold(a: Seq<VLevel>, b: Seq<VLevel>)
    requires a.len() != 0
    requires b.len() != 0
    ensures levels_beq(a, b) == (a.index_at(0).beq(b.index_at(0)) && levels_beq(a.subrange(1, a.len()), b.subrange(1, b.len())))
{
    if a.len() == 0 { by crush } else {
        if b.len() == 0 { by crush } else { by crush([levels_beq]) }
    }
}

pub law levels_beq_right_empty(a: Seq<VLevel>, b: Seq<VLevel>)
    requires a.len() == 0
    requires levels_beq(a, b) == true
    ensures b.len() == 0
{
    if a.len() == 0 {
        if b.len() == 0 { by crush }
        else {
            assert(levels_beq(a, b) == false) by crush([levels_beq]);
            by crush
        }
    } else { by crush }
}

pub law levels_beq_right_cons(a: Seq<VLevel>, b: Seq<VLevel>)
    requires a.len() != 0
    requires levels_beq(a, b) == true
    ensures b.len() != 0
{
    if a.len() == 0 { by crush }
    else {
        if b.len() == 0 {
            assert(levels_beq(a, b) == false) by crush([levels_beq]);
            by crush
        } else { by crush }
    }
}

pub law levels_beq_sound(a: Seq<VLevel>, b: Seq<VLevel>)
    requires levels_beq(a, b) == true
    ensures a == b
    decreases a.len()
{
    if a.len() == 0 {
        levels_beq_right_empty(a, b);
        seq_level_nil(a);
        seq_level_nil(b);
        by crush
    } else {
        levels_beq_right_cons(a, b);
        let ta: Seq<VLevel> = a.subrange(1, a.len());
        let tb: Seq<VLevel> = b.subrange(1, b.len());
        levels_beq_unfold(a, b);
        and_split(a.index_at(0).beq(b.index_at(0)), levels_beq(ta, tb), levels_beq(a, b));
        vlevel_beq_sound(a.index_at(0), b.index_at(0));
        levels_beq_sound(ta, tb);
        seq_level_decomp(a);
        seq_level_decomp(b);
        by crush
    }
}

pub law levels_beq_imp(a: Seq<VLevel>, b: Seq<VLevel>)
    ensures levels_beq(a, b) == true ==> a == b
{
    if levels_beq(a, b) {
        levels_beq_sound(a, b);
        by crush
    } else { by crush }
}

pub law levels_beq_refl(a: Seq<VLevel>)
    ensures levels_beq(a, a) == true
    decreases a.len()
{
    if a.len() == 0 {
        by crush([levels_beq])
    } else {
        vlevel_beq_refl(a.index_at(0));
        levels_beq_refl(a.subrange(1, a.len()));
        by crush([levels_beq])
    }
}

impl Eq for VLevel {
    open(pub) fn eq(&self, other: &VLevel) -> bool { self.beq(*other) }
    law eq_spec(a, b) {
        vlevel_beq_sound(a, b);
        vlevel_beq_complete(a, b);
        by crush([Self::eq])
    }
}

/// Pointwise well-formedness of a universe argument list.
pub open(pub) ghost fn levels_wf(ls: Seq<VLevel>, uvars: Nat) -> Prop {
    forall i: Nat { i < ls.len() ==> ls.index_at(i).WF(uvars) }
}

/// Pointwise semantic equivalence of two universe argument lists.
pub open(pub) ghost fn levels_equiv(ls1: Seq<VLevel>, ls2: Seq<VLevel>) -> Prop {
    ls1.len() == ls2.len()
        && forall i: Nat { i < ls1.len() ==> ls1.index_at(i).Equiv(ls2.index_at(i)) }
}

// ---- Core algebraic laws of `VLevel` (11 laws) ------------------------------------------------------

#[simp]
pub law level_equiv_refl(a: VLevel)
    ensures a.Equiv(a)
    by crush([VLevel::Equiv]);

pub law level_equiv_symm(a: VLevel, b: VLevel)
    requires a.Equiv(b)
    ensures b.Equiv(a)
    by crush([VLevel::Equiv]);

pub law level_equiv_trans(a: VLevel, b: VLevel, c: VLevel)
    requires a.Equiv(b) && b.Equiv(c)
    ensures a.Equiv(c)
    by crush([VLevel::Equiv]);

pub law level_equiv_antisymm(a: VLevel, b: VLevel)
    ensures a.Equiv(b) <==> (a.LE(b) && b.LE(a))
    by crush([VLevel::Equiv, VLevel::LE]);

#[simp]
pub law level_imax_zero(a: VLevel)
    ensures VLevel::imax(a, VLevel::zero).Equiv(VLevel::zero)
    by crush([VLevel::Equiv, VLevel::eval, nat_imax]);

#[simp]
pub law level_zero_imax(a: VLevel)
    ensures VLevel::imax(VLevel::zero, a).Equiv(a)
    by crush([VLevel::Equiv, VLevel::eval, nat_imax, nat_max]);

pub law level_imax_eq_max(a: VLevel, b: VLevel)
    requires b.IsNeverZero()
    ensures VLevel::imax(a, b).Equiv(VLevel::max(a, b))
    by crush([VLevel::Equiv, VLevel::eval, VLevel::IsNeverZero, nat_imax, nat_max]);

pub law level_eval_inst(l: VLevel, ls: Seq<VLevel>, ns: Seq<Nat>)
    ensures l.inst(ls).eval(ns) == l.eval(levels_eval(ls, ns))
{
    match l {
        VLevel::zero => by crush([VLevel::inst, VLevel::eval]),
        VLevel::succ(a) => { level_eval_inst(a, ls, ns); by crush([VLevel::inst, VLevel::eval]) }
        VLevel::max(a, b) => { level_eval_inst(a, ls, ns); level_eval_inst(b, ls, ns); by crush([VLevel::inst, VLevel::eval, nat_max]) }
        VLevel::imax(a, b) => { level_eval_inst(a, ls, ns); level_eval_inst(b, ls, ns); by crush([VLevel::inst, VLevel::eval, nat_imax, nat_max]) }
        VLevel::param(_) => by crush([VLevel::inst, VLevel::eval, seq_level_get_or, seq_nat_get_or, levels_eval]),
    }
}

pub law level_inst_id(l: VLevel, uvars: Nat)
    requires l.WF(uvars)
    ensures l.inst(VLevel::params(uvars)) == l
{
    match l {
        VLevel::zero => by crush([VLevel::inst]),
        VLevel::succ(a) => { level_inst_id(a, uvars); by crush([VLevel::inst, VLevel::WF]) }
        VLevel::max(a, b) => { level_inst_id(a, uvars); level_inst_id(b, uvars); by crush([VLevel::inst, VLevel::WF]) }
        VLevel::imax(a, b) => { level_inst_id(a, uvars); level_inst_id(b, uvars); by crush([VLevel::inst, VLevel::WF]) }
        VLevel::param(_) => by crush([VLevel::inst, VLevel::WF, seq_level_get_or, VLevel::params]),
    }
}

#[simp]
pub law levels_equiv_refl(ls: Seq<VLevel>)
    ensures levels_equiv(ls, ls)
    by crush([levels_equiv, level_equiv_refl]);

pub law level_wf_inst(l: VLevel, ls: Seq<VLevel>, uvars: Nat)
    requires l.WF(ls.len()) && levels_wf(ls, uvars)
    ensures l.inst(ls).WF(uvars)
{
    match l {
        VLevel::zero => by crush([VLevel::inst, VLevel::WF]),
        VLevel::succ(a) => { level_wf_inst(a, ls, uvars); by crush([VLevel::inst, VLevel::WF]) }
        VLevel::max(a, b) => { level_wf_inst(a, ls, uvars); level_wf_inst(b, ls, uvars); by crush([VLevel::inst, VLevel::WF]) }
        VLevel::imax(a, b) => { level_wf_inst(a, ls, uvars); level_wf_inst(b, ls, uvars); by crush([VLevel::inst, VLevel::WF]) }
        VLevel::param(_) => by crush([VLevel::inst, VLevel::WF, seq_level_get_or, levels_wf]),
    }
}
