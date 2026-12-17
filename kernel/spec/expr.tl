//! Declarative `lean4lean` specification of core CIC expressions, de Bruijn shifting/substitution,
//! and binder telescopes (`kernel/spec/expr.tl`).
//!
//! Pure ghost metatheory corresponding to `Lean4Lean/Theory/VExpr.lean` and
//! `Metatheory/Tele.lean`, with 10 fundamental de Bruijn and level-instantiation laws.

use crate::spec::level::{VLevel, VName, levels_beq, levels_inst, levels_wf};
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::ghost_num::{Nat, Prop};
use lang::seq::Seq;
use tactics_api::attrs::simp;

/// Core type-theory expression (`Lean4Lean.VExpr`).
pub ghost enum VExpr {
    BVar(Nat),
    Sort(VLevel),
    Const(VName, Seq<VLevel>),
    App(VExpr, VExpr),
    Lam(VExpr, VExpr),
    ForallE(VExpr, VExpr),
}

impl Copy for VExpr {
    open(pub) fn copy(&self) -> (r: VExpr) ensures r == *self { *self }
}

/// Shifts de Bruijn index `i` by `n` above cutoff `k`.
pub open(pub) ghost fn lift_var(n: Nat, i: Nat, k: Nat) -> Nat {
    if i < k { i } else { n + i }
}

/// Substitutes `e` for de Bruijn index `k` in variable `i` (shifting indices above `k` down by 1).
pub open(pub) ghost fn inst_var(i: Nat, e: VExpr, k: Nat) -> VExpr {
    if i < k { VExpr::BVar(i) }
    else if i == k { e.lift_n(k, 0) }
    else { VExpr::BVar(i.saturating_sub(1)) }
}

impl VExpr {
    /// Constructive structural equality on `VExpr`.
    pub open(pub) ghost fn beq(self, other: VExpr) -> bool {
        match (self, other) {
            (VExpr::BVar(i), VExpr::BVar(j)) => i == j,
            (VExpr::Sort(u), VExpr::Sort(v)) => u.beq(v),
            (VExpr::Const(c1, us1), VExpr::Const(c2, us2)) => c1.beq(c2) && levels_beq(us1, us2),
            (VExpr::App(f1, a1), VExpr::App(f2, a2)) => f1.beq(f2) && a1.beq(a2),
            (VExpr::Lam(t1, b1), VExpr::Lam(t2, b2)) => t1.beq(t2) && b1.beq(b2),
            (VExpr::ForallE(t1, b1), VExpr::ForallE(t2, b2)) => t1.beq(t2) && b1.beq(b2),
            _ => false,
        }
    }

    /// Lifts free de Bruijn indices `>= k` by `n`.
    pub open(pub) ghost fn lift_n(self, n: Nat, k: Nat) -> VExpr {
        match self {
            VExpr::BVar(i) => VExpr::BVar(lift_var(n, i, k)),
            VExpr::Sort(u) => VExpr::Sort(u),
            VExpr::Const(c, us) => VExpr::Const(c, us),
            VExpr::App(f, a) => VExpr::App(f.lift_n(n, k), a.lift_n(n, k)),
            VExpr::Lam(ty, body) => VExpr::Lam(ty.lift_n(n, k), body.lift_n(n, k + 1)),
            VExpr::ForallE(ty, body) => VExpr::ForallE(ty.lift_n(n, k), body.lift_n(n, k + 1)),
        }
    }

    /// Lifts all free de Bruijn indices by 1 (`lift_n(1, 0)`).
    pub open(pub) ghost fn lift(self) -> VExpr { self.lift_n(1, 0) }

    /// Every bound variable is strictly below `k` (closed at depth `k`).
    pub open(pub) ghost fn closed_n(self, k: Nat) -> Prop {
        match self {
            VExpr::BVar(i) => i < k,
            VExpr::Sort(_) => true,
            VExpr::Const(_, _) => true,
            VExpr::App(f, a) => f.closed_n(k) && a.closed_n(k),
            VExpr::Lam(ty, body) => ty.closed_n(k) && body.closed_n(k + 1),
            VExpr::ForallE(ty, body) => ty.closed_n(k) && body.closed_n(k + 1),
        }
    }

    /// Every universe level parameter is `< uvars`.
    pub open(pub) ghost fn level_wf(self, uvars: Nat) -> Prop {
        match self {
            VExpr::BVar(_) => true,
            VExpr::Sort(u) => u.wf(uvars),
            VExpr::Const(_, us) => levels_wf(us, uvars),
            VExpr::App(f, a) => f.level_wf(uvars) && a.level_wf(uvars),
            VExpr::Lam(ty, body) => ty.level_wf(uvars) && body.level_wf(uvars),
            VExpr::ForallE(ty, body) => ty.level_wf(uvars) && body.level_wf(uvars),
        }
    }

    /// Instantiates universe parameters with `ls`.
    pub open(pub) ghost fn inst_l(self, ls: Seq<VLevel>) -> VExpr {
        match self {
            VExpr::BVar(i) => VExpr::BVar(i),
            VExpr::Sort(u) => VExpr::Sort(u.inst(ls)),
            VExpr::Const(c, us) => VExpr::Const(c, levels_inst(us, ls)),
            VExpr::App(f, a) => VExpr::App(f.inst_l(ls), a.inst_l(ls)),
            VExpr::Lam(ty, body) => VExpr::Lam(ty.inst_l(ls), body.inst_l(ls)),
            VExpr::ForallE(ty, body) => VExpr::ForallE(ty.inst_l(ls), body.inst_l(ls)),
        }
    }

    /// Substitutes `arg` for de Bruijn variable `k` (`e[arg / k]`).
    pub open(pub) ghost fn inst_at(self, arg: VExpr, k: Nat) -> VExpr {
        match self {
            VExpr::BVar(i) => inst_var(i, arg, k),
            VExpr::Sort(u) => VExpr::Sort(u),
            VExpr::Const(c, us) => VExpr::Const(c, us),
            VExpr::App(f, a) => VExpr::App(f.inst_at(arg, k), a.inst_at(arg, k)),
            VExpr::Lam(ty, body) => VExpr::Lam(ty.inst_at(arg, k), body.inst_at(arg, k + 1)),
            VExpr::ForallE(ty, body) => VExpr::ForallE(ty.inst_at(arg, k), body.inst_at(arg, k + 1)),
        }
    }

    /// Beta-substitutes `arg` for `BVar(0)`.
    pub open(pub) ghost fn inst(self, arg: VExpr) -> VExpr { self.inst_at(arg, 0) }
}

impl Eq for VExpr {
    open(pub) fn eq(&self, other: &VExpr) -> bool { self.beq(*other) }
    law eq_spec(a, b) by crush([Self::eq, VExpr::beq]);
}

// ---- Telescope helpers ------------------------------------------------------------------------------

/// Left-associated spine application `f a_0 ... a_{n-1}`.
pub open(pub) ghost fn apps(f: VExpr, args: Seq<VExpr>) -> VExpr {
    args.fold(f, |acc, arg| VExpr::App(acc, arg))
}

/// Nested lambdas wrapping `body` over binder telescope `tys` (outermost first).
pub open(pub) ghost fn lams(tys: Seq<VExpr>, body: VExpr) -> VExpr
    decreases tys.len()
{
    if tys.len() == 0 { body }
    else { VExpr::Lam(tys.index_at(0), lams(tys.subrange(1, tys.len()), body)) }
}

/// Nested dependent products wrapping `body` over binder telescope `tys` (outermost first).
pub open(pub) ghost fn foralls(tys: Seq<VExpr>, body: VExpr) -> VExpr
    decreases tys.len()
{
    if tys.len() == 0 { body }
    else { VExpr::ForallE(tys.index_at(0), foralls(tys.subrange(1, tys.len()), body)) }
}

/// Sequential instantiation of outermost-first arguments `args` into `body`.
pub open(pub) ghost fn inst_args(body: VExpr, args: Seq<VExpr>) -> VExpr
    decreases args.len()
{
    if args.len() == 0 { body }
    else { inst_args(body, args.subrange(1, args.len())).inst(args.index_at(0)) }
}

// ---- Fundamental de Bruijn & substitution laws (10 laws) --------------------------------------------

#[simp]
pub law lift_n_zero(e: VExpr, k: Nat)
    ensures e.lift_n(0, k) == e
{
    match e {
        VExpr::BVar(_) => by crush([VExpr::lift_n, lift_var]),
        VExpr::Sort(_) | VExpr::Const(_, _) => by crush([VExpr::lift_n]),
        VExpr::App(f, a) => { lift_n_zero(f, k); lift_n_zero(a, k); by crush([VExpr::lift_n]) }
        VExpr::Lam(ty, body) | VExpr::ForallE(ty, body) => { lift_n_zero(ty, k); lift_n_zero(body, k + 1); by crush([VExpr::lift_n]) }
    }
}

pub law lift_n_compose(e: VExpr, n1: Nat, n2: Nat, k1: Nat, k2: Nat)
    requires k1 <= k2 && k2 <= n1 + k1
    ensures e.lift_n(n1, k1).lift_n(n2, k2) == e.lift_n(n1 + n2, k1)
{
    match e {
        VExpr::BVar(_) => by crush([VExpr::lift_n, lift_var]),
        VExpr::Sort(_) | VExpr::Const(_, _) => by crush([VExpr::lift_n]),
        VExpr::App(f, a) => { lift_n_compose(f, n1, n2, k1, k2); lift_n_compose(a, n1, n2, k1, k2); by crush([VExpr::lift_n]) }
        VExpr::Lam(ty, body) | VExpr::ForallE(ty, body) => {
            lift_n_compose(ty, n1, n2, k1, k2);
            lift_n_compose(body, n1, n2, k1 + 1, k2 + 1);
            by crush([VExpr::lift_n])
        }
    }
}

pub law closed_lift_noop(e: VExpr, n: Nat, k: Nat, j: Nat)
    requires e.closed_n(k) && k <= j
    ensures e.lift_n(n, j) == e
{
    match e {
        VExpr::BVar(_) => by crush([VExpr::closed_n, VExpr::lift_n, lift_var]),
        VExpr::Sort(_) | VExpr::Const(_, _) => by crush([VExpr::lift_n]),
        VExpr::App(f, a) => { closed_lift_noop(f, n, k, j); closed_lift_noop(a, n, k, j); by crush([VExpr::closed_n, VExpr::lift_n]) }
        VExpr::Lam(ty, body) | VExpr::ForallE(ty, body) => {
            closed_lift_noop(ty, n, k, j);
            closed_lift_noop(body, n, k + 1, j + 1);
            by crush([VExpr::closed_n, VExpr::lift_n])
        }
    }
}

pub law closed_n_mono(e: VExpr, k1: Nat, k2: Nat)
    requires e.closed_n(k1) && k1 <= k2
    ensures e.closed_n(k2)
{
    match e {
        VExpr::BVar(_) | VExpr::Sort(_) | VExpr::Const(_, _) => by crush([VExpr::closed_n]),
        VExpr::App(f, a) => { closed_n_mono(f, k1, k2); closed_n_mono(a, k1, k2); by crush([VExpr::closed_n]) }
        VExpr::Lam(ty, body) | VExpr::ForallE(ty, body) => {
            closed_n_mono(ty, k1, k2);
            closed_n_mono(body, k1 + 1, k2 + 1);
            by crush([VExpr::closed_n])
        }
    }
}

pub law closed_inst_at_noop(e: VExpr, arg: VExpr, k: Nat, j: Nat)
    requires e.closed_n(k) && k <= j
    ensures e.inst_at(arg, j) == e
{
    match e {
        VExpr::BVar(_) => by crush([VExpr::closed_n, VExpr::inst_at, inst_var]),
        VExpr::Sort(_) | VExpr::Const(_, _) => by crush([VExpr::inst_at]),
        VExpr::App(f, a) => { closed_inst_at_noop(f, arg, k, j); closed_inst_at_noop(a, arg, k, j); by crush([VExpr::closed_n, VExpr::inst_at]) }
        VExpr::Lam(ty, body) | VExpr::ForallE(ty, body) => {
            closed_inst_at_noop(ty, arg, k, j);
            closed_inst_at_noop(body, arg, k + 1, j + 1);
            by crush([VExpr::closed_n, VExpr::inst_at])
        }
    }
}

#[simp]
pub law inst_l_commutes_lift_n(e: VExpr, n: Nat, k: Nat, ls: Seq<VLevel>)
    ensures e.lift_n(n, k).inst_l(ls) == e.inst_l(ls).lift_n(n, k)
{
    match e {
        VExpr::BVar(_) | VExpr::Sort(_) | VExpr::Const(_, _) => by crush([VExpr::lift_n, VExpr::inst_l]),
        VExpr::App(f, a) => {
            inst_l_commutes_lift_n(f, n, k, ls);
            inst_l_commutes_lift_n(a, n, k, ls);
            by crush([VExpr::lift_n, VExpr::inst_l])
        }
        VExpr::Lam(ty, body) | VExpr::ForallE(ty, body) => {
            inst_l_commutes_lift_n(ty, n, k, ls);
            inst_l_commutes_lift_n(body, n, k + 1, ls);
            by crush([VExpr::lift_n, VExpr::inst_l])
        }
    }
}

#[simp]
pub law inst_l_commutes_inst_at(body: VExpr, arg: VExpr, k: Nat, ls: Seq<VLevel>)
    ensures body.inst_at(arg, k).inst_l(ls) == body.inst_l(ls).inst_at(arg.inst_l(ls), k)
{
    match body {
        VExpr::BVar(_) => { inst_l_commutes_lift_n(arg, k, 0, ls); by crush([VExpr::inst_at, VExpr::inst_l, inst_var]) }
        VExpr::Sort(_) | VExpr::Const(_, _) => by crush([VExpr::inst_at, VExpr::inst_l]),
        VExpr::App(f, a) => {
            inst_l_commutes_inst_at(f, arg, k, ls);
            inst_l_commutes_inst_at(a, arg, k, ls);
            by crush([VExpr::inst_at, VExpr::inst_l])
        }
        VExpr::Lam(ty, b) | VExpr::ForallE(ty, b) => {
            inst_l_commutes_inst_at(ty, arg, k, ls);
            inst_l_commutes_inst_at(b, arg, k + 1, ls);
            by crush([VExpr::inst_at, VExpr::inst_l])
        }
    }
}

pub law inst_l_commutes_inst(body: VExpr, arg: VExpr, ls: Seq<VLevel>)
    ensures body.inst(arg).inst_l(ls) == body.inst_l(ls).inst(arg.inst_l(ls))
    by crush([VExpr::inst, inst_l_commutes_inst_at]);

pub law level_wf_lift_n(e: VExpr, n: Nat, k: Nat, uvars: Nat)
    requires e.level_wf(uvars)
    ensures e.lift_n(n, k).level_wf(uvars)
{
    match e {
        VExpr::BVar(_) | VExpr::Sort(_) | VExpr::Const(_, _) => by crush([VExpr::lift_n, VExpr::level_wf]),
        VExpr::App(f, a) => { level_wf_lift_n(f, n, k, uvars); level_wf_lift_n(a, n, k, uvars); by crush([VExpr::lift_n, VExpr::level_wf]) }
        VExpr::Lam(ty, body) | VExpr::ForallE(ty, body) => {
            level_wf_lift_n(ty, n, k, uvars);
            level_wf_lift_n(body, n, k + 1, uvars);
            by crush([VExpr::lift_n, VExpr::level_wf])
        }
    }
}

pub law level_wf_inst_at(body: VExpr, arg: VExpr, k: Nat, uvars: Nat)
    requires body.level_wf(uvars) && arg.level_wf(uvars)
    ensures body.inst_at(arg, k).level_wf(uvars)
{
    match body {
        VExpr::BVar(_) => { level_wf_lift_n(arg, k, 0, uvars); by crush([VExpr::inst_at, VExpr::level_wf, inst_var]) }
        VExpr::Sort(_) | VExpr::Const(_, _) => by crush([VExpr::inst_at, VExpr::level_wf]),
        VExpr::App(f, a) => { level_wf_inst_at(f, arg, k, uvars); level_wf_inst_at(a, arg, k, uvars); by crush([VExpr::inst_at, VExpr::level_wf]) }
        VExpr::Lam(ty, b) | VExpr::ForallE(ty, b) => {
            level_wf_inst_at(ty, arg, k, uvars);
            level_wf_inst_at(b, arg, k + 1, uvars);
            by crush([VExpr::inst_at, VExpr::level_wf])
        }
    }
}
