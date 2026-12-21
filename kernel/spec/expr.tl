//! Declarative `lean4lean` specification of core CIC expressions, de Bruijn shifting/substitution,
//! and binder telescopes (`kernel/spec/expr.tl`).
//!
//! `kernel/spec` mirrors lean4lean definition for definition. The expressions here are
//! `Lean4Lean/Theory/VExpr.lean` and `VExpr/Telescope.lean` (lean4lean pinned in flake.nix), with its
//! constructor order and names; `r#const` is its `const`, and `tools/mirror` checks each definition
//! against lean4lean's. Where the lean4lean function takes the expression after another argument
//! (`liftN n e k`, `instL ls e`, `LevelWF U e`), the expression is `self` here; `instN` is `inst` at a
//! depth `k` (`inst` is its default `k = 0`). The laws are the tl proofs' own.

use crate::spec::level::{VLevel, VName, levels_beq, levels_beq_imp, levels_beq_refl, levels_inst, levels_wf};
use crate::spec::level::{vlevel_beq_refl, vlevel_beq_sound, vname_beq_refl, vname_beq_sound};
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::ghost_num::{Nat, Prop};
use lang::seq::Seq;
use tactics_api::attrs::simp;

/// Core type-theory expression (`Lean4Lean.VExpr`).
pub ghost enum VExpr {
    bvar(Nat),
    sort(VLevel),
    r#const(VName, Seq<VLevel>),
    app(VExpr, VExpr),
    proj(VName, Nat, VExpr),
    lam(VExpr, VExpr),
    forallE(VExpr, VExpr),
}

impl Copy for VExpr {
    open(pub) fn copy(&self) -> (r: VExpr) ensures r == *self { *self }
}

/// Shifts de Bruijn index `i` by `n` at or above cutoff `k`.
pub open(pub) ghost fn liftVar(n: Nat, i: Nat, k: Nat) -> Nat {
    if i < k { i } else { n + i }
}

impl VExpr {
    /// Constructive structural equality on `VExpr` (tl only: it backs `==`).
    pub open(pub) ghost fn beq(self, other: VExpr) -> bool {
        match (self, other) {
            (VExpr::bvar(i), VExpr::bvar(j)) => i == j,
            (VExpr::sort(u), VExpr::sort(v)) => u.beq(v),
            (VExpr::r#const(c1, us1), VExpr::r#const(c2, us2)) => c1.beq(c2) && levels_beq(us1, us2),
            (VExpr::app(f1, a1), VExpr::app(f2, a2)) => f1.beq(f2) && a1.beq(a2),
            (VExpr::proj(s1, i1, e1), VExpr::proj(s2, i2, e2)) => s1.beq(s2) && i1 == i2 && e1.beq(e2),
            (VExpr::lam(t1, b1), VExpr::lam(t2, b2)) => t1.beq(t2) && b1.beq(b2),
            (VExpr::forallE(t1, b1), VExpr::forallE(t2, b2)) => t1.beq(t2) && b1.beq(b2),
            _ => false,
        }
    }

    /// Applies `self` to `args` from left to right.
    pub open(pub) ghost fn mkApps(self, args: Seq<VExpr>) -> VExpr {
        args.fold(self, |acc, arg| VExpr::app(acc, arg))
    }

    /// The number of leading `forall` binders.
    pub open(pub) ghost fn forallArity(self) -> Nat {
        match self {
            VExpr::forallE(_, body) => body.forallArity() + 1,
            _ => 0,
        }
    }

    /// Lifts free de Bruijn indices `>= k` by `n`.
    pub open(pub) ghost fn liftN(self, n: Nat, k: Nat) -> VExpr {
        match self {
            VExpr::bvar(i) => VExpr::bvar(liftVar(n, i, k)),
            VExpr::sort(u) => VExpr::sort(u),
            VExpr::r#const(c, us) => VExpr::r#const(c, us),
            VExpr::app(f, a) => VExpr::app(f.liftN(n, k), a.liftN(n, k)),
            VExpr::proj(s, i, e) => VExpr::proj(s, i, e.liftN(n, k)),
            VExpr::lam(ty, body) => VExpr::lam(ty.liftN(n, k), body.liftN(n, k + 1)),
            VExpr::forallE(ty, body) => VExpr::forallE(ty.liftN(n, k), body.liftN(n, k + 1)),
        }
    }

    /// Lifts all free de Bruijn indices by 1 (`liftN` at `n = 1`, `k = 0`).
    pub open(pub) ghost fn lift(self) -> VExpr { self.liftN(1, 0) }

    /// Every bound variable is strictly below `k` (closed at depth `k`).
    pub open(pub) ghost fn ClosedN(self, k: Nat) -> Prop {
        match self {
            VExpr::bvar(i) => i < k,
            VExpr::sort(_) => true,
            VExpr::r#const(_, _) => true,
            VExpr::app(f, a) => f.ClosedN(k) && a.ClosedN(k),
            VExpr::proj(_, _, e) => e.ClosedN(k),
            VExpr::lam(ty, body) => ty.ClosedN(k) && body.ClosedN(k + 1),
            VExpr::forallE(ty, body) => ty.ClosedN(k) && body.ClosedN(k + 1),
        }
    }

    /// `ClosedN` decided, for lean4lean's `if h : e.Closed`.
    pub open(pub) ghost fn closedN_dec(self, k: Nat) -> bool {
        match self {
            VExpr::bvar(i) => i < k,
            VExpr::sort(_) => true,
            VExpr::r#const(_, _) => true,
            VExpr::app(f, a) => f.closedN_dec(k) && a.closedN_dec(k),
            VExpr::proj(_, _, e) => e.closedN_dec(k),
            VExpr::lam(ty, body) => ty.closedN_dec(k) && body.closedN_dec(k + 1),
            VExpr::forallE(ty, body) => ty.closedN_dec(k) && body.closedN_dec(k + 1),
        }
    }

    /// Instantiates universe parameters with `ls`.
    pub open(pub) ghost fn instL(self, ls: Seq<VLevel>) -> VExpr {
        match self {
            VExpr::bvar(i) => VExpr::bvar(i),
            VExpr::sort(u) => VExpr::sort(u.inst(ls)),
            VExpr::r#const(c, us) => VExpr::r#const(c, levels_inst(us, ls)),
            VExpr::app(f, a) => VExpr::app(f.instL(ls), a.instL(ls)),
            VExpr::proj(s, i, e) => VExpr::proj(s, i, e.instL(ls)),
            VExpr::lam(ty, body) => VExpr::lam(ty.instL(ls), body.instL(ls)),
            VExpr::forallE(ty, body) => VExpr::forallE(ty.instL(ls), body.instL(ls)),
        }
    }

    /// Every universe level parameter is `< uvars`.
    pub open(pub) ghost fn LevelWF(self, uvars: Nat) -> Prop {
        match self {
            VExpr::bvar(_) => true,
            VExpr::sort(u) => u.WF(uvars),
            VExpr::r#const(_, us) => levels_wf(us, uvars),
            VExpr::app(f, a) => f.LevelWF(uvars) && a.LevelWF(uvars),
            VExpr::lam(ty, body) => ty.LevelWF(uvars) && body.LevelWF(uvars),
            VExpr::forallE(ty, body) => ty.LevelWF(uvars) && body.LevelWF(uvars),
            VExpr::proj(_, _, e) => e.LevelWF(uvars),
        }
    }

    /// Variable `i` with `e` substituted for index `k` (indices above `k` move down by 1).
    pub open(pub) ghost fn instVar(i: Nat, e: VExpr, k: Nat) -> VExpr {
        if i < k { VExpr::bvar(i) }
        else if i == k { e.liftN(k, 0) }
        else { VExpr::bvar(i.saturating_sub(1)) }
    }

    /// Substitutes `arg` for de Bruijn variable `k` (`e[arg / k]`).
    pub open(pub) ghost fn instN(self, arg: VExpr, k: Nat) -> VExpr {
        match self {
            VExpr::bvar(i) => VExpr::instVar(i, arg, k),
            VExpr::sort(u) => VExpr::sort(u),
            VExpr::r#const(c, us) => VExpr::r#const(c, us),
            VExpr::app(f, a) => VExpr::app(f.instN(arg, k), a.instN(arg, k)),
            VExpr::proj(s, i, e) => VExpr::proj(s, i, e.instN(arg, k)),
            VExpr::lam(ty, body) => VExpr::lam(ty.instN(arg, k), body.instN(arg, k + 1)),
            VExpr::forallE(ty, body) => VExpr::forallE(ty.instN(arg, k), body.instN(arg, k + 1)),
        }
    }

    /// Beta-substitutes `arg` for `bvar(0)`.
    pub open(pub) ghost fn inst(self, arg: VExpr) -> VExpr { self.instN(arg, 0) }

    /// Substitutes `args`, one `inst` per binder: the last element goes to `bvar(0)`.
    pub open(pub) ghost fn insts(e: VExpr, args: Seq<VExpr>) -> VExpr
        decreases args.len()
    {
        if args.len() == 0 { e }
        else { VExpr::insts(e, args.subrange(1, args.len())).inst(args.index_at(0)) }
    }

    /// Nested lambdas wrapping `body` over the binder domains `domains` (outermost first).
    pub open(pub) ghost fn wrapLams(domains: Seq<VExpr>, body: VExpr) -> VExpr
        decreases domains.len()
    {
        if domains.len() == 0 { body }
        else { VExpr::lam(domains.index_at(0), VExpr::wrapLams(domains.subrange(1, domains.len()), body)) }
    }

    /// Nested dependent products wrapping `body` over the binder domains `domains` (outermost first).
    pub open(pub) ghost fn wrapForalls(domains: Seq<VExpr>, body: VExpr) -> VExpr
        decreases domains.len()
    {
        if domains.len() == 0 { body }
        else { VExpr::forallE(domains.index_at(0), VExpr::wrapForalls(domains.subrange(1, domains.len()), body)) }
    }
}

pub law vexpr_beq_refl(a: VExpr)
    ensures a.beq(a) == true
{
    match a {
        VExpr::bvar(_) => by crush([VExpr::beq]),
        VExpr::sort(u) => {
            vlevel_beq_refl(u);
            by crush([VExpr::beq])
        }
        VExpr::r#const(c, us) => {
            vname_beq_refl(c);
            levels_beq_refl(us);
            by crush([VExpr::beq])
        }
        VExpr::app(f, x) => {
            vexpr_beq_refl(f);
            vexpr_beq_refl(x);
            by crush([VExpr::beq])
        }
        VExpr::proj(s, _, e) => {
            vname_beq_refl(s);
            vexpr_beq_refl(e);
            by crush([VExpr::beq])
        }
        VExpr::lam(t, d) => {
            vexpr_beq_refl(t);
            vexpr_beq_refl(d);
            by crush([VExpr::beq])
        }
        VExpr::forallE(t, d) => {
            vexpr_beq_refl(t);
            vexpr_beq_refl(d);
            by crush([VExpr::beq])
        }
    }
}

pub law vexpr_beq_sound(a: VExpr, b: VExpr)
    ensures a.beq(b) == true ==> a == b
{
    match a {
        VExpr::bvar(_) => match b { VExpr::bvar(_) => by crush([VExpr::beq]), _ => by crush([VExpr::beq]) },
        VExpr::sort(u1) => match b {
            VExpr::sort(u2) => {
                vlevel_beq_sound(u1, u2);
                by crush([VExpr::beq])
            }
            _ => by crush([VExpr::beq]),
        },
        VExpr::r#const(c1, us1) => match b {
            VExpr::r#const(c2, us2) => {
                vname_beq_sound(c1, c2);
                levels_beq_imp(us1, us2);
                by crush([VExpr::beq])
            }
            _ => by crush([VExpr::beq]),
        },
        VExpr::app(f1, x1) => match b {
            VExpr::app(f2, x2) => {
                vexpr_beq_sound(f1, f2);
                vexpr_beq_sound(x1, x2);
                by crush([VExpr::beq])
            }
            _ => by crush([VExpr::beq]),
        },
        VExpr::proj(s1, _, e1) => match b {
            VExpr::proj(s2, _, e2) => {
                vname_beq_sound(s1, s2);
                vexpr_beq_sound(e1, e2);
                by crush([VExpr::beq])
            }
            _ => by crush([VExpr::beq]),
        },
        VExpr::lam(t1, d1) => match b {
            VExpr::lam(t2, d2) => {
                vexpr_beq_sound(t1, t2);
                vexpr_beq_sound(d1, d2);
                by crush([VExpr::beq])
            }
            _ => by crush([VExpr::beq]),
        },
        VExpr::forallE(t1, d1) => match b {
            VExpr::forallE(t2, d2) => {
                vexpr_beq_sound(t1, t2);
                vexpr_beq_sound(d1, d2);
                by crush([VExpr::beq])
            }
            _ => by crush([VExpr::beq]),
        },
    }
}

pub law vexpr_beq_complete(a: VExpr, b: VExpr)
    ensures a == b ==> a.beq(b) == true
{
    vexpr_beq_refl(a);
    by crush
}

impl Eq for VExpr {
    open(pub) fn eq(&self, other: &VExpr) -> bool { self.beq(*other) }
    law eq_spec(a, b) {
        vexpr_beq_sound(a, b);
        vexpr_beq_complete(a, b);
        by crush([Self::eq])
    }
}

// ---- Fundamental de Bruijn & substitution laws (10 laws) --------------------------------------------

#[simp]
pub law lift_n_zero(e: VExpr, k: Nat)
    ensures e.liftN(0, k) == e
{
    match e {
        VExpr::bvar(_) => by crush([VExpr::liftN, liftVar]),
        VExpr::sort(_) | VExpr::r#const(_, _) => by crush([VExpr::liftN]),
        VExpr::app(f, a) => { lift_n_zero(f, k); lift_n_zero(a, k); by crush([VExpr::liftN]) }
        VExpr::proj(_, _, s) => {
            lift_n_zero(s, k);
            by crush([VExpr::liftN])
        }
        VExpr::lam(ty, body) | VExpr::forallE(ty, body) => { lift_n_zero(ty, k); lift_n_zero(body, k + 1); by crush([VExpr::liftN]) }
    }
}

pub law lift_n_compose(e: VExpr, n1: Nat, n2: Nat, k1: Nat, k2: Nat)
    requires k1 <= k2 && k2 <= n1 + k1
    ensures e.liftN(n1, k1).liftN(n2, k2) == e.liftN(n1 + n2, k1)
{
    match e {
        VExpr::bvar(_) => by crush([VExpr::liftN, liftVar]),
        VExpr::sort(_) | VExpr::r#const(_, _) => by crush([VExpr::liftN]),
        VExpr::app(f, a) => { lift_n_compose(f, n1, n2, k1, k2); lift_n_compose(a, n1, n2, k1, k2); by crush([VExpr::liftN]) }
        VExpr::proj(_, _, s) => {
            lift_n_compose(s, n1, n2, k1, k2);
            by crush([VExpr::liftN])
        }
        VExpr::lam(ty, body) | VExpr::forallE(ty, body) => {
            lift_n_compose(ty, n1, n2, k1, k2);
            lift_n_compose(body, n1, n2, k1 + 1, k2 + 1);
            by crush([VExpr::liftN])
        }
    }
}

pub law closed_lift_noop(e: VExpr, n: Nat, k: Nat, j: Nat)
    requires e.ClosedN(k) && k <= j
    ensures e.liftN(n, j) == e
{
    match e {
        VExpr::bvar(_) => by crush([VExpr::ClosedN, VExpr::liftN, liftVar]),
        VExpr::sort(_) | VExpr::r#const(_, _) => by crush([VExpr::liftN]),
        VExpr::app(f, a) => { closed_lift_noop(f, n, k, j); closed_lift_noop(a, n, k, j); by crush([VExpr::ClosedN, VExpr::liftN]) }
        VExpr::proj(_, _, s) => {
            closed_lift_noop(s, n, k, j);
            by crush([VExpr::ClosedN, VExpr::liftN])
        }
        VExpr::lam(ty, body) | VExpr::forallE(ty, body) => {
            closed_lift_noop(ty, n, k, j);
            closed_lift_noop(body, n, k + 1, j + 1);
            by crush([VExpr::ClosedN, VExpr::liftN])
        }
    }
}

pub law closed_n_mono(e: VExpr, k1: Nat, k2: Nat)
    requires e.ClosedN(k1) && k1 <= k2
    ensures e.ClosedN(k2)
{
    match e {
        VExpr::bvar(_) | VExpr::sort(_) | VExpr::r#const(_, _) => by crush([VExpr::ClosedN]),
        VExpr::app(f, a) => { closed_n_mono(f, k1, k2); closed_n_mono(a, k1, k2); by crush([VExpr::ClosedN]) }
        VExpr::proj(_, _, s) => {
            closed_n_mono(s, k1, k2);
            by crush([VExpr::ClosedN])
        }
        VExpr::lam(ty, body) | VExpr::forallE(ty, body) => {
            closed_n_mono(ty, k1, k2);
            closed_n_mono(body, k1 + 1, k2 + 1);
            by crush([VExpr::ClosedN])
        }
    }
}

pub law closed_inst_at_noop(e: VExpr, arg: VExpr, k: Nat, j: Nat)
    requires e.ClosedN(k) && k <= j
    ensures e.instN(arg, j) == e
{
    match e {
        VExpr::bvar(_) => by crush([VExpr::ClosedN, VExpr::instN, VExpr::instVar]),
        VExpr::sort(_) | VExpr::r#const(_, _) => by crush([VExpr::instN]),
        VExpr::app(f, a) => { closed_inst_at_noop(f, arg, k, j); closed_inst_at_noop(a, arg, k, j); by crush([VExpr::ClosedN, VExpr::instN]) }
        VExpr::proj(_, _, s) => {
            closed_inst_at_noop(s, arg, k, j);
            by crush([VExpr::ClosedN, VExpr::instN])
        }
        VExpr::lam(ty, body) | VExpr::forallE(ty, body) => {
            closed_inst_at_noop(ty, arg, k, j);
            closed_inst_at_noop(body, arg, k + 1, j + 1);
            by crush([VExpr::ClosedN, VExpr::instN])
        }
    }
}

#[simp]
pub law inst_l_commutes_lift_n(e: VExpr, n: Nat, k: Nat, ls: Seq<VLevel>)
    ensures e.liftN(n, k).instL(ls) == e.instL(ls).liftN(n, k)
{
    match e {
        VExpr::bvar(_) | VExpr::sort(_) | VExpr::r#const(_, _) => by crush([VExpr::liftN, VExpr::instL]),
        VExpr::app(f, a) => {
            inst_l_commutes_lift_n(f, n, k, ls);
            inst_l_commutes_lift_n(a, n, k, ls);
            by crush([VExpr::liftN, VExpr::instL])
        }
        VExpr::proj(_, _, s) => {
            inst_l_commutes_lift_n(s, n, k, ls);
            by crush([VExpr::liftN, VExpr::instL])
        }
        VExpr::lam(ty, body) | VExpr::forallE(ty, body) => {
            inst_l_commutes_lift_n(ty, n, k, ls);
            inst_l_commutes_lift_n(body, n, k + 1, ls);
            by crush([VExpr::liftN, VExpr::instL])
        }
    }
}

#[simp]
pub law inst_l_commutes_inst_at(body: VExpr, arg: VExpr, k: Nat, ls: Seq<VLevel>)
    ensures body.instN(arg, k).instL(ls) == body.instL(ls).instN(arg.instL(ls), k)
{
    match body {
        VExpr::bvar(_) => { inst_l_commutes_lift_n(arg, k, 0, ls); by crush([VExpr::instN, VExpr::instL, VExpr::instVar]) }
        VExpr::sort(_) | VExpr::r#const(_, _) => by crush([VExpr::instN, VExpr::instL]),
        VExpr::app(f, a) => {
            inst_l_commutes_inst_at(f, arg, k, ls);
            inst_l_commutes_inst_at(a, arg, k, ls);
            by crush([VExpr::instN, VExpr::instL])
        }
        VExpr::proj(_, _, s) => {
            inst_l_commutes_inst_at(s, arg, k, ls);
            by crush([VExpr::instN, VExpr::instL])
        }
        VExpr::lam(ty, b) | VExpr::forallE(ty, b) => {
            inst_l_commutes_inst_at(ty, arg, k, ls);
            inst_l_commutes_inst_at(b, arg, k + 1, ls);
            by crush([VExpr::instN, VExpr::instL])
        }
    }
}

pub law inst_l_commutes_inst(body: VExpr, arg: VExpr, ls: Seq<VLevel>)
    ensures body.inst(arg).instL(ls) == body.instL(ls).inst(arg.instL(ls))
    by crush([VExpr::inst, inst_l_commutes_inst_at]);

pub law level_wf_lift_n(e: VExpr, n: Nat, k: Nat, uvars: Nat)
    requires e.LevelWF(uvars)
    ensures e.liftN(n, k).LevelWF(uvars)
{
    match e {
        VExpr::bvar(_) | VExpr::sort(_) | VExpr::r#const(_, _) => by crush([VExpr::liftN, VExpr::LevelWF]),
        VExpr::app(f, a) => { level_wf_lift_n(f, n, k, uvars); level_wf_lift_n(a, n, k, uvars); by crush([VExpr::liftN, VExpr::LevelWF]) }
        VExpr::proj(_, _, s) => {
            level_wf_lift_n(s, n, k, uvars);
            by crush([VExpr::liftN, VExpr::LevelWF])
        }
        VExpr::lam(ty, body) | VExpr::forallE(ty, body) => {
            level_wf_lift_n(ty, n, k, uvars);
            level_wf_lift_n(body, n, k + 1, uvars);
            by crush([VExpr::liftN, VExpr::LevelWF])
        }
    }
}

pub law level_wf_inst_at(body: VExpr, arg: VExpr, k: Nat, uvars: Nat)
    requires body.LevelWF(uvars) && arg.LevelWF(uvars)
    ensures body.instN(arg, k).LevelWF(uvars)
{
    match body {
        VExpr::bvar(_) => { level_wf_lift_n(arg, k, 0, uvars); by crush([VExpr::instN, VExpr::LevelWF, VExpr::instVar]) }
        VExpr::sort(_) | VExpr::r#const(_, _) => by crush([VExpr::instN, VExpr::LevelWF]),
        VExpr::app(f, a) => { level_wf_inst_at(f, arg, k, uvars); level_wf_inst_at(a, arg, k, uvars); by crush([VExpr::instN, VExpr::LevelWF]) }
        VExpr::proj(_, _, s) => {
            level_wf_inst_at(s, arg, k, uvars);
            by crush([VExpr::instN, VExpr::LevelWF])
        }
        VExpr::lam(ty, b) | VExpr::forallE(ty, b) => {
            level_wf_inst_at(ty, arg, k, uvars);
            level_wf_inst_at(b, arg, k + 1, uvars);
            by crush([VExpr::instN, VExpr::LevelWF])
        }
    }
}
