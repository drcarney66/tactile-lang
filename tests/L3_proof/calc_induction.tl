//! L3_proof: `calc` chains (equality, bare law paths, partial `_` instances, named hypotheses,
//! heterogeneous order steps, and `.is_perm(..)` method relations), `induction x using Seq::snoc_ind`
//! with recursive calls as hypotheses, structural `match` induction on a ghost AST, and `assert`
//! proof blocks.
#![oracle(pass)]
#![run(0)]
#![auto(lang::seq)]

use derive::copy::derive;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::ghost_num::{Int, Nat};
use lang::int::{u8, u64, usize};
use lang::seq::Seq;
use std::spec::perm::{RelPerm, is_perm, perm_swap};

/// Associative operation with identity for `calc` and `induction` demonstrations.
pub trait Monoid: Copy + Eq {
    fn unit() -> Self;
    fn op(a: Self, b: Self) -> Self;
    law assoc(a: Self, b: Self, c: Self)
        ensures Self::op(Self::op(a, b), c) == Self::op(a, Self::op(b, c));
    law unit_l(a: Self) ensures Self::op(Self::unit(), a) == a;
    law unit_r(a: Self) ensures Self::op(a, Self::unit()) == a;
}

/// Wrapping `u64` additive monoid used by `main` to verify concrete evaluations.
#[derive(Copy, Eq)]
pub struct Add64(pub u64);

impl Monoid for Add64 {
    open fn unit() -> Add64 {
        Add64(0u64)
    }

    open fn op(a: Add64, b: Add64) -> Add64 {
        Add64(a.0.wrapping_add(b.0))
    }

    law assoc(a, b, c) by bv([Add64::op]);
    law unit_l(a) by simp([Add64::op, Add64::unit]);
    law unit_r(a) by simp([Add64::op, Add64::unit]);
}

/// Left monoid fold over a mathematical sequence `Seq<M>`.
pub open(pub) ghost fn sum<M: Monoid>(s: Seq<M>) -> M {
    s.fold(M::unit(), M::op)
}

/// `induction b using Seq::snoc_ind` with `calc` and recursive call `sum_concat(a, b0)` as the
/// induction hypothesis.
pub law sum_concat<M: Monoid>(a: Seq<M>, b: Seq<M>)
    ensures sum(a ++ b) == M::op(sum(a), sum(b))
{
    induction b using Seq::snoc_ind {
        empty => by simp([sum, M::unit_r, Seq::append_empty]),
        snoc(b0, x) => calc {
            sum(a ++ b0.push(x));
            == sum((a ++ b0).push(x)) by Seq::append_push(a, b0, x);
            == M::op(sum(a ++ b0), x) by simp([sum, Seq::fold_push]);
            == M::op(M::op(sum(a), sum(b0)), x) by sum_concat(a, b0);
            == M::op(sum(a), M::op(sum(b0), x)) by M::assoc;
            == M::op(sum(a), sum(b0.push(x))) by simp([sum, Seq::fold_push]);
        }
    }
}

/// `calc` chain demonstrating partial instance holes `M::assoc(_, b, _)` and a named hypothesis.
pub law reassociate_four<M: Monoid>(a: M, b: M, c: M, d: M, e: M)
    requires eq_cd: M::op(c, d) == e
    ensures M::op(M::op(M::op(a, b), c), d) == M::op(a, M::op(b, e))
{
    calc {
        M::op(M::op(M::op(a, b), c), d);
        == M::op(M::op(a, b), M::op(c, d)) by M::assoc;
        == M::op(M::op(a, b), e) by eq_cd;
        == M::op(a, M::op(b, e)) by M::assoc(_, b, _);
    }
}

/// Heterogeneous order `calc` chain composing `<=`, `<`, and `==` via `lang::trans::Trans`.
pub law strict_chain_bounds(a: Int, b: Int, c: Int, d: Int)
    requires h1: a <= b
    requires h2: b < c
    requires h3: c == d
    ensures a < d
{
    calc {
        a;
        <= b by h1;
        < c by h2;
        == d by h3;
    }
}

/// Method-relation `calc` chain composing `.is_perm(..)` steps via `RelPerm`.
pub law double_swap_is_perm<T: Eq>(s: Seq<T>, i: Nat, j: Nat, k: Nat)
    requires i < s.len() && j < s.len() && k < s.len()
    ensures is_perm(s.swap(i, j).swap(j, k), s)
{
    calc {
        s.swap(i, j).swap(j, k);
        .is_perm(s.swap(i, j)) by perm_swap(s.swap(i, j), j, k);
        .is_perm(s) by perm_swap(s, i, j);
    }
}

/// Ghost arithmetic expression tree for structural `match` induction.
pub ghost enum Expr {
    Const(Int),
    Add(Expr, Expr),
    Neg(Expr),
}

/// Evaluates a ghost `Expr` to its exact `Int` meaning.
pub open(pub) ghost fn eval_expr(e: Expr) -> Int {
    match e {
        Const(n) => n,
        Add(l, r) => eval_expr(l) + eval_expr(r),
        Neg(inner) => -eval_expr(inner),
    }
}

/// Eliminates double negation `Neg(Neg(x))` and additive zero `Add(x, Const(0))` recursively.
pub open(pub) ghost fn simplify_expr(e: Expr) -> Expr {
    match e {
        Const(n) => Expr::Const(n),
        Add(l, r) => {
            let sl: Expr = simplify_expr(l);
            let sr: Expr = simplify_expr(r);
            match sr {
                Const(0) => sl,
                _ => Expr::Add(sl, sr),
            }
        }
        Neg(inner) => {
            let si: Expr = simplify_expr(inner);
            match si {
                Neg(x) => x,
                _ => Expr::Neg(si),
            }
        }
    }
}

/// Structural induction via `match` proving `simplify_expr` preserves `eval_expr`.
pub law simplify_expr_sound(e: Expr)
    ensures eval_expr(simplify_expr(e)) == eval_expr(e)
{
    match e {
        Const(n) => by simp([simplify_expr, eval_expr]),
        Add(l, r) => {
            simplify_expr_sound(l);
            simplify_expr_sound(r);
            by crush([simplify_expr, eval_expr])
        }
        Neg(inner) => {
            simplify_expr_sound(inner);
            by crush([simplify_expr, eval_expr])
        }
    }
}

/// Universal proof block introduction (`assert forall .. by { .. }`).
pub law all_double_neg_sound()
    ensures forall n: Int { eval_expr(simplify_expr(Expr::Neg(Expr::Neg(Expr::Const(n))))) == n }
{
    assert step: forall n: Int {
        eval_expr(simplify_expr(Expr::Neg(Expr::Neg(Expr::Const(n))))) == n
    } by {
        simplify_expr_sound(Expr::Neg(Expr::Neg(Expr::Const(n))));
        by crush([eval_expr])
    };
    by step
}

/// Computes concrete monoid folds matching `sum_concat` and returns `0u8`.
pub fn main() -> u8 {
    let a: [Add64; 2usize] = [Add64(3u64), Add64(4u64)];
    let b: [Add64; 2usize] = [Add64(5u64), Add64(6u64)];
    let lhs: Add64 = Add64::op(Add64::op(a[0usize], a[1usize]), Add64::op(b[0usize], b[1usize]));
    let rhs: Add64 = Add64::op(
        Add64::op(Add64::op(a[0usize], a[1usize]), b[0usize]),
        b[1usize],
    );

    if lhs == rhs && lhs.0 == 18u64 {
        0u8
    } else {
        1u8
    }
}

/// Agreement theorem tying `main`'s proof model to `#![run(0)]`.
pub law main_returns_run()
    ensures main() == 0u8
    by eval([main::body]);
