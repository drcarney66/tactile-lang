//! L2_poly: traits with laws (`Monoid: Copy + Eq`, `Group` with defaulted `inv_r`), names-only
//! `ImplLaw` proofs, `open fn` impl members, generic index and named-iterator folds (`for x in it:
//! ..`), and generic `calc` cancellation law.
#![oracle(pass)]
#![run(15)]
#![auto(lang::seq)]

use derive::copy::derive;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::ghost_num::Nat;
use lang::int::{u8, u64, usize};
use lang::seq::Seq;
use std::cmp::View;
use std::iter::RefIteratorExt;

/// Associative binary operation with a two-sided identity; `Eq` makes fold postconditions `bool`.
pub trait Monoid: Copy + Eq {
    fn unit() -> Self;
    fn op(a: Self, b: Self) -> Self;
    law assoc(a: Self, b: Self, c: Self)
        ensures Self::op(Self::op(a, b), c) == Self::op(a, Self::op(b, c));
    law unit_l(a: Self) ensures Self::op(Self::unit(), a) == a;
    law unit_r(a: Self) ensures Self::op(a, Self::unit()) == a;
}

/// Monoid with left inverses; `inv_r` carries a default `calc` proof so impls may omit it.
pub trait Group: Monoid {
    fn inv(a: Self) -> Self;
    law inv_l(a: Self) ensures Self::op(Self::inv(a), a) == Self::unit();
    law inv_r(a: Self)
        ensures Self::op(a, Self::inv(a)) == Self::unit()
    {
        let i: Self = Self::inv(a);
        let ii: Self = Self::inv(i);
        calc {
            Self::op(a, i);
            == Self::op(Self::unit(), Self::op(a, i)) by Self::unit_l;
            == Self::op(Self::op(ii, i), Self::op(a, i)) by Self::inv_l(i);
            == Self::op(ii, Self::op(i, Self::op(a, i))) by Self::assoc;
            == Self::op(ii, Self::op(Self::op(i, a), i)) by Self::assoc;
            == Self::op(ii, Self::op(Self::unit(), i)) by Self::inv_l(a);
            == Self::op(ii, i) by Self::unit_l;
            == Self::unit() by Self::inv_l(i);
        }
    }
}

/// Wrapping `u64` additive group: total, overflow-free, and decidably `Eq`.
#[derive(Copy, Eq)]
pub struct WrapSum(pub u64);

impl Monoid for WrapSum {
    open fn unit() -> WrapSum {
        WrapSum(0u64)
    }

    open fn op(a: WrapSum, b: WrapSum) -> WrapSum {
        WrapSum(a.0.wrapping_add(b.0))
    }

    law assoc(a, b, c) by bv([WrapSum::op]);
    law unit_l(a) by simp([WrapSum::op, WrapSum::unit]);
    law unit_r(a) by simp([WrapSum::op, WrapSum::unit]);
}

impl Group for WrapSum {
    open fn inv(a: WrapSum) -> WrapSum {
        WrapSum(a.0.wrapping_neg())
    }

    law inv_l(a) by bv([WrapSum::op, WrapSum::inv, WrapSum::unit]);
}

/// Ghost monoid fold specification (`pub open(pub) ghost fn` so callers outside may unfold it).
pub open(pub) ghost fn sum<M: Monoid>(s: Seq<M>) -> M {
    s.fold(M::unit(), M::op)
}

/// Left cancellation in any `Group`, proved by `calc` with bare law paths and named hypothesis.
pub law cancel_left<G: Group>(a: G, b: G, c: G)
    requires same: G::op(a, b) == G::op(a, c)
    ensures b == c
{
    calc {
        b;
        == G::op(G::unit(), b) by G::unit_l(b);
        == G::op(G::op(G::inv(a), a), b) by G::inv_l(a);
        == G::op(G::inv(a), G::op(a, b)) by G::assoc;
        == G::op(G::inv(a), G::op(a, c)) by same;
        == G::op(G::op(G::inv(a), a), c) by G::assoc;
        == G::op(G::unit(), c) by G::inv_l(a);
        == c by G::unit_l(c);
    }
}

/// Index-loop monoid fold over a slice `&[M]`.
pub fn fold_slice<M: Monoid>(xs: &[M]) -> (acc: M)
    ensures acc == sum(xs.view())
{
    let mut acc: M = M::unit();
    for i in 0usize..xs.len()
        invariant acc == sum(xs.view()[..i])
    {
        assert xs.view()[..i + 1] == xs.view()[..i].push(xs[i]) by Seq::take_succ(xs.view(), i as Nat);
        acc = M::op(acc, xs[i]);
    }
    acc
}

/// Named-iterator element fold over `xs.iter().copied()`.
pub fn fold_elems<M: Monoid>(xs: &[M]) -> (acc: M)
    ensures acc == sum(xs.view())
{
    let mut acc: M = M::unit();
    for x in it: xs.iter().copied()
        invariant acc == sum(it.seen())
    {
        acc = M::op(acc, x);
    }
    acc
}

/// Exercises `Monoid` and `Group` impls plus both generic folds, returning `15u8`.
pub fn main() -> u8 {
    let items: [WrapSum; 5usize] = [
        WrapSum(1u64),
        WrapSum(2u64),
        WrapSum(3u64),
        WrapSum(4u64),
        WrapSum(5u64),
    ];
    let r1: WrapSum = fold_slice(items.as_slice());
    let r2: WrapSum = fold_elems(items.as_slice());
    let inv_check: WrapSum = WrapSum::op(r1, WrapSum::inv(r1));

    if r1 == r2 && inv_check == WrapSum::unit() && r1.0 == 15u64 {
        u8::narrow(r1.0)
    } else {
        1u8
    }
}

/// Agreement theorem tying `main`'s proof model to `#![run(15)]`.
pub law main_returns_run()
    ensures main() == 15u8
    by eval([main::body, fold_slice::body, fold_elems::body]);
