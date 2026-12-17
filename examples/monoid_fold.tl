//! Lawful `Monoid` trait, `WrapSum` implementation, and generic index/iterator folds.
//!
//! Demonstrates:
//! - `trait Monoid: Copy + Eq` declaring algebraic laws (`assoc`, `unit_l`, `unit_r`);
//! - `impl Monoid for WrapSum` using `open fn` methods and names-only `ImplLaw` proofs (`bv`, `simp`);
//! - `pub open(pub) ghost fn sum` unfolding over `Seq::fold`;
//! - both indexed `fold` and named-iterator `for x in it: xs.iter().copied()` `fold_elems`.

use derive::copy::derive;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::int::{u8, u64, usize};
use lang::seq::Seq;
use std::cmp::View;
use std::iter::RefIteratorExt;
use std::slice;

/// Associative binary operation with two-sided identity over a `Copy + Eq` type.
pub trait Monoid: Copy + Eq {
    /// Identity element for `Self::op`.
    fn unit() -> Self;

    /// Associative combining operation.
    fn op(a: Self, b: Self) -> Self;

    /// Associativity of `Self::op`.
    law assoc(a: Self, b: Self, c: Self)
        ensures Self::op(Self::op(a, b), c) == Self::op(a, Self::op(b, c));

    /// Left identity law for `Self::unit()`.
    law unit_l(a: Self)
        ensures Self::op(Self::unit(), a) == a;

    /// Right identity law for `Self::unit()`.
    law unit_r(a: Self)
        ensures Self::op(a, Self::unit()) == a;
}

/// Wrapping 64-bit unsigned addition monoid.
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

/// Ghost left-fold specification of a monoid sum over a sequence.
pub open(pub) ghost fn sum<M: Monoid>(s: Seq<M>) -> M {
    s.fold(M::unit(), M::op)
}

/// Folds `xs` by index using `M::unit()` and `M::op`.
///
/// Per element, one load and one `op` (inlined by `inst` after monomorphization).
pub fn fold<M: Monoid>(xs: &[M]) -> (acc: M)
    ensures acc == sum(xs.view())
{
    let mut acc = M::unit();
    for i in 0usize..xs.len()
        invariant acc == sum(xs.view()[..i])
    {
        assert xs.view()[..i + 1] == xs.view()[..i].push(xs[i]) by Seq::take_succ;
        acc = M::op(acc, xs[i]);
    }
    acc
}

/// Folds `xs` via a named element iterator so the loop invariant can state progress with `it.seen()`.
pub fn fold_elems<M: Monoid>(xs: &[M]) -> (acc: M)
    ensures acc == sum(xs.view())
{
    let mut acc = M::unit();
    for x in it: xs.iter().copied()
        invariant acc == sum(it.seen())
    {
        acc = M::op(acc, x);
    }
    acc
}

/// Exercises `fold` and `fold_elems` on `WrapSum`.
pub fn main() -> u8 {
    let xs = [WrapSum(10u64), WrapSum(20u64), WrapSum(12u64)];
    let a = fold(&xs);
    let b = fold_elems(&xs);
    if a == WrapSum(42u64) && b == WrapSum(42u64) {
        0u8
    } else {
        1u8
    }
}

/// Confirms `main` exits with `0u8`.
pub law main_ok()
    ensures main() == 0u8
    by eval([main::body, fold::body, fold_elems::body]);
