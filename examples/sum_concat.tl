//! Monoid homomorphisms, reverse-sequence induction (`Seq::snoc_ind`), and equational `calc`
//! proofs (`examples/sum_concat.tl`).
//!
//! Demonstrates:
//! - Lawful trait `Monoid: Copy + Eq` with verified `WrapSum` implementation;
//! - Cross-crate transparent ghost specification `pub open(pub) ghost fn sum`;
//! - Reverse induction (`induction b using Seq::snoc_ind`) whose induction hypothesis is the
//!   recursive law call `sum_concat(a, b0)`;
//! - Step-by-step equational `calc` chain checked as one rewrite per step at `--check`;
//! - Using `sum_concat` as a ghost lemma inside an executable split-fold (`fold_split`).

use derive::copy::derive;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::int::{u8, u64, usize};
use lang::seq::Seq;
use std::cmp::View;

/// An associative binary operation with a two-sided identity over a `Copy + Eq` carrier.
pub trait Monoid: Copy + Eq {
    /// Two-sided identity element of `Self::op`.
    fn unit() -> Self;

    /// Associative binary combination operator.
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

/// 64-bit unsigned integer under wrapping addition, forming a `Monoid`.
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

/// Mathematical monoid sum of a sequence `s` via left fold from `M::unit()`.
pub open(pub) ghost fn sum<M: Monoid>(s: Seq<M>) -> M {
    s.fold(M::unit(), M::op)
}

/// Homomorphism law: `sum` maps sequence concatenation `++` to `M::op`.
///
/// Proved by reverse induction (`Seq::snoc_ind`) on `b` with an equational `calc` chain in the
/// `snoc` arm citing the recursive induction hypothesis `sum_concat(a, b0)`.
pub law sum_concat<M: Monoid>(a: Seq<M>, b: Seq<M>)
    ensures sum(a ++ b) == M::op(sum(a), sum(b))
{
    induction b using Seq::snoc_ind {
        empty => by simp([sum, M::unit_r, Seq::append_empty]),
        snoc(b0, x) => calc {
            sum(a ++ b0.push(x));
            == M::op(sum(a ++ b0), x) by simp([sum, Seq::append_push, Seq::fold_push]);
            == M::op(M::op(sum(a), sum(b0)), x) by sum_concat(a, b0);
            == M::op(sum(a), M::op(sum(b0), x)) by M::assoc;
            == M::op(sum(a), sum(b0.push(x))) by simp([sum, Seq::fold_push]);
        }
    }
}

/// Folds a slice `xs` sequentially from left to right.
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

/// Splits `xs` at `mid`, folds each half independently, and combines both halves via `M::op`.
///
/// Applies `sum_concat` as a ghost lemma to recombine `sum(xs[..mid])` and `sum(xs[mid..])`.
pub fn fold_split<M: Monoid>(xs: &[M], mid: usize) -> (acc: M)
    requires mid <= xs.len()
    ensures acc == sum(xs.view())
{
    let left = fold(&xs[..mid]);
    let right = fold(&xs[mid..]);
    ghost sum_concat(xs.view()[..mid], xs.view()[mid..]);
    assert xs.view()[..mid] ++ xs.view()[mid..] == xs.view() by Seq::ext;
    M::op(left, right)
}

/// Exercises `fold_split` on `WrapSum` and verifies agreement with `fold`.
pub fn main() -> (code: u8)
    ensures code == 0u8
{
    let data: [WrapSum; 4] = [WrapSum(10u64), WrapSum(20u64), WrapSum(7u64), WrapSum(5u64)];
    let whole = fold(data.as_slice());
    let split = fold_split(data.as_slice(), 2usize);
    if whole == split && split == WrapSum(42u64) {
        0u8
    } else {
        1u8
    }
}

/// Release check confirming `main()` returns `0u8`.
pub law main_returns_zero()
    ensures main() == 0u8
    by eval([main::body, fold::body, fold_split::body]);
