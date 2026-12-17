//! Certified zero-cost abstraction pair: iterator & `Monoid` fold vs hand-written indexed loop
//! (`tests/zero_cost/iter_vs_loop.tl`).
//!
//! Backs `tools/benches/runner.tl` and `tools/benches/cost_sync.tl`:
//! - Compares the abstract iterator + trait-polymorphic fold (`fold_u64_iter`, backed by
//!   `for x in it: xs.iter().copied()` and `Monoid` over `WrapSum`) against its hand-written
//!   indexed twin (`fold_u64_loop`) on certified A64/x64 machine output.
//! - After monomorphization, inlining by `inst`, and bounds-check elimination from loop invariants,
//!   both certified functions must emit identical A64 instructions up to register renaming
//!   (`CodeEquivVerdict::IdenticalUpToRegRename`) with zero residual checks after proof.

#![oracle(pass)]
#![run(0)]

use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::ghost_num::Nat;
use lang::int::{u8, u64, usize};
use lang::seq::Seq;
use std::alloc::alloc::Alloc;
use std::alloc::string::String;
use std::cmp::View;
use std::iter::{Iterator, RefIteratorExt};
use tools::benches::runner::{ZERO_COST_MAX_RATIO_MILLI, ZeroCostTwinSpec};

// ---- Monoid Trait & Wrapping 64-Bit Sum Instance ----------------------------------------------------

/// Algebraic monoid over a `Copy + Eq` carrier type.
pub trait Monoid: Copy + Eq {
    /// Identity element of `Self::op`.
    fn unit() -> Self;

    /// Associative binary operation.
    fn op(a: Self, b: Self) -> Self;

    /// Associativity law.
    law assoc(a: Self, b: Self, c: Self)
        ensures Self::op(Self::op(a, b), c) == Self::op(a, Self::op(b, c));

    /// Left-identity law.
    law unit_l(a: Self)
        ensures Self::op(Self::unit(), a) == a;

    /// Right-identity law.
    law unit_r(a: Self)
        ensures Self::op(a, Self::unit()) == a;
}

/// 64-bit unsigned integer under wrapping addition (`Monoid` instance matching the syntax rules).
pub struct WrapSum(pub u64);

impl Copy for WrapSum {
    open(pub) fn copy(&self) -> (r: WrapSum)
        ensures r == *self
    {
        WrapSum(self.0)
    }
}

impl Eq for WrapSum {
    open(pub) fn eq(&self, other: &WrapSum) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.0 == other.0
    }
    law eq_spec(a, b) by crush([WrapSum::eq]);
}

impl Monoid for WrapSum {
    open(pub) fn unit() -> WrapSum {
        WrapSum(0u64)
    }

    open(pub) fn op(a: WrapSum, b: WrapSum) -> WrapSum {
        WrapSum(a.0.wrapping_add(b.0))
    }

    law assoc(a, b, c) by bv([WrapSum::op]);
    law unit_l(a) by simp([WrapSum::op, WrapSum::unit]);
    law unit_r(a) by simp([WrapSum::op, WrapSum::unit]);
}

// ---- Ghost Specifications ---------------------------------------------------------------------------

/// Ghost monoid fold over a sequence `s: Seq<M>`.
pub open(pub) ghost fn monoid_sum<M: Monoid>(s: Seq<M>) -> M {
    s.fold(M::unit(), M::op)
}

/// Pure wrapping addition step for `Seq<u64>::fold`.
pub open(pub) ghost fn wrap_add_u64(a: u64, b: u64) -> u64 {
    a.wrapping_add(b)
}

/// Ghost wrapping sum over a `Seq<u64>`.
pub open(pub) ghost fn wrap_sum_u64(s: Seq<u64>) -> u64 {
    s.fold(0u64, wrap_add_u64)
}

// ---- Certified Zero-Cost Pair: Abstract Iterator Twin vs Hand-Written Indexed Loop ------------------

/// Generic element-iterator fold over any `M: Monoid` using named iterator `it:`.
pub fn fold_elems<M: Monoid>(xs: &[M]) -> (acc: M)
    ensures acc == monoid_sum(xs.view())
{
    let mut acc = M::unit();
    for x in it: xs.iter().copied()
        invariant acc == monoid_sum(it.seen())
    {
        acc = M::op(acc, x);
    }
    acc
}

/// Abstract twin: sums `xs: &[u64]` via the `SliceIter::copied()` element iterator adapter.
///
/// Certified zero-cost target paired with `fold_u64_loop` (`[bench::fold_u64]`).
pub fn fold_u64_iter(xs: &[u64]) -> (acc: u64)
    ensures acc == wrap_sum_u64(xs.view())
{
    let mut acc: u64 = 0u64;
    for x in it: xs.iter().copied()
        invariant acc == wrap_sum_u64(it.seen())
    {
        acc = acc.wrapping_add(x);
    }
    acc
}

/// Hand-written twin: sums `xs: &[u64]` via an explicit indexed `while` loop with proved bounds
/// (zero bounds checks after proof).
pub fn fold_u64_loop(xs: &[u64]) -> (acc: u64)
    ensures acc == wrap_sum_u64(xs.view())
{
    let mut acc: u64 = 0u64;
    let mut i: usize = 0usize;
    let n = xs.len();
    while i < n
        invariant i <= n
        invariant acc == wrap_sum_u64(xs.view().subrange(0, i as Nat))
        decreases n - i
    {
        acc = acc.wrapping_add(xs[i]);
        i += 1usize;
    }
    acc
}

/// Canonical `ZeroCostTwinSpec` registered with `tools::benches::runner` for `[bench::fold_u64]`.
pub fn zero_cost_twin_spec() -> (spec: ZeroCostTwinSpec) with Alloc
    ensures spec.require_code_equiv && spec.max_ratio_milli == ZERO_COST_MAX_RATIO_MILLI
{
    ZeroCostTwinSpec {
        abstract_symbol: String::from_str("fold_u64_iter"),
        handwritten_symbol: String::from_str("fold_u64_loop"),
        require_code_equiv: true,
        max_ratio_milli: ZERO_COST_MAX_RATIO_MILLI,
    }
}

// ---- Main Entry Point -------------------------------------------------------------------------------

/// Exercises both `fold_u64_iter` and `fold_u64_loop` plus generic `fold_elems::<WrapSum>` on a
/// 16-element array (`sum 1..=16 == 136`) and confirms identical results.
pub fn main() -> u8 {
    let data: [u64; 16] = [
        1u64, 2u64, 3u64, 4u64, 5u64, 6u64, 7u64, 8u64,
        9u64, 10u64, 11u64, 12u64, 13u64, 14u64, 15u64, 16u64,
    ];
    let r_iter = fold_u64_iter(data.as_slice());
    let r_loop = fold_u64_loop(data.as_slice());
    if r_iter != r_loop || r_iter != 136u64 {
        return 1u8;
    }

    let wrapped: [WrapSum; 4] = [WrapSum(10u64), WrapSum(20u64), WrapSum(30u64), WrapSum(40u64)];
    let r_monoid = fold_elems::<WrapSum>(wrapped.as_slice());
    if r_monoid.0 != 100u64 {
        return 2u8;
    }

    0u8
}

// ---- Functional Equivalence Laws --------------------------------------------------------------------

/// `fold_u64_iter` and `fold_u64_loop` compute identical results for every input slice `xs`.
pub law iter_twin_equals_loop_twin(xs: &[u64])
    ensures fold_u64_iter(xs) == fold_u64_loop(xs)
    by crush([fold_u64_iter::ensures(xs), fold_u64_loop::ensures(xs)]);

/// `main()` agrees with `#![run(0)]`.
pub law main_returns_run()
    ensures main() == 0u8
    by eval([main::body, fold_elems::body, fold_u64_iter::body, fold_u64_loop::body]);
