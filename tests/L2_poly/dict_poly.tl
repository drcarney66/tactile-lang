//! L2_poly: `#[dict]` dictionary-passing polymorphic functions (`CallInd` without monomorphization)
//! and consuming generic iterators with explicit `with I::E + I::Drop` drop rows, including a
//! custom `Drop` iterator performing a tail-resumptive `Cleanup` effect.
#![oracle(pass)]
#![run(20)]
#![auto(lang::seq)]

use lang::drop::Drop;
use lang::ghost_num::{Int, Nat};
use lang::int::{u8, u64, usize};
use lang::iter::Iterator;
use lang::option::Option;
use lang::seq::Seq;
use std::iter::{RefIteratorExt, seq_range_u64};

/// Effect performed when a `TrackedRange` iterator is dropped by value (`TrackedRange::Drop`).
pub effect Cleanup {
    fn on_drop(remaining_count: usize);
}

/// Trait dispatched through a single `#[dict]` polymorphic dictionary-passing function body.
pub trait Scorer {
    fn score(&self) -> (s: u64)
        ensures s <= 100u64;
}

/// First concrete `Scorer`: returns its low 4 bits (`0..=15`).
pub struct Flat(pub u64);

impl Scorer for Flat {
    open fn score(&self) -> (s: u64)
        ensures s <= 15u64
    {
        self.0 & 15u64
    }
}

/// Second concrete `Scorer`: sums two 4-bit fields (`0..=30`).
pub struct Bonus {
    pub base: u64,
    pub extra: u64,
}

impl Scorer for Bonus {
    open fn score(&self) -> (s: u64)
        ensures s <= 30u64
    {
        (self.base & 15u64) + (self.extra & 15u64)
    }
}

/// `#[dict]` polymorphic scorer accumulator: compiled once as dictionary-passing (`CallInd`).
#[dict]
pub fn sum_scores<S: Scorer>(items: &[S]) -> (total: u64)
    requires items.len() <= 16usize
    ensures total <= 1600u64
{
    let mut acc: u64 = 0u64;
    for i in 0usize..items.len()
        invariant (acc as Int) <= (i as Int) * 100
    {
        acc += items[i].score();
    }
    acc
}

/// Bounded `u64` range iterator whose `Drop::drop(self)` performs `Cleanup::on_drop`.
pub struct TrackedRange {
    start: u64,
    cur: u64,
    end: u64,
} invariant {
    self.start <= self.cur && self.cur <= self.end && self.end <= 100u64
}

impl TrackedRange {
    /// Constructs a `TrackedRange` yielding `[start, end)`.
    pub fn new(start: u64, end: u64) -> (it: TrackedRange)
        requires start <= end && end <= 100u64
        ensures it.seen() == Seq::empty() && it.remaining() == seq_range_u64(start, end)
    {
        TrackedRange { start, cur: start, end }
    }
}

impl Iterator for TrackedRange {
    type Item = u64;

    ghost fn seen(&self) -> Seq<u64> {
        seq_range_u64(self.start, self.cur)
    }

    ghost fn remaining(&self) -> Seq<u64> {
        seq_range_u64(self.cur, self.end)
    }

    fn next(&mut self) -> (r: Option<u64>)
        ensures match r {
            Option::Some(x) => old(self).remaining().len() > 0 && x == old(self).remaining()[0]
                && self.seen() == old(self).seen().push(x) && self.remaining() == old(self).remaining()[1..],
            Option::None => old(self).remaining().len() == 0 && self.seen() == old(self).seen()
                && self.remaining() == Seq::empty(),
        }
    {
        if self.cur == self.end {
            Option::None
        } else {
            let v: u64 = self.cur;
            self.cur += 1u64;
            Option::Some(v)
        }
    }
}

impl Drop for TrackedRange {
    effect E = Cleanup;

    fn drop(self) with Cleanup {
        Cleanup::on_drop(usize::narrow(self.end - self.cur));
    }
}

/// `#[dict]` polymorphic iterator consumer carrying `with I::E + I::Drop`: consumes `it` by value
/// and propagates its drop row when `it` leaves scope.
#[dict]
pub fn sum_iter<I: Iterator<Item = u64>>(mut it: I) -> (total: u64) with I::E + I::Drop
    requires it.remaining().len() <= 16
    requires forall k: Nat { k < it.remaining().len() ==> it.remaining()[k] <= 100u64 }
    ensures total <= 1600u64
{
    let ghost orig = it.remaining();
    let ghost mut consumed: Nat = 0;
    let mut acc: u64 = 0u64;
    while let Option::Some(x) = it.next()
        invariant consumed <= orig.len()
        invariant it.remaining() == orig[consumed..]
        invariant (acc as Int) <= (consumed as Int) * 100
        decreases it.remaining().len()
    {
        acc += x;
        ghost consumed = consumed + 1;
    }
    acc
}

/// Exercises `#[dict]` calls across distinct concrete types and `with I::E + I::Drop` across both
/// effectful (`TrackedRange`) and trivial-drop (`SliceIter::copied`) iterators, returning `20u8`.
pub fn main() -> u8 {
    let flats: [Flat; 2usize] = [Flat(2u64), Flat(3u64)];
    let bonuses: [Bonus; 1usize] = [Bonus { base: 4u64, extra: 2u64 }];
    let s1: u64 = sum_scores(flats.as_slice());
    let s2: u64 = sum_scores(bonuses.as_slice());

    let mut drops: u64 = 0u64;
    let mut leftover: usize = 99usize;
    let s3: u64 = handle sum_iter(TrackedRange::new(1u64, 4u64)) with {
        Cleanup::on_drop(rem) => {
            if drops < 100u64 {
                drops += 1u64;
            }
            leftover = rem;
            resume
        }
    };

    let pure_vals: [u64; 2usize] = [1u64, 2u64];
    let s4: u64 = sum_iter(pure_vals.as_slice().iter().copied());

    // s1 = 5, s2 = 6, s3 = 1 + 2 + 3 = 6 (drops = 1, leftover = 0), s4 = 3 -> sum = 20.
    if s1 == 5u64 && s2 == 6u64 && s3 == 6u64 && s4 == 3u64 && drops == 1u64 && leftover == 0usize {
        u8::narrow(s1 + s2 + s3 + s4)
    } else {
        1u8
    }
}

/// Agreement theorem tying `main`'s proof model to `#![run(20)]`.
pub law main_returns_run()
    ensures main() == 20u8
    by eval([main::body, sum_scores::body, TrackedRange::new::body, sum_iter::body]);
