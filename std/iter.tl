//! Effect-polymorphic iterator adapters, double-ended and exact-size traits, and range iterators (`std/iter.tl`).
//!
//! Re-exports `lang::iter::{Iterator, IntoIter, forall_in, exists_in}` and provides
//! `DoubleEndedIterator`, `ExactSizeIterator`, `IteratorExt`, `RefIteratorExt`, the standard
//! adapters (`Copied`, `Enumerate`, `Zip`, `Map`, `Filter`, `Rev`, `Take`, `Skip`, `Chain`,
//! `Empty`, `Once`, `RepeatN`), consuming folds/searches (`fold`, `for_each`, `count`, `all`,
//! `any`, `find`, `position`), and `Range`/`RangeInclusive` iterators.
//! Every adapter composes `effect E` explicitly (`()` omitted
//! on pure impls), defines constructive `seen()`/`remaining()` ghost sequences, and carries
//! `I::Drop` whenever an iterator is consumed by value.

use lang::copy::Copy;
use lang::fnops::FnMut;
use lang::ghost_num::{Int, Nat};
use lang::int::{i32, i64, u32, u64, usize};
use lang::marker::Sized;
use lang::option::Option;
use lang::range::{Range, RangeInclusive};
use lang::seq::Seq;
use tactics_api::attrs::simp;

pub use lang::iter::{IntoIter, Iterator, exists_in, forall_in};

// ---- Pure ghost sequence helpers for adapter specifications -----------------------------------------

/// Dereferences every shared reference element in `s: Seq<&T>` into a sequence of `T` values.
pub open(pub) ghost fn seq_deref<T>(s: Seq<&T>) -> Seq<T>
    decreases s.len()
{
    if s.len() == 0 {
        Seq::empty()
    } else {
        Seq::cons(*s.index_at(0), seq_deref(s.subrange(1, s.len())))
    }
}

/// Pairs each element of `s` with consecutive `usize` indices starting at `start`.
pub open(pub) ghost fn seq_enumerate<T>(s: Seq<T>, start: usize) -> Seq<(usize, T)>
    requires (start as Nat) + s.len() <= (usize::MAX as Nat)
    decreases s.len()
{
    if s.len() == 0 {
        Seq::empty()
    } else {
        Seq::cons(
            (start, s.index_at(0)),
            seq_enumerate(s.subrange(1, s.len()), start.wrapping_add(1usize)),
        )
    }
}

/// Elementwise pairing of `a` and `b`, stopping at the shorter length `a.len().min(b.len())`.
pub open(pub) ghost fn seq_zip<A, B>(a: Seq<A>, b: Seq<B>) -> Seq<(A, B)>
    decreases a.len()
{
    if a.len() == 0 || b.len() == 0 {
        Seq::empty()
    } else {
        Seq::cons(
            (a.index_at(0), b.index_at(0)),
            seq_zip(a.subrange(1, a.len()), b.subrange(1, b.len())),
        )
    }
}

/// Reverses a ghost sequence `s: Seq<T>`.
pub open(pub) ghost fn seq_rev<T>(s: Seq<T>) -> Seq<T>
    decreases s.len()
{
    if s.len() == 0 {
        Seq::empty()
    } else {
        seq_rev(s.subrange(1, s.len())).push(s.index_at(0))
    }
}

/// Maps a pure ghost function `f` pointwise over `s: Seq<A>`.
pub open(pub) ghost fn seq_map<A, B>(s: Seq<A>, f: ghost fn(A) -> B) -> Seq<B>
    decreases s.len()
{
    if s.len() == 0 {
        Seq::empty()
    } else {
        Seq::cons(f(s.index_at(0)), seq_map(s.subrange(1, s.len()), f))
    }
}

/// Keeps elements of `s` satisfying pure ghost predicate `p`, preserving order.
pub open(pub) ghost fn seq_filter<T>(s: Seq<T>, p: ghost fn(T) -> bool) -> Seq<T>
    decreases s.len()
{
    if s.len() == 0 {
        Seq::empty()
    } else {
        let head = s.index_at(0);
        let tail = seq_filter(s.subrange(1, s.len()), p);
        if p(head) { Seq::cons(head, tail) } else { tail }
    }
}

/// Half-open ascending `usize` sequence `[start, end)`.
pub open(pub) ghost fn seq_range_usize(start: usize, end: usize) -> Seq<usize>
    decreases if start < end { (end - start) as Nat } else { 0 }
{
    if start >= end {
        Seq::empty()
    } else {
        Seq::cons(start, seq_range_usize(start.wrapping_add(1usize), end))
    }
}

/// Half-open ascending `u64` sequence `[start, end)`.
pub open(pub) ghost fn seq_range_u64(start: u64, end: u64) -> Seq<u64>
    decreases if start < end { (end - start) as Nat } else { 0 }
{
    if start >= end {
        Seq::empty()
    } else {
        Seq::cons(start, seq_range_u64(start.wrapping_add(1u64), end))
    }
}

/// Half-open ascending `u32` sequence `[start, end)`.
pub open(pub) ghost fn seq_range_u32(start: u32, end: u32) -> Seq<u32>
    decreases if start < end { (end - start) as Nat } else { 0 }
{
    if start >= end {
        Seq::empty()
    } else {
        Seq::cons(start, seq_range_u32(start.wrapping_add(1u32), end))
    }
}

/// Half-open ascending `i64` sequence `[start, end)`.
pub open(pub) ghost fn seq_range_i64(start: i64, end: i64) -> Seq<i64>
    decreases if start < end { (end as Int) - (start as Int) } else { 0 }
{
    if start >= end {
        Seq::empty()
    } else {
        Seq::cons(start, seq_range_i64(start.wrapping_add(1i64), end))
    }
}

/// Half-open ascending `i32` sequence `[start, end)`.
pub open(pub) ghost fn seq_range_i32(start: i32, end: i32) -> Seq<i32>
    decreases if start < end { (end as Int) - (start as Int) } else { 0 }
{
    if start >= end {
        Seq::empty()
    } else {
        Seq::cons(start, seq_range_i32(start.wrapping_add(1i32), end))
    }
}

/// Closed ascending `usize` sequence `[start, end]` when `!exhausted`, else empty.
pub open(pub) ghost fn seq_range_inclusive_usize(start: usize, end: usize, exhausted: bool) -> Seq<usize> {
    if exhausted || start > end {
        Seq::empty()
    } else {
        seq_range_usize(start, end).push(end)
    }
}

/// Closed ascending `u64` sequence `[start, end]` when `!exhausted`, else empty.
pub open(pub) ghost fn seq_range_inclusive_u64(start: u64, end: u64, exhausted: bool) -> Seq<u64> {
    if exhausted || start > end {
        Seq::empty()
    } else {
        seq_range_u64(start, end).push(end)
    }
}

// ---- DoubleEndedIterator and ExactSizeIterator traits -----------------------------------------------

/// Iterator able to yield elements from the back as well as the front.
pub trait DoubleEndedIterator: Iterator {
    /// Removes and returns an element from the end of `self.remaining()`, or `None` when empty.
    fn next_back(&mut self) -> (r: Option<Self::Item>) with Self::E
        ensures match r {
            Option::Some(x) => old(self).remaining().len() > 0
                && x == old(self).remaining().index_at(old(self).remaining().len() - 1)
                && self.seen() == old(self).seen()
                && self.remaining() == old(self).remaining().subrange(0, old(self).remaining().len() - 1),
            Option::None => old(self).remaining().len() == 0
                && self.seen() == old(self).seen()
                && self.remaining() == Seq::empty(),
        };

    /// Wraps `self` in a reversed iterator yielding elements from back to front.
    fn rev(self) -> (it: Rev<Self>) where Self: Sized
        ensures it.seen() == Seq::empty() && it.remaining() == seq_rev(self.remaining())
    {
        Rev::new(self)
    }
}

/// Iterator that knows its exact remaining length in O(1).
pub trait ExactSizeIterator: Iterator {
    /// Exact number of elements still remaining in `self`.
    fn len(&self) -> (n: usize)
        ensures (n as Nat) == self.remaining().len();

    /// Returns `true` iff `self` has no remaining elements.
    open(pub) fn is_empty(&self) -> (empty: bool)
        ensures empty <==> (self.remaining().len() == 0)
    {
        self.len() == 0usize
    }
}

// ---- Range iterators (`Range<T>` and `RangeInclusive<T>`) -------------------------------------------

impl Iterator for Range<usize> {
    type Item = usize;

    open(pub) ghost fn seen(&self) -> Seq<usize> {
        seq_range_usize(0usize, self.start)
    }

    open(pub) ghost fn remaining(&self) -> Seq<usize> {
        seq_range_usize(self.start, self.end)
    }

    fn next(&mut self) -> (r: Option<usize>) {
        if self.start < self.end {
            let x = self.start;
            self.start += 1usize;
            Option::Some(x)
        } else {
            Option::None
        }
    }
}

impl DoubleEndedIterator for Range<usize> {
    fn next_back(&mut self) -> (r: Option<usize>) {
        if self.start < self.end {
            self.end -= 1usize;
            Option::Some(self.end)
        } else {
            Option::None
        }
    }
}

impl ExactSizeIterator for Range<usize> {
    open(pub) fn len(&self) -> (n: usize) {
        if self.start < self.end { self.end - self.start } else { 0usize }
    }
}

impl Iterator for Range<u64> {
    type Item = u64;

    open(pub) ghost fn seen(&self) -> Seq<u64> {
        seq_range_u64(0u64, self.start)
    }

    open(pub) ghost fn remaining(&self) -> Seq<u64> {
        seq_range_u64(self.start, self.end)
    }

    fn next(&mut self) -> (r: Option<u64>) {
        if self.start < self.end {
            let x = self.start;
            self.start += 1u64;
            Option::Some(x)
        } else {
            Option::None
        }
    }
}

impl DoubleEndedIterator for Range<u64> {
    fn next_back(&mut self) -> (r: Option<u64>) {
        if self.start < self.end {
            self.end -= 1u64;
            Option::Some(self.end)
        } else {
            Option::None
        }
    }
}

impl ExactSizeIterator for Range<u64> {
    open(pub) fn len(&self) -> (n: usize) {
        if self.start < self.end { (self.end - self.start) as usize } else { 0usize }
    }
}

impl Iterator for Range<u32> {
    type Item = u32;

    open(pub) ghost fn seen(&self) -> Seq<u32> {
        seq_range_u32(0u32, self.start)
    }

    open(pub) ghost fn remaining(&self) -> Seq<u32> {
        seq_range_u32(self.start, self.end)
    }

    fn next(&mut self) -> (r: Option<u32>) {
        if self.start < self.end {
            let x = self.start;
            self.start += 1u32;
            Option::Some(x)
        } else {
            Option::None
        }
    }
}

impl DoubleEndedIterator for Range<u32> {
    fn next_back(&mut self) -> (r: Option<u32>) {
        if self.start < self.end {
            self.end -= 1u32;
            Option::Some(self.end)
        } else {
            Option::None
        }
    }
}

impl ExactSizeIterator for Range<u32> {
    open(pub) fn len(&self) -> (n: usize) {
        if self.start < self.end { (self.end - self.start) as usize } else { 0usize }
    }
}

impl Iterator for Range<i64> {
    type Item = i64;

    open(pub) ghost fn seen(&self) -> Seq<i64> {
        seq_range_i64(i64::MIN, self.start)
    }

    open(pub) ghost fn remaining(&self) -> Seq<i64> {
        seq_range_i64(self.start, self.end)
    }

    fn next(&mut self) -> (r: Option<i64>) {
        if self.start < self.end {
            let x = self.start;
            self.start += 1i64;
            Option::Some(x)
        } else {
            Option::None
        }
    }
}

impl DoubleEndedIterator for Range<i64> {
    fn next_back(&mut self) -> (r: Option<i64>) {
        if self.start < self.end {
            self.end -= 1i64;
            Option::Some(self.end)
        } else {
            Option::None
        }
    }
}

impl Iterator for Range<i32> {
    type Item = i32;

    open(pub) ghost fn seen(&self) -> Seq<i32> {
        seq_range_i32(i32::MIN, self.start)
    }

    open(pub) ghost fn remaining(&self) -> Seq<i32> {
        seq_range_i32(self.start, self.end)
    }

    fn next(&mut self) -> (r: Option<i32>) {
        if self.start < self.end {
            let x = self.start;
            self.start += 1i32;
            Option::Some(x)
        } else {
            Option::None
        }
    }
}

impl DoubleEndedIterator for Range<i32> {
    fn next_back(&mut self) -> (r: Option<i32>) {
        if self.start < self.end {
            self.end -= 1i32;
            Option::Some(self.end)
        } else {
            Option::None
        }
    }
}

impl Iterator for RangeInclusive<usize> {
    type Item = usize;

    open(pub) ghost fn seen(&self) -> Seq<usize> {
        if self.is_exhausted() {
            seq_range_usize(0usize, *self.end()).push(*self.end())
        } else {
            seq_range_usize(0usize, *self.start())
        }
    }

    open(pub) ghost fn remaining(&self) -> Seq<usize> {
        seq_range_inclusive_usize(*self.start(), *self.end(), self.is_exhausted())
    }

    fn next(&mut self) -> (r: Option<usize>) {
        if self.is_exhausted() {
            return Option::None;
        }
        let s = *self.start();
        let e = *self.end();
        if s > e {
            Option::None
        } else if s < e {
            *self = RangeInclusive::new(s + 1usize, e);
            Option::Some(s)
        } else {
            if e < usize::MAX {
                *self = RangeInclusive::new(e + 1usize, e);
            } else {
                *self = RangeInclusive::new(1usize, 0usize);
            }
            Option::Some(s)
        }
    }
}

impl DoubleEndedIterator for RangeInclusive<usize> {
    fn next_back(&mut self) -> (r: Option<usize>) {
        if self.is_exhausted() {
            return Option::None;
        }
        let s = *self.start();
        let e = *self.end();
        if s > e {
            Option::None
        } else if s < e {
            *self = RangeInclusive::new(s, e - 1usize);
            Option::Some(e)
        } else {
            if e > 0usize {
                *self = RangeInclusive::new(s, e - 1usize);
            } else {
                *self = RangeInclusive::new(1usize, 0usize);
            }
            Option::Some(e)
        }
    }
}

impl Iterator for RangeInclusive<u64> {
    type Item = u64;

    open(pub) ghost fn seen(&self) -> Seq<u64> {
        if self.is_exhausted() {
            seq_range_u64(0u64, *self.end()).push(*self.end())
        } else {
            seq_range_u64(0u64, *self.start())
        }
    }

    open(pub) ghost fn remaining(&self) -> Seq<u64> {
        seq_range_inclusive_u64(*self.start(), *self.end(), self.is_exhausted())
    }

    fn next(&mut self) -> (r: Option<u64>) {
        if self.is_exhausted() {
            return Option::None;
        }
        let s = *self.start();
        let e = *self.end();
        if s > e {
            Option::None
        } else if s < e {
            *self = RangeInclusive::new(s + 1u64, e);
            Option::Some(s)
        } else {
            if e < u64::MAX {
                *self = RangeInclusive::new(e + 1u64, e);
            } else {
                *self = RangeInclusive::new(1u64, 0u64);
            }
            Option::Some(s)
        }
    }
}

impl DoubleEndedIterator for RangeInclusive<u64> {
    fn next_back(&mut self) -> (r: Option<u64>) {
        if self.is_exhausted() {
            return Option::None;
        }
        let s = *self.start();
        let e = *self.end();
        if s > e {
            Option::None
        } else if s < e {
            *self = RangeInclusive::new(s, e - 1u64);
            Option::Some(e)
        } else {
            if e > 0u64 {
                *self = RangeInclusive::new(s, e - 1u64);
            } else {
                *self = RangeInclusive::new(1u64, 0u64);
            }
            Option::Some(e)
        }
    }
}

// ---- Adapters: Copied, Enumerate, Zip, Map, Filter, Rev, Take, Skip, Chain --------------------------

/// Iterator adapter that copies each yielded `&T` element.
pub struct Copied<I> {
    inner: I,
}

impl<I> Copied<I> {
    /// Borrows the underlying iterator `inner`.
    pub open fn as_inner(&self) -> &I {
        &self.inner
    }

    /// Wraps `inner` to copy yielded references by value.
    pub fn new(inner: I) -> (it: Copied<I>)
        ensures *it.as_inner() == inner
    {
        Copied { inner }
    }

    /// Consumes the adapter and returns the underlying iterator `inner`.
    pub fn into_inner(self) -> (inner: I)
        ensures inner == *self.as_inner()
    {
        self.inner
    }
}

impl<T: Copy, I: Iterator<Item = &T>> Iterator for Copied<I> {
    type Item = T;
    effect E = I::E;

    ghost fn seen(&self) -> Seq<T> {
        seq_deref(self.inner.seen())
    }

    ghost fn remaining(&self) -> Seq<T> {
        seq_deref(self.inner.remaining())
    }

    fn next(&mut self) -> (r: Option<T>) with I::E {
        match self.inner.next() {
            Option::Some(x) => Option::Some(x.copy()),
            Option::None => Option::None,
        }
    }
}

impl<T: Copy, I: DoubleEndedIterator<Item = &T>> DoubleEndedIterator for Copied<I> {
    fn next_back(&mut self) -> (r: Option<T>) with I::E {
        match self.inner.next_back() {
            Option::Some(x) => Option::Some(x.copy()),
            Option::None => Option::None,
        }
    }
}

impl<T: Copy, I: ExactSizeIterator<Item = &T>> ExactSizeIterator for Copied<I> {
    fn len(&self) -> (n: usize) {
        self.inner.len()
    }
}

/// Iterator adapter yielding `(index, item)` pairs starting from `0usize`.
pub struct Enumerate<I: Iterator> {
    inner: I,
    count: usize,
    ghost history: Seq<(usize, I::Item)>,
} invariant {
    (self.count as Nat) + self.inner.remaining().len() <= (usize::MAX as Nat)
}

impl<I: Iterator> Enumerate<I> {
    /// Borrows the underlying iterator.
    pub open fn as_inner(&self) -> &I {
        &self.inner
    }

    /// Wraps `inner` with an index counter starting at `0usize`.
    pub fn new(inner: I) -> (it: Enumerate<I>)
        requires inner.remaining().len() <= (usize::MAX as Nat)
        ensures it.seen() == Seq::empty() && it.remaining() == seq_enumerate(inner.remaining(), 0usize)
    {
        Enumerate { inner, count: 0usize, ghost history: Seq::empty() }
    }

    /// Consumes the adapter and returns the underlying iterator `inner`.
    pub fn into_inner(self) -> (inner: I)
        ensures inner == *self.as_inner()
    {
        self.inner
    }
}

impl<I: Iterator> Iterator for Enumerate<I> {
    type Item = (usize, I::Item);
    effect E = I::E;

    ghost fn seen(&self) -> Seq<(usize, I::Item)> {
        self.history
    }

    ghost fn remaining(&self) -> Seq<(usize, I::Item)> {
        seq_enumerate(self.inner.remaining(), self.count)
    }

    fn next(&mut self) -> (r: Option<(usize, I::Item)>) with I::E {
        match self.inner.next() {
            Option::Some(x) => {
                let idx = self.count;
                self.count += 1usize;
                ghost self.history = self.history.push((idx, x));
                Option::Some((idx, x))
            }
            Option::None => Option::None,
        }
    }
}

impl<I: ExactSizeIterator> ExactSizeIterator for Enumerate<I> {
    fn len(&self) -> (n: usize) {
        self.inner.len()
    }
}

/// Iterator adapter stepping two iterators in lockstep, composing `A::E + B::E`.
pub struct Zip<A: Iterator, B: Iterator> {
    a: A,
    b: B,
    ghost history: Seq<(A::Item, B::Item)>,
}

impl<A: Iterator, B: Iterator> Zip<A, B> {
    /// Zips `a` and `b` pairwise until either iterator returns `None`.
    pub fn new(a: A, b: B) -> (it: Zip<A, B>)
        ensures it.seen() == Seq::empty() && it.remaining() == seq_zip(a.remaining(), b.remaining())
    {
        Zip { a, b, ghost history: Seq::empty() }
    }
}

impl<A: Iterator, B: Iterator> Iterator for Zip<A, B> {
    type Item = (A::Item, B::Item);
    effect E = A::E + B::E + A::Item::Drop;

    ghost fn seen(&self) -> Seq<(A::Item, B::Item)> {
        self.history
    }

    ghost fn remaining(&self) -> Seq<(A::Item, B::Item)> {
        seq_zip(self.a.remaining(), self.b.remaining())
    }

    fn next(&mut self) -> (r: Option<(A::Item, B::Item)>) with A::E + B::E + A::Item::Drop {
        match self.a.next() {
            Option::None => Option::None,
            Option::Some(x) => match self.b.next() {
                Option::None => Option::None,
                Option::Some(y) => {
                    ghost self.history = self.history.push((x, y));
                    Option::Some((x, y))
                }
            },
        }
    }
}

impl<A: ExactSizeIterator, B: ExactSizeIterator> ExactSizeIterator for Zip<A, B> {
    fn len(&self) -> (n: usize) {
        let la = self.a.len();
        let lb = self.b.len();
        if la <= lb { la } else { lb }
    }
}

/// Pure ghost functional projection of a by-value callable's output model (used by `Map::new`).
#[kernel("Fn.model")]
pub ghost fn fn_model<A, B, F>(f: F) -> ghost fn(A) -> B;

/// Pure ghost functional projection of a by-reference predicate's output model (used by `Filter::new`).
#[kernel("Fn.modelRef")]
pub ghost fn fn_model_ref<A, B, F>(f: F) -> ghost fn(A) -> B;

/// Iterator adapter applying `f` to every element of `inner`, composing `I::E + E2`.
pub struct Map<I: Iterator, B, F> {
    inner: I,
    f: F,
    ghost history: Seq<B>,
    ghost spec: ghost fn(I::Item) -> B,
}

impl<I: Iterator, B, effect E2, F: FnMut(I::Item) -> B with E2> Map<I, B, F> {
    /// Wraps `inner` with mapper `f`, assuming `f.requires` holds for all remaining elements.
    pub fn new(inner: I, f: F) -> (it: Map<I, B, F>)
        requires forall k: Nat { k < inner.remaining().len() ==> f.requires(inner.remaining().index_at(k)) }
        ensures it.seen() == Seq::empty() && it.remaining().len() == inner.remaining().len()
    {
        let ghost spec = fn_model::<I::Item, B, F>(f);
        Map { inner, f, ghost history: Seq::empty(), ghost spec }
    }

    /// Wraps `inner` with pure-model mapper `f` agreeing with `spec`, yielding `remaining() == seq_map(..)`.
    pub fn with_spec(inner: I, f: F, ghost spec: ghost fn(I::Item) -> B) -> (it: Map<I, B, F>)
        requires forall k: Nat { k < inner.remaining().len() ==> f.requires(inner.remaining().index_at(k)) }
        requires forall x: I::Item, y: B { f.ensures(x, y) ==> y == spec(x) }
        ensures it.seen() == Seq::empty() && it.remaining() == seq_map(inner.remaining(), spec)
    {
        Map { inner, f, ghost history: Seq::empty(), ghost spec }
    }
}

impl<I: Iterator, B, effect E2, F: FnMut(I::Item) -> B with E2> Iterator for Map<I, B, F> {
    type Item = B;
    effect E = I::E + E2;

    ghost fn seen(&self) -> Seq<B> {
        self.history
    }

    ghost fn remaining(&self) -> Seq<B> {
        seq_map(self.inner.remaining(), self.spec)
    }

    fn next(&mut self) -> (r: Option<B>) with I::E + E2 {
        match self.inner.next() {
            Option::Some(x) => {
                let y = (self.f)(x);
                ghost self.history = self.history.push(y);
                Option::Some(y)
            }
            Option::None => Option::None,
        }
    }
}

/// Iterator adapter yielding only elements of `inner` satisfying `pred`, composing `I::E + E2`.
pub struct Filter<I: Iterator, P> {
    inner: I,
    pred: P,
    ghost history: Seq<I::Item>,
    ghost spec: ghost fn(I::Item) -> bool,
}

impl<I: Iterator, effect E2, P: FnMut(&I::Item) -> bool with E2> Filter<I, P> {
    /// Wraps `inner` with filter predicate `pred`.
    pub fn new(inner: I, pred: P) -> (it: Filter<I, P>)
        requires forall k: Nat { k < inner.remaining().len() ==> pred.requires(&inner.remaining().index_at(k)) }
        ensures it.seen() == Seq::empty() && it.remaining().len() <= inner.remaining().len()
    {
        let ghost spec = fn_model_ref::<I::Item, bool, P>(pred);
        Filter { inner, pred, ghost history: Seq::empty(), ghost spec }
    }

    /// Wraps `inner` with pure-model predicate `pred` agreeing with `spec`, yielding `remaining() == seq_filter(..)`.
    pub fn with_spec(inner: I, pred: P, ghost spec: ghost fn(I::Item) -> bool) -> (it: Filter<I, P>)
        requires forall k: Nat { k < inner.remaining().len() ==> pred.requires(&inner.remaining().index_at(k)) }
        requires forall x: I::Item, b: bool { pred.ensures(&x, b) ==> b == spec(x) }
        ensures it.seen() == Seq::empty() && it.remaining() == seq_filter(inner.remaining(), spec)
    {
        Filter { inner, pred, ghost history: Seq::empty(), ghost spec }
    }
}

impl<I: Iterator, effect E2, P: FnMut(&I::Item) -> bool with E2> Iterator for Filter<I, P> {
    type Item = I::Item;
    effect E = I::E + E2 + I::Item::Drop;

    ghost fn seen(&self) -> Seq<I::Item> {
        self.history
    }

    ghost fn remaining(&self) -> Seq<I::Item> {
        seq_filter(self.inner.remaining(), self.spec)
    }

    fn next(&mut self) -> (r: Option<I::Item>) with I::E + E2 + I::Item::Drop {
        while let Option::Some(x) = self.inner.next()
            invariant self.history == old(self).history
            decreases self.inner.remaining().len()
        {
            if (self.pred)(&x) {
                ghost self.history = self.history.push(x);
                return Option::Some(x);
            }
        }
        Option::None
    }
}

/// Reversed iterator over any `I: DoubleEndedIterator`, composing `I::E`.
pub struct Rev<I: DoubleEndedIterator> {
    inner: I,
    ghost history: Seq<I::Item>,
}

impl<I: DoubleEndedIterator> Rev<I> {
    /// Borrows the underlying double-ended iterator.
    pub open fn as_inner(&self) -> &I {
        &self.inner
    }

    /// Reverses `inner` so `next()` steps from the back of `inner.remaining()`.
    pub fn new(inner: I) -> (it: Rev<I>)
        ensures it.seen() == Seq::empty() && it.remaining() == seq_rev(inner.remaining())
    {
        Rev { inner, ghost history: Seq::empty() }
    }

    /// Consumes the reversed adapter and returns `inner`.
    pub fn into_inner(self) -> (inner: I)
        ensures inner == *self.as_inner()
    {
        self.inner
    }
}

impl<I: DoubleEndedIterator> Iterator for Rev<I> {
    type Item = I::Item;
    effect E = I::E;

    ghost fn seen(&self) -> Seq<I::Item> {
        self.history
    }

    ghost fn remaining(&self) -> Seq<I::Item> {
        seq_rev(self.inner.remaining())
    }

    fn next(&mut self) -> (r: Option<I::Item>) with I::E {
        match self.inner.next_back() {
            Option::Some(x) => {
                ghost self.history = self.history.push(x);
                Option::Some(x)
            }
            Option::None => Option::None,
        }
    }
}

impl<I: DoubleEndedIterator> DoubleEndedIterator for Rev<I> {
    fn next_back(&mut self) -> (r: Option<I::Item>) with I::E {
        self.inner.next()
    }
}

impl<I: DoubleEndedIterator + ExactSizeIterator> ExactSizeIterator for Rev<I> {
    fn len(&self) -> (n: usize) {
        self.inner.len()
    }
}

/// Iterator adapter yielding at most the first `n` elements of `inner`.
pub struct Take<I: Iterator> {
    inner: I,
    n: usize,
    ghost history: Seq<I::Item>,
}

impl<I: Iterator> Take<I> {
    /// Yields at most `n` elements from `inner`.
    pub fn new(inner: I, n: usize) -> (it: Take<I>)
        ensures it.seen() == Seq::empty()
        ensures it.remaining() == inner.remaining().subrange(0, (n as Nat).min(inner.remaining().len()))
    {
        Take { inner, n, ghost history: Seq::empty() }
    }
}

impl<I: Iterator> Iterator for Take<I> {
    type Item = I::Item;
    effect E = I::E;

    ghost fn seen(&self) -> Seq<I::Item> {
        self.history
    }

    ghost fn remaining(&self) -> Seq<I::Item> {
        self.inner.remaining().subrange(0, (self.n as Nat).min(self.inner.remaining().len()))
    }

    fn next(&mut self) -> (r: Option<I::Item>) with I::E {
        if self.n == 0usize {
            return Option::None;
        }
        match self.inner.next() {
            Option::Some(x) => {
                self.n -= 1usize;
                ghost self.history = self.history.push(x);
                Option::Some(x)
            }
            Option::None => Option::None,
        }
    }
}

/// Iterator adapter discarding the first `n` elements of `inner` before yielding the rest.
pub struct Skip<I: Iterator> {
    inner: I,
    n: usize,
    ghost history: Seq<I::Item>,
}

impl<I: Iterator> Skip<I> {
    /// Skips the first `n` elements of `inner`.
    pub fn new(inner: I, n: usize) -> (it: Skip<I>)
        ensures it.seen() == Seq::empty()
        ensures it.remaining() == inner.remaining().subrange((n as Nat).min(inner.remaining().len()), inner.remaining().len())
    {
        Skip { inner, n, ghost history: Seq::empty() }
    }
}

impl<I: Iterator> Iterator for Skip<I> {
    type Item = I::Item;
    effect E = I::E + I::Item::Drop;

    ghost fn seen(&self) -> Seq<I::Item> {
        self.history
    }

    ghost fn remaining(&self) -> Seq<I::Item> {
        self.inner.remaining().subrange((self.n as Nat).min(self.inner.remaining().len()), self.inner.remaining().len())
    }

    fn next(&mut self) -> (r: Option<I::Item>) with I::E + I::Item::Drop {
        while self.n > 0usize
            invariant self.remaining() == old(self).remaining()
            invariant self.history == old(self).history
            decreases self.n
        {
            match self.inner.next() {
                Option::Some(_) => self.n -= 1usize,
                Option::None => {
                    self.n = 0usize;
                    return Option::None;
                }
            }
        }
        match self.inner.next() {
            Option::Some(x) => {
                ghost self.history = self.history.push(x);
                Option::Some(x)
            }
            Option::None => Option::None,
        }
    }
}

/// Iterator adapter concatenating all elements of `a` followed by all elements of `b`.
pub struct Chain<A: Iterator, B: Iterator<Item = A::Item>> {
    a: Option<A>,
    b: B,
    ghost history: Seq<A::Item>,
}

impl<A: Iterator, B: Iterator<Item = A::Item>> Chain<A, B> {
    /// Chains `a` followed by `b`.
    pub fn new(a: A, b: B) -> (it: Chain<A, B>)
        ensures it.seen() == Seq::empty() && it.remaining() == a.remaining() ++ b.remaining()
    {
        Chain { a: Option::Some(a), b, ghost history: Seq::empty() }
    }
}

impl<A: Iterator, B: Iterator<Item = A::Item>> Iterator for Chain<A, B> {
    type Item = A::Item;
    effect E = A::E + B::E + A::Drop;

    ghost fn seen(&self) -> Seq<A::Item> {
        self.history
    }

    ghost fn remaining(&self) -> Seq<A::Item> {
        match self.a {
            Option::Some(a) => a.remaining() ++ self.b.remaining(),
            Option::None => self.b.remaining(),
        }
    }

    fn next(&mut self) -> (r: Option<A::Item>) with A::E + B::E + A::Drop {
        if let Option::Some(mut a) = self.a.take() {
            match a.next() {
                Option::Some(x) => {
                    self.a = Option::Some(a);
                    ghost self.history = self.history.push(x);
                    return Option::Some(x);
                }
                Option::None => {}
            }
        }
        match self.b.next() {
            Option::Some(x) => {
                ghost self.history = self.history.push(x);
                Option::Some(x)
            }
            Option::None => Option::None,
        }
    }
}

// ---- Source iterators: Empty, Once, RepeatN ---------------------------------------------------------

/// Pure iterator yielding zero elements.
pub struct Empty<T> {
    ghost marker: Seq<T>,
}

/// Constructs a pure empty iterator yielding no elements.
pub fn empty<T>() -> (it: Empty<T>)
    ensures it.seen() == Seq::empty() && it.remaining() == Seq::empty()
{
    Empty { ghost marker: Seq::empty() }
}

impl<T> Iterator for Empty<T> {
    type Item = T;

    open(pub) ghost fn seen(&self) -> Seq<T> { Seq::empty() }
    open(pub) ghost fn remaining(&self) -> Seq<T> { Seq::empty() }
    fn next(&mut self) -> (r: Option<T>) { Option::None }
}

impl<T> DoubleEndedIterator for Empty<T> {
    fn next_back(&mut self) -> (r: Option<T>) { Option::None }
}

impl<T> ExactSizeIterator for Empty<T> {
    open(pub) fn len(&self) -> (n: usize) { 0usize }
}

/// Pure iterator yielding a single element `v` once.
pub struct Once<T> {
    inner: Option<T>,
    ghost history: Seq<T>,
}

/// Constructs a pure iterator yielding `value` exactly once.
pub fn once<T>(value: T) -> (it: Once<T>)
    ensures it.seen() == Seq::empty() && it.remaining() == Seq::singleton(value)
{
    Once { inner: Option::Some(value), ghost history: Seq::empty() }
}

impl<T> Iterator for Once<T> {
    type Item = T;

    ghost fn seen(&self) -> Seq<T> { self.history }

    ghost fn remaining(&self) -> Seq<T> {
        match self.inner {
            Option::Some(x) => Seq::singleton(x),
            Option::None => Seq::empty(),
        }
    }

    fn next(&mut self) -> (r: Option<T>) {
        let taken = self.inner.take();
        ghost if let Option::Some(x) = taken {
            self.history = self.history.push(x);
        }
        taken
    }
}

impl<T> DoubleEndedIterator for Once<T> {
    fn next_back(&mut self) -> (r: Option<T>) {
        self.inner.take()
    }
}

impl<T> ExactSizeIterator for Once<T> {
    fn len(&self) -> (n: usize) {
        if self.inner.is_some() { 1usize } else { 0usize }
    }
}

/// Pure finite iterator yielding `count` copies of `elem: T` (`T: Copy`).
pub struct RepeatN<T: Copy> {
    elem: T,
    rem: usize,
    ghost yielded: Nat,
}

/// Constructs a pure iterator yielding `count` copies of `elem`.
pub fn repeat_n<T: Copy>(elem: T, count: usize) -> (it: RepeatN<T>)
    ensures it.seen() == Seq::empty() && it.remaining() == Seq::filled(count as Nat, elem)
{
    RepeatN { elem, rem: count, ghost yielded: 0 }
}

impl<T: Copy> Iterator for RepeatN<T> {
    type Item = T;

    ghost fn seen(&self) -> Seq<T> { Seq::filled(self.yielded, self.elem) }
    ghost fn remaining(&self) -> Seq<T> { Seq::filled(self.rem as Nat, self.elem) }

    fn next(&mut self) -> (r: Option<T>) {
        if self.rem == 0usize {
            Option::None
        } else {
            self.rem -= 1usize;
            ghost self.yielded += 1;
            Option::Some(self.elem.copy())
        }
    }
}

impl<T: Copy> DoubleEndedIterator for RepeatN<T> {
    fn next_back(&mut self) -> (r: Option<T>) {
        if self.rem == 0usize {
            Option::None
        } else {
            self.rem -= 1usize;
            Option::Some(self.elem.copy())
        }
    }
}

impl<T: Copy> ExactSizeIterator for RepeatN<T> {
    open fn len(&self) -> (n: usize) {
        self.rem
    }
}

// ---- Extension traits (`IteratorExt` and `RefIteratorExt`) ------------------------------------------

/// Extension adapter for iterators yielding shared references `&T` (`T: Copy`): `.copied()`.
pub trait RefIteratorExt<T: Copy>: Iterator<Item = &T> + Sized {
    /// Adapts `self` to copy every yielded `&T` by value.
    fn copied(self) -> (it: Copied<Self>)
        ensures it.seen() == seq_deref(self.seen()) && it.remaining() == seq_deref(self.remaining());
}

impl<T: Copy, I: Iterator<Item = &T>> RefIteratorExt<T> for I {
    fn copied(self) -> (it: Copied<I>) {
        Copied::new(self)
    }
}

/// Combinator and consumer methods available on every `Iterator`.
pub trait IteratorExt: Iterator + Sized {
    /// Yields `(index, item)` pairs starting from `0usize`.
    fn enumerate(self) -> (it: Enumerate<Self>)
        requires self.remaining().len() <= (usize::MAX as Nat)
        ensures it.seen() == Seq::empty() && it.remaining() == seq_enumerate(self.remaining(), 0usize);

    /// Zips `self` with `other` element by element.
    fn zip<U: IntoIter>(self, other: U) -> (it: Zip<Self, U::IntoIter>) with U::E + Self::Drop
        ensures it.seen() == Seq::empty() && it.remaining() == seq_zip(self.remaining(), other.items());

    /// Maps each element through `f`, composing `Self::E + E2`.
    fn map<B, effect E2, F: FnMut(Self::Item) -> B with E2>(self, f: F) -> (it: Map<Self, B, F>)
        requires forall k: Nat { k < self.remaining().len() ==> f.requires(self.remaining().index_at(k)) }
        ensures it.seen() == Seq::empty() && it.remaining().len() == self.remaining().len();

    /// Keeps only elements satisfying `pred`, composing `Self::E + E2`.
    fn filter<effect E2, P: FnMut(&Self::Item) -> bool with E2>(self, pred: P) -> (it: Filter<Self, P>)
        requires forall k: Nat { k < self.remaining().len() ==> pred.requires(&self.remaining().index_at(k)) }
        ensures it.seen() == Seq::empty() && it.remaining().len() <= self.remaining().len();

    /// Yields at most the first `n` elements.
    fn take(self, n: usize) -> (it: Take<Self>)
        ensures it.seen() == Seq::empty()
        ensures it.remaining() == self.remaining().subrange(0, (n as Nat).min(self.remaining().len()));

    /// Skips the first `n` elements.
    fn skip(self, n: usize) -> (it: Skip<Self>)
        ensures it.seen() == Seq::empty()
        ensures it.remaining() == self.remaining().subrange((n as Nat).min(self.remaining().len()), self.remaining().len());

    /// Concatenates `self` followed by `other`.
    fn chain<U: IntoIter<Item = Self::Item>>(self, other: U) -> (it: Chain<Self, U::IntoIter>) with U::E + Self::Drop
        ensures it.seen() == Seq::empty() && it.remaining() == self.remaining() ++ other.items();

    /// Left-folds all remaining elements from `init` under `f`, consuming `self` (`with Self::Drop + B::Drop + F::Drop`).
    fn fold<B, effect E2, F: FnMut(B, Self::Item) -> B with E2>(
        self,
        init: B,
        f: F,
    ) -> (acc: B) with Self::E + E2 + Self::Drop + B::Drop + F::Drop
        requires forall b: B, k: Nat { k < self.remaining().len() ==> f.requires(b, self.remaining().index_at(k)) };

    /// Invokes `f(x)` on every remaining element in order, consuming `self` (`with Self::Drop + F::Drop`).
    fn for_each<effect E2, F: FnMut(Self::Item) -> () with E2>(
        self,
        f: F,
    ) with Self::E + E2 + Self::Drop + F::Drop
        requires forall k: Nat { k < self.remaining().len() ==> f.requires(self.remaining().index_at(k)) };

    /// Counts all remaining elements, consuming `self` and dropping each yielded element.
    fn count(self) -> (n: usize) with Self::E + Self::Drop + Self::Item::Drop
        requires self.remaining().len() <= (usize::MAX as Nat)
        ensures (n as Nat) == self.remaining().len();

    /// Advances by `n` elements and returns the `n`-th element (0-indexed), or `None` if fewer remain.
    fn nth(&mut self, n: usize) -> (r: Option<Self::Item>) with Self::E + Self::Item::Drop
        ensures match r {
            Option::Some(x) => (n as Nat) < old(self).remaining().len()
                && x == old(self).remaining().index_at(n as Nat)
                && self.remaining() == old(self).remaining().subrange((n as Nat) + 1, old(self).remaining().len()),
            Option::None => old(self).remaining().len() <= (n as Nat) && self.remaining() == Seq::empty(),
        };

    /// Consumes `self` and returns the last remaining element, or `None` if empty.
    fn last(self) -> (r: Option<Self::Item>) with Self::E + Self::Drop + Self::Item::Drop
        ensures match r {
            Option::Some(x) => self.remaining().len() > 0 && x == self.remaining().index_at(self.remaining().len() - 1),
            Option::None => self.remaining().len() == 0,
        };

    /// Tests whether every element satisfies `pred` (short-circuiting on the first `false`).
    fn all<effect E2, P: FnMut(Self::Item) -> bool with E2>(
        &mut self,
        pred: P,
    ) -> (ok: bool) with Self::E + E2 + P::Drop
        requires forall k: Nat { k < self.remaining().len() ==> pred.requires(self.remaining().index_at(k)) }
        ensures ok ==> (self.remaining() == Seq::empty()
            && forall k: Nat { k < old(self).remaining().len() ==> pred.ensures(old(self).remaining().index_at(k), true) })
        ensures !ok ==> exists k: Nat { k < old(self).remaining().len() && pred.ensures(old(self).remaining().index_at(k), false) };

    /// Tests whether any element satisfies `pred` (short-circuiting on the first `true`).
    fn any<effect E2, P: FnMut(Self::Item) -> bool with E2>(
        &mut self,
        pred: P,
    ) -> (found: bool) with Self::E + E2 + P::Drop
        requires forall k: Nat { k < self.remaining().len() ==> pred.requires(self.remaining().index_at(k)) }
        ensures found ==> exists k: Nat { k < old(self).remaining().len() && pred.ensures(old(self).remaining().index_at(k), true) }
        ensures !found ==> (self.remaining() == Seq::empty()
            && forall k: Nat { k < old(self).remaining().len() ==> pred.ensures(old(self).remaining().index_at(k), false) });

    /// Returns the first element satisfying `pred(&x)`, or `None` if no element matches.
    fn find<effect E2, P: FnMut(&Self::Item) -> bool with E2>(
        &mut self,
        pred: P,
    ) -> (found: Option<Self::Item>) with Self::E + E2 + Self::Item::Drop + P::Drop
        requires forall k: Nat { k < self.remaining().len() ==> pred.requires(&self.remaining().index_at(k)) }
        ensures match found {
            Option::Some(x) => exists k: Nat {
                k < old(self).remaining().len() && x == old(self).remaining().index_at(k) && pred.ensures(&x, true)
            },
            Option::None => self.remaining() == Seq::empty(),
        };

    /// Returns the 0-based index of the first element satisfying `pred(x)`, or `None`.
    fn position<effect E2, P: FnMut(Self::Item) -> bool with E2>(
        &mut self,
        pred: P,
    ) -> (idx: Option<usize>) with Self::E + E2 + P::Drop
        requires self.remaining().len() <= (usize::MAX as Nat)
        requires forall k: Nat { k < self.remaining().len() ==> pred.requires(self.remaining().index_at(k)) }
        ensures match idx {
            Option::Some(i) => (i as Nat) < old(self).remaining().len()
                && pred.ensures(old(self).remaining().index_at(i as Nat), true),
            Option::None => self.remaining() == Seq::empty(),
        };
}

impl<I: Iterator> IteratorExt for I {
    fn enumerate(self) -> (it: Enumerate<I>) { Enumerate::new(self) }
    fn zip<U: IntoIter>(self, other: U) -> (it: Zip<I, U::IntoIter>) with U::E + I::Drop { Zip::new(self, other.into_iter()) }
    fn map<B, effect E2, F: FnMut(I::Item) -> B with E2>(self, f: F) -> (it: Map<I, B, F>) { Map::new(self, f) }
    fn filter<effect E2, P: FnMut(&I::Item) -> bool with E2>(self, pred: P) -> (it: Filter<I, P>) { Filter::new(self, pred) }
    fn take(self, n: usize) -> (it: Take<I>) { Take::new(self, n) }
    fn skip(self, n: usize) -> (it: Skip<I>) { Skip::new(self, n) }
    fn chain<U: IntoIter<Item = I::Item>>(self, other: U) -> (it: Chain<I, U::IntoIter>) with U::E + I::Drop { Chain::new(self, other.into_iter()) }

    fn fold<B, effect E2, F: FnMut(B, I::Item) -> B with E2>(
        mut self,
        init: B,
        mut f: F,
    ) -> (acc: B) with I::E + E2 + I::Drop + B::Drop + F::Drop {
        let ghost items = self.remaining();
        let ghost mut idx: Nat = 0;
        let mut acc = init;
        while let Option::Some(x) = self.next()
            invariant idx <= items.len()
            invariant self.remaining() == items.subrange(idx, items.len())
            decreases self.remaining().len()
        {
            acc = f(acc, x);
            ghost idx += 1;
        }
        acc
    }

    fn for_each<effect E2, F: FnMut(I::Item) -> () with E2>(
        mut self,
        mut f: F,
    ) with I::E + E2 + I::Drop + F::Drop {
        let ghost items = self.remaining();
        let ghost mut idx: Nat = 0;
        while let Option::Some(x) = self.next()
            invariant idx <= items.len()
            invariant self.remaining() == items.subrange(idx, items.len())
            decreases self.remaining().len()
        {
            f(x);
            ghost idx += 1;
        }
    }

    fn count(mut self) -> (n: usize) with I::E + I::Drop + I::Item::Drop {
        let ghost total = self.remaining().len();
        let mut n = 0usize;
        while let Option::Some(_) = self.next()
            invariant (n as Nat) + self.remaining().len() == total
            decreases self.remaining().len()
        {
            n += 1usize;
        }
        n
    }

    fn nth(&mut self, n: usize) -> (r: Option<I::Item>) with I::E + I::Item::Drop {
        let mut rem: usize = n;
        let ghost mut skipped: Nat = 0;
        while rem > 0usize
            invariant skipped + (rem as Nat) == (n as Nat)
            invariant (skipped <= old(self).remaining().len())
                ==> (self.remaining() == old(self).remaining().subrange(skipped, old(self).remaining().len()))
            decreases rem
        {
            match self.next() {
                Option::Some(_) => {
                    rem -= 1usize;
                    ghost skipped += 1;
                }
                Option::None => return Option::None,
            }
        }
        self.next()
    }

    fn last(mut self) -> (r: Option<I::Item>) with I::E + I::Drop + I::Item::Drop {
        let mut last: Option<I::Item> = Option::None;
        let ghost items = self.remaining();
        let ghost mut idx: Nat = 0;
        while let Option::Some(x) = self.next()
            invariant idx <= items.len()
            invariant self.remaining() == items.subrange(idx, items.len())
            invariant (idx == 0) ==> last.is_none()
            invariant (idx > 0) ==> (last == Option::Some(items.index_at(idx - 1)))
            decreases self.remaining().len()
        {
            last = Option::Some(x);
            ghost idx += 1;
        }
        last
    }

    fn all<effect E2, P: FnMut(I::Item) -> bool with E2>(
        &mut self,
        mut pred: P,
    ) -> (ok: bool) with I::E + E2 + P::Drop {
        let ghost items = self.remaining();
        let ghost mut idx: Nat = 0;
        while let Option::Some(x) = self.next()
            invariant idx <= items.len()
            invariant self.remaining() == items.subrange(idx, items.len())
            invariant forall j: Nat { j < idx ==> pred.ensures(items.index_at(j), true) }
            decreases self.remaining().len()
        {
            if !pred(x) {
                return false;
            }
            ghost idx += 1;
        }
        true
    }

    fn any<effect E2, P: FnMut(I::Item) -> bool with E2>(
        &mut self,
        mut pred: P,
    ) -> (found: bool) with I::E + E2 + P::Drop {
        let ghost items = self.remaining();
        let ghost mut idx: Nat = 0;
        while let Option::Some(x) = self.next()
            invariant idx <= items.len()
            invariant self.remaining() == items.subrange(idx, items.len())
            invariant forall j: Nat { j < idx ==> pred.ensures(items.index_at(j), false) }
            decreases self.remaining().len()
        {
            if pred(x) {
                return true;
            }
            ghost idx += 1;
        }
        false
    }

    fn find<effect E2, P: FnMut(&I::Item) -> bool with E2>(
        &mut self,
        mut pred: P,
    ) -> (found: Option<I::Item>) with I::E + E2 + I::Item::Drop + P::Drop {
        let ghost items = self.remaining();
        let ghost mut idx: Nat = 0;
        while let Option::Some(x) = self.next()
            invariant idx <= items.len()
            invariant self.remaining() == items.subrange(idx, items.len())
            decreases self.remaining().len()
        {
            if pred(&x) {
                return Option::Some(x);
            }
            ghost idx += 1;
        }
        Option::None
    }

    fn position<effect E2, P: FnMut(I::Item) -> bool with E2>(
        &mut self,
        mut pred: P,
    ) -> (idx: Option<usize>) with I::E + E2 + P::Drop {
        let ghost items = self.remaining();
        let mut idx: usize = 0usize;
        while let Option::Some(x) = self.next()
            invariant (idx as Nat) <= items.len()
            invariant self.remaining() == items.subrange(idx as Nat, items.len())
            decreases self.remaining().len()
        {
            if pred(x) {
                return Option::Some(idx);
            }
            idx += 1usize;
        }
        Option::None
    }
}

// ---- Adapter and range ghost sequence laws ----------------------------------------------------------

/// `seq_deref` preserves sequence length.
#[simp]
pub law seq_deref_len<T>(s: Seq<&T>)
    ensures seq_deref(s).len() == s.len()
    decreases s.len()
{
    if s.len() == 0 {
        by simp([seq_deref])
    } else {
        seq_deref_len(s.subrange(1, s.len()));
        by crush([seq_deref, Seq::cons])
    }
}

/// `seq_enumerate` preserves sequence length.
#[simp]
pub law seq_enumerate_len<T>(s: Seq<T>, start: usize)
    requires (start as Nat) + s.len() <= (usize::MAX as Nat)
    ensures seq_enumerate(s, start).len() == s.len()
    decreases s.len()
{
    if s.len() == 0 {
        by simp([seq_enumerate])
    } else {
        seq_enumerate_len(s.subrange(1, s.len()), start.wrapping_add(1usize));
        by crush([seq_enumerate, Seq::cons])
    }
}

/// `seq_zip` has length equal to the minimum of its two input lengths.
#[simp]
pub law seq_zip_len<A, B>(a: Seq<A>, b: Seq<B>)
    ensures seq_zip(a, b).len() == a.len().min(b.len())
    decreases a.len()
{
    if a.len() == 0 || b.len() == 0 {
        by crush([seq_zip, Nat::min])
    } else {
        seq_zip_len(a.subrange(1, a.len()), b.subrange(1, b.len()));
        by crush([seq_zip, Seq::cons, Nat::min])
    }
}

/// `seq_rev` preserves sequence length.
#[simp]
pub law seq_rev_len<T>(s: Seq<T>)
    ensures seq_rev(s).len() == s.len()
    decreases s.len()
{
    if s.len() == 0 {
        by simp([seq_rev])
    } else {
        seq_rev_len(s.subrange(1, s.len()));
        by crush([seq_rev, Seq::len_push])
    }
}

/// `seq_rev` reverses `s.push(x)` into `Seq::cons(x, seq_rev(s))`.
#[simp]
pub law seq_rev_push<T>(s: Seq<T>, x: T)
    ensures seq_rev(s.push(x)) == Seq::cons(x, seq_rev(s))
    decreases s.len()
{
    if s.len() == 0 {
        by crush([seq_rev, Seq::push, Seq::cons])
    } else {
        seq_rev_push(s.subrange(1, s.len()), x);
        by crush([seq_rev, Seq::push, Seq::cons])
    }
}

/// Reversing a sequence twice recovers the original sequence.
#[simp]
pub law seq_rev_rev<T>(s: Seq<T>)
    ensures seq_rev(seq_rev(s)) == s
    decreases s.len()
{
    if s.len() == 0 {
        by simp([seq_rev])
    } else {
        seq_rev_rev(s.subrange(1, s.len()));
        seq_rev_push(seq_rev(s.subrange(1, s.len())), s.index_at(0));
        by crush([seq_rev, Seq::ext])
    }
}

/// `seq_map` preserves sequence length.
#[simp]
pub law seq_map_len<A, B>(s: Seq<A>, f: ghost fn(A) -> B)
    ensures seq_map(s, f).len() == s.len()
    decreases s.len()
{
    if s.len() == 0 {
        by simp([seq_map])
    } else {
        seq_map_len(s.subrange(1, s.len()), f);
        by crush([seq_map, Seq::cons])
    }
}

/// `seq_filter` never increases sequence length.
pub law seq_filter_len_le<T>(s: Seq<T>, p: ghost fn(T) -> bool)
    ensures seq_filter(s, p).len() <= s.len()
    decreases s.len()
{
    if s.len() == 0 {
        by simp([seq_filter])
    } else {
        seq_filter_len_le(s.subrange(1, s.len()), p);
        by crush([seq_filter, Seq::cons])
    }
}

/// Exact length of `seq_range_usize(start, end)`.
#[simp]
pub law seq_range_usize_len(start: usize, end: usize)
    ensures seq_range_usize(start, end).len() == (if start < end { (end - start) as Nat } else { 0 })
    decreases if start < end { (end - start) as Nat } else { 0 }
{
    if start >= end {
        by simp([seq_range_usize])
    } else {
        seq_range_usize_len(start.wrapping_add(1usize), end);
        by crush([seq_range_usize, Seq::cons])
    }
}

/// Pointwise indexing of `seq_range_usize(start, end)`.
pub law seq_range_usize_index(start: usize, end: usize, i: Nat)
    requires start < end && i < ((end - start) as Nat)
    ensures (seq_range_usize(start, end).index_at(i) as Nat) == (start as Nat) + i
    decreases i
{
    if i == 0 {
        by crush([seq_range_usize, Seq::cons])
    } else {
        seq_range_usize_index(start.wrapping_add(1usize), end, i - 1);
        by crush([seq_range_usize, Seq::cons])
    }
}

/// Exact length of `seq_range_u64(start, end)`.
#[simp]
pub law seq_range_u64_len(start: u64, end: u64)
    ensures seq_range_u64(start, end).len() == (if start < end { (end - start) as Nat } else { 0 })
    decreases if start < end { (end - start) as Nat } else { 0 }
{
    if start >= end {
        by simp([seq_range_u64])
    } else {
        seq_range_u64_len(start.wrapping_add(1u64), end);
        by crush([seq_range_u64, Seq::cons])
    }
}
