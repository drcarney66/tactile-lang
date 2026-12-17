//! Explicit value duplication trait `Clone` and primitive implementations (`std/clone.tl`).
//!
//! `Clone` carries an associated `effect E;` (defaulting to `()` when omitted in pure impls)
//! so heap-backed containers (`Vec<T>`, `String`, `Box<T>`, `HashMap<K, V>`) write `effect E =
//! Alloc + ..` while primitive and `Copy` types stay pure.
//! All impls inside `std` are written by hand without `#[derive]`.

use crate::array::from_fn;
use lang::bool::bool;
use lang::char::char;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::int::{i8, i16, i32, i64, isize, u8, u16, u32, u64, usize};
use lang::marker::Sized;
use lang::option::{NoneError, Option};
use lang::ordering::Ordering;
use lang::range::{Range, RangeFrom, RangeFull, RangeInclusive, RangeTo, RangeToInclusive};
use lang::result::Result;
use lang::trap::TrapKind;
use tactics_api::attrs::simp;

/// Values that can produce an independent equal duplicate, possibly performing `Self::E`.
///
/// Pure implementations omit `effect E;` (defaulting `Self::E` to `()`). Heap-allocating
/// implementations set `effect E = Alloc + ..`.
pub trait Clone {
    /// Effect row performed while duplicating `self` (defaults to `()` when omitted).
    effect E;

    /// Returns a fresh duplicate equal to `*self` (borrowing only `*self`'s carried loans, never `self`).
    fn clone(&self) -> (c: Self) from *self with Self::E
        ensures c == *self;

    /// Replaces `*self` with a duplicate of `*source`, dropping the prior value of `*self`.
    fn clone_from(&mut self, source: &Self) with Self::E + Self::Drop
        ensures *self == *source
    {
        *self = source.clone();
    }
}

/// Duplicates any `Copy` value purely via `Copy::copy`.
pub open(pub) fn clone_copy<T: Copy>(x: &T) -> (c: T) from *x
    ensures c == *x
{
    x.copy()
}

// ---- Primitive implementations (hand-written; no `#[derive]` inside `std`) --------------------------

impl Clone for bool {
    open(pub) fn clone(&self) -> (c: bool) ensures c == *self { *self }
}

impl Clone for u8 {
    open(pub) fn clone(&self) -> (c: u8) ensures c == *self { *self }
}

impl Clone for u16 {
    open(pub) fn clone(&self) -> (c: u16) ensures c == *self { *self }
}

impl Clone for u32 {
    open(pub) fn clone(&self) -> (c: u32) ensures c == *self { *self }
}

impl Clone for u64 {
    open(pub) fn clone(&self) -> (c: u64) ensures c == *self { *self }
}

impl Clone for usize {
    open(pub) fn clone(&self) -> (c: usize) ensures c == *self { *self }
}

impl Clone for i8 {
    open(pub) fn clone(&self) -> (c: i8) ensures c == *self { *self }
}

impl Clone for i16 {
    open(pub) fn clone(&self) -> (c: i16) ensures c == *self { *self }
}

impl Clone for i32 {
    open(pub) fn clone(&self) -> (c: i32) ensures c == *self { *self }
}

impl Clone for i64 {
    open(pub) fn clone(&self) -> (c: i64) ensures c == *self { *self }
}

impl Clone for isize {
    open(pub) fn clone(&self) -> (c: isize) ensures c == *self { *self }
}

impl Clone for char {
    open(pub) fn clone(&self) -> (c: char) ensures c == *self { *self }
}

impl Clone for () {
    open(pub) fn clone(&self) -> (c: ()) ensures c == *self { () }
}

impl Clone for Ordering {
    open(pub) fn clone(&self) -> (c: Ordering) ensures c == *self { self.copy() }
}

impl Clone for NoneError {
    open(pub) fn clone(&self) -> (c: NoneError) ensures c == *self { NoneError }
}

impl Clone for TrapKind {
    open(pub) fn clone(&self) -> (c: TrapKind) ensures c == *self { self.copy() }
}

impl<T: ?Sized> Clone for &T {
    open(pub) fn clone(&self) -> (c: &T) from *self ensures c == *self { *self }
}

impl<T: ?Sized> Clone for *const T {
    open(pub) fn clone(&self) -> (c: *const T) ensures c == *self { *self }
}

impl<T: ?Sized> Clone for *mut T {
    open(pub) fn clone(&self) -> (c: *mut T) ensures c == *self { *self }
}

impl<T: Clone> Clone for Option<T> {
    effect E = T::E;

    open(pub) fn clone(&self) -> (c: Option<T>) from *self with T::E
        ensures c == *self
    {
        match self {
            Option::Some(x) => Option::Some(x.clone()),
            Option::None => Option::None,
        }
    }
}

impl<T: Clone, Err: Clone> Clone for Result<T, Err> {
    effect E = T::E + Err::E;

    fn clone(&self) -> (c: Result<T, Err>) from *self with T::E + Err::E
        ensures c == *self
    {
        match self {
            Result::Ok(v) => Result::Ok(v.clone()),
            Result::Err(e) => Result::Err(e.clone()),
        }
    }
}

impl<Idx: Clone> Clone for Range<Idx> {
    effect E = Idx::E + Idx::Drop;

    fn clone(&self) -> (c: Range<Idx>) from *self with Idx::E + Idx::Drop
        ensures c == *self
    {
        Range { start: self.start.clone(), end: self.end.clone() }
    }
}

impl<Idx: Clone> Clone for RangeFrom<Idx> {
    effect E = Idx::E;

    fn clone(&self) -> (c: RangeFrom<Idx>) from *self with Idx::E
        ensures c == *self
    {
        RangeFrom { start: self.start.clone() }
    }
}

impl<Idx: Clone> Clone for RangeTo<Idx> {
    effect E = Idx::E;

    fn clone(&self) -> (c: RangeTo<Idx>) from *self with Idx::E
        ensures c == *self
    {
        RangeTo { end: self.end.clone() }
    }
}

impl<Idx: Clone> Clone for RangeToInclusive<Idx> {
    effect E = Idx::E;

    fn clone(&self) -> (c: RangeToInclusive<Idx>) from *self with Idx::E
        ensures c == *self
    {
        RangeToInclusive { end: self.end.clone() }
    }
}

impl Clone for RangeFull {
    open(pub) fn clone(&self) -> (c: RangeFull) from *self ensures c == *self { RangeFull }
}

impl<Idx: Clone> Clone for RangeInclusive<Idx> {
    effect E = Idx::E + Idx::Drop;

    fn clone(&self) -> (c: RangeInclusive<Idx>) from *self with Idx::E + Idx::Drop
        ensures c == *self
    {
        let start = self.start().clone();
        let end = self.end().clone();
        RangeInclusive::new(start, end)
    }
}

impl<T: Clone, const N: usize> Clone for [T; N] {
    effect E = T::E + T::Drop;

    fn clone(&self) -> (c: [T; N]) from *self with T::E + T::Drop
        ensures c == *self
    {
        from_fn::<T, N, T::E, _>(|i: usize| -> (elem: T) with T::E requires i < N ensures elem == self[i] {
            self[i].clone()
        })
    }
}

impl<A: Clone, B: Clone> Clone for (A, B) {
    effect E = A::E + B::E + A::Drop;

    fn clone(&self) -> (c: (A, B)) from *self with A::E + B::E + A::Drop
        ensures c == *self
    {
        (self.0.clone(), self.1.clone())
    }
}

impl<A: Clone, B: Clone, C: Clone> Clone for (A, B, C) {
    effect E = A::E + B::E + C::E + A::Drop + B::Drop;

    fn clone(&self) -> (c: (A, B, C)) from *self with A::E + B::E + C::E + A::Drop + B::Drop
        ensures c == *self
    {
        (self.0.clone(), self.1.clone(), self.2.clone())
    }
}

// ---- Laws -------------------------------------------------------------------------------------------

/// Pure `Clone::clone` returns a value equal to its input.
#[simp]
pub law clone_eq_self<T: Clone<E = ()>>(x: T)
    ensures x.clone() == x
    by crush([T::clone::ensures(&x)]);

/// Cloning a pure `Clone` value twice yields the original value.
pub law clone_idempotent<T: Clone<E = ()>>(x: T)
    ensures x.clone().clone() == x
    by crush([clone_eq_self]);

/// Pure `Clone::clone` respects `Eq::eq`.
pub law clone_preserves_eq<T: Clone<E = ()> + Eq>(a: T, b: T)
    requires a.eq(&b)
    ensures a.clone().eq(&b.clone())
    by crush([T::eq_spec(a, b), T::eq_spec(a.clone(), b.clone()), clone_eq_self]);

/// Cloning `Option::None` yields `Option::None`.
#[simp]
pub law clone_option_none<T: Clone<E = ()>>()
    ensures Option::<T>::None.clone() == Option::<T>::None
    by crush([<Option<T> as Clone>::clone]);

/// Cloning `Option::Some(x)` yields `Option::Some(x)`.
#[simp]
pub law clone_option_some<T: Clone<E = ()>>(x: T)
    ensures Option::Some(x).clone() == Option::Some(x)
    by crush([<Option<T> as Clone>::clone, T::clone::ensures(&x)]);
