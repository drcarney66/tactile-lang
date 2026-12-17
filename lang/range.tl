//! Half-open, inclusive, and open-ended range types (`lang/range.tl`).
//! Binds `a..b` (`#[lang("range")]`) and `a..=b` (`#[lang("range_inclusive")]`) alongside slicing
//! range carriers.

use crate::cmp::{Eq, Ord};
use crate::copy::Copy;

/// Half-open interval `start..end` (`start <= x && x < end`; range-loop target in `for i in a..b`).
#[lang("range")]
pub struct Range<Idx> {
    /// Inclusive lower bound.
    pub start: Idx,
    /// Exclusive upper bound.
    pub end: Idx,
}

impl<Idx: Copy> Copy for Range<Idx> {
    open(pub) fn copy(&self) -> Range<Idx> { Range { start: self.start.copy(), end: self.end.copy() } }
}

impl<Idx: Eq> Eq for Range<Idx> {
    open(pub) fn eq(&self, other: &Range<Idx>) -> bool { self.start == other.start && self.end == other.end }
    law eq_spec(a, b) by crush([Range::eq, Idx::eq_spec(a.start, b.start), Idx::eq_spec(a.end, b.end)]);
}

impl<Idx: Ord> Range<Idx> {
    /// Returns `true` when `self` contains no elements (`!(self.start < self.end)`).
    pub open(pub) fn is_empty(&self) -> (empty: bool)
        ensures empty == !(self.start < self.end)
    {
        !(self.start < self.end)
    }

    /// Returns `true` when `*item` lies within `[self.start, self.end)`.
    pub open(pub) fn contains(&self, item: &Idx) -> (inside: bool)
        ensures inside == (self.start <= *item && *item < self.end)
    {
        self.start <= *item && *item < self.end
    }
}

/// Closed inclusive interval `start..=end` (`start <= x && x <= end` when unexhausted).
#[lang("range_inclusive")]
pub struct RangeInclusive<Idx> {
    start: Idx,
    end: Idx,
    exhausted: bool,
}

impl<Idx> RangeInclusive<Idx> {
    /// Borrows the lower bound of the inclusive range.
    pub open fn start(&self) -> &Idx {
        &self.start
    }

    /// Borrows the upper bound of the inclusive range.
    pub open fn end(&self) -> &Idx {
        &self.end
    }

    /// Whether iteration has already stepped past the final `end` element.
    pub open fn is_exhausted(&self) -> bool {
        self.exhausted
    }

    /// Constructs an unexhausted inclusive range `start..=end`.
    pub open fn new(start: Idx, end: Idx) -> (r: RangeInclusive<Idx>)
        ensures *r.start() == start && *r.end() == end && !r.is_exhausted()
    {
        RangeInclusive { start, end, exhausted: false }
    }

    /// Consumes `self` and returns `(start, end)`.
    pub open fn into_inner(self) -> (bounds: (Idx, Idx))
        ensures bounds == (*self.start(), *self.end())
    {
        (self.start, self.end)
    }
}

impl<Idx: Copy> Copy for RangeInclusive<Idx> {
    open fn copy(&self) -> RangeInclusive<Idx> {
        RangeInclusive { start: self.start.copy(), end: self.end.copy(), exhausted: self.exhausted }
    }
}

impl<Idx: Eq> Eq for RangeInclusive<Idx> {
    open fn eq(&self, other: &RangeInclusive<Idx>) -> bool {
        self.start == other.start && self.end == other.end && self.exhausted == other.exhausted
    }
    law eq_spec(a, b) by crush([RangeInclusive::eq, Idx::eq_spec(a.start, b.start), Idx::eq_spec(a.end, b.end)]);
}

impl<Idx: Ord> RangeInclusive<Idx> {
    /// Returns `true` when `self` has no remaining elements.
    pub open(pub) fn is_empty(&self) -> (empty: bool)
        ensures empty == (self.is_exhausted() || !(*self.start() <= *self.end()))
    {
        self.is_exhausted() || !(*self.start() <= *self.end())
    }

    /// Returns `true` when `self` is unexhausted and `*item` lies within `[start, end]`.
    pub open(pub) fn contains(&self, item: &Idx) -> (inside: bool)
        ensures inside == (!self.is_exhausted() && *self.start() <= *item && *item <= *self.end())
    {
        !self.is_exhausted() && *self.start() <= *item && *item <= *self.end()
    }
}

/// Lower-bounded tail slice range `start..` (refused as a bounded-quantifier domain).
pub struct RangeFrom<Idx> {
    /// Inclusive lower bound.
    pub start: Idx,
}

impl<Idx: Copy> Copy for RangeFrom<Idx> {
    open(pub) fn copy(&self) -> RangeFrom<Idx> { RangeFrom { start: self.start.copy() } }
}

impl<Idx: Eq> Eq for RangeFrom<Idx> {
    open(pub) fn eq(&self, other: &RangeFrom<Idx>) -> bool { self.start == other.start }
    law eq_spec(a, b) by crush([RangeFrom::eq, Idx::eq_spec(a.start, b.start)]);
}

/// Upper-bounded prefix slice range `..end`.
pub struct RangeTo<Idx> {
    /// Exclusive upper bound.
    pub end: Idx,
}

impl<Idx: Copy> Copy for RangeTo<Idx> {
    open(pub) fn copy(&self) -> RangeTo<Idx> { RangeTo { end: self.end.copy() } }
}

impl<Idx: Eq> Eq for RangeTo<Idx> {
    open(pub) fn eq(&self, other: &RangeTo<Idx>) -> bool { self.end == other.end }
    law eq_spec(a, b) by crush([RangeTo::eq, Idx::eq_spec(a.end, b.end)]);
}

/// Inclusive upper-bounded prefix slice range `..=end`.
pub struct RangeToInclusive<Idx> {
    /// Inclusive upper bound.
    pub end: Idx,
}

impl<Idx: Copy> Copy for RangeToInclusive<Idx> {
    open(pub) fn copy(&self) -> RangeToInclusive<Idx> { RangeToInclusive { end: self.end.copy() } }
}

impl<Idx: Eq> Eq for RangeToInclusive<Idx> {
    open(pub) fn eq(&self, other: &RangeToInclusive<Idx>) -> bool { self.end == other.end }
    law eq_spec(a, b) by crush([RangeToInclusive::eq, Idx::eq_spec(a.end, b.end)]);
}

/// Unbounded full-slice range `..`.
pub struct RangeFull;

impl Copy for RangeFull {
    open(pub) fn copy(&self) -> RangeFull { RangeFull }
}

impl Eq for RangeFull {
    open(pub) fn eq(&self, _other: &RangeFull) -> bool { true }
    law eq_spec(a, b) by crush([RangeFull::eq]);
}
