//! Three-way comparison outcome (`lang/ordering.tl`).
//! Returned by `Ord::cmp`.

use crate::cmp::{Eq, Ord};
use crate::copy::Copy;
use crate::fnops::FnOnce;

/// Result of comparing two values in a total order.
#[lang("ordering")]
pub enum Ordering {
    Less,
    Equal,
    Greater,
}

impl Copy for Ordering {
    open(pub) fn copy(&self) -> Ordering {
        match self { Ordering::Less => Ordering::Less, Ordering::Equal => Ordering::Equal, Ordering::Greater => Ordering::Greater }
    }
}

impl Eq for Ordering {
    open(pub) fn eq(&self, other: &Ordering) -> bool {
        match (self, other) {
            (Ordering::Less, Ordering::Less) => true,
            (Ordering::Equal, Ordering::Equal) => true,
            (Ordering::Greater, Ordering::Greater) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([Ordering::eq]);
}

impl Ord for Ordering {
    open(pub) fn cmp(&self, other: &Ordering) -> Ordering {
        match (self, other) {
            (Ordering::Less, Ordering::Less) => Ordering::Equal,
            (Ordering::Less, _) => Ordering::Less,
            (Ordering::Equal, Ordering::Less) => Ordering::Greater,
            (Ordering::Equal, Ordering::Equal) => Ordering::Equal,
            (Ordering::Equal, Ordering::Greater) => Ordering::Less,
            (Ordering::Greater, Ordering::Greater) => Ordering::Equal,
            (Ordering::Greater, _) => Ordering::Greater,
        }
    }
    law cmp_eq(a, b) by crush([Ordering::cmp]);
    law cmp_antisym(a, b) by crush([Ordering::cmp, Ordering::reverse]);
    law cmp_trans(a, b, c) by crush([Ordering::cmp]);
}

impl Ordering {
    /// Returns `true` when `self` is `Ordering::Equal`.
    pub open(pub) fn is_eq(self) -> (b: bool)
        ensures b == (self == Ordering::Equal)
    {
        self == Ordering::Equal
    }

    /// Returns `true` when `self` is not `Ordering::Equal`.
    pub open(pub) fn is_ne(self) -> (b: bool)
        ensures b == (self != Ordering::Equal)
    {
        self != Ordering::Equal
    }

    /// Returns `true` when `self` is `Ordering::Less`.
    pub open(pub) fn is_lt(self) -> (b: bool)
        ensures b == (self == Ordering::Less)
    {
        self == Ordering::Less
    }

    /// Returns `true` when `self` is `Ordering::Greater`.
    pub open(pub) fn is_gt(self) -> (b: bool)
        ensures b == (self == Ordering::Greater)
    {
        self == Ordering::Greater
    }

    /// Returns `true` when `self` is `Ordering::Less` or `Ordering::Equal`.
    pub open(pub) fn is_le(self) -> (b: bool)
        ensures b == (self != Ordering::Greater)
    {
        self != Ordering::Greater
    }

    /// Returns `true` when `self` is `Ordering::Greater` or `Ordering::Equal`.
    pub open(pub) fn is_ge(self) -> (b: bool)
        ensures b == (self != Ordering::Less)
    {
        self != Ordering::Less
    }

    /// Inverts `Less` and `Greater` while preserving `Equal`; `open(pub)` so `Ord` laws unfold it.
    pub open(pub) fn reverse(self) -> (r: Ordering)
        ensures match self {
            Ordering::Less => r == Ordering::Greater,
            Ordering::Equal => r == Ordering::Equal,
            Ordering::Greater => r == Ordering::Less,
        }
    {
        match self { Ordering::Less => Ordering::Greater, Ordering::Equal => Ordering::Equal, Ordering::Greater => Ordering::Less }
    }

    /// Lexicographically chains `self` with `other`, returning `other` only when `self` is `Equal`.
    pub open(pub) fn then(self, other: Ordering) -> (r: Ordering)
        ensures self != Ordering::Equal ==> r == self
        ensures self == Ordering::Equal ==> r == other
    {
        match self { Ordering::Equal => other, _ => self }
    }

    /// Lazily chains `self` with `f()`, calling `f` only when `self` is `Ordering::Equal`.
    pub fn then_with<effect E, F: FnOnce() -> Ordering with E>(self, f: F) -> (r: Ordering) with E + F::Drop
        requires self == Ordering::Equal ==> f.requires()
        ensures self != Ordering::Equal ==> r == self
        ensures self == Ordering::Equal ==> f.ensures(r)
        exits self == Ordering::Equal && f.exits()
    {
        match self { Ordering::Equal => f(), _ => self }
    }
}

/// Reversing an `Ordering` twice yields the original value.
pub law reverse_reverse(o: Ordering) ensures o.reverse().reverse() == o by crush([Ordering::reverse]);

/// Lexicographic `Ordering::then` is associative.
pub law then_assoc(a: Ordering, b: Ordering, c: Ordering) ensures a.then(b).then(c) == a.then(b.then(c)) by crush([Ordering::then]);

/// `Ordering::Equal` is the two-sided identity of `Ordering::then`.
pub law then_equal_unit(o: Ordering) ensures Ordering::Equal.then(o) == o && o.then(Ordering::Equal) == o by crush([Ordering::then]);
