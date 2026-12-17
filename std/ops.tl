//! Operator traits, range endpoint bounds, and algebraic operator laws (`std/ops.tl`).
//!
//! Re-exports all closed `#[lang]` operator, deref, callable, range, and `Try` traits from `lang`,
//! defines `Bound<T>` and `RangeBounds<T>`, and states algebraic laws for boolean, `Int`, `Nat`,
//! and fixed-width bitwise operators.
//! Hand-written trait impls only (no `#[derive]` inside `std`).

use crate::cmp::View;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::ghost_num::{Int, Nat};
use lang::int::{u32, u64, usize};
use lang::marker::Sized;
use lang::ordering::Ordering;
use tactics_api::attrs::simp;

pub use lang::deref::{Deref, DerefMut};
pub use lang::fnops::{Fn, FnMut, FnOnce};
pub use lang::ops::{
    Add, BitAnd, BitOr, BitXor, Div, Index, IndexMut, Mul, Neg, Not, Rem, Shl, Shr, Sub,
};
pub use lang::range::{
    Range, RangeFrom, RangeFull, RangeInclusive, RangeTo, RangeToInclusive,
};
pub use lang::seq::Append;
pub use lang::try::{ControlFlow, Try};

// ---- Range endpoint descriptor `Bound<T>` and `RangeBounds<T>` --------------------------------------

/// An endpoint of a range of keys or indices (`Included`, `Excluded`, or `Unbounded`).
pub enum Bound<T> {
    /// An inclusive bound (`<=` or `>=`).
    Included(T),
    /// An exclusive bound (`<` or `>`).
    Excluded(T),
    /// No bound in this direction.
    Unbounded,
}

impl<T: View> View for Bound<T> {
    ghost type V = Bound<T::V>;

    open(pub) ghost fn view(&self) -> Bound<T::V> {
        match self {
            Bound::Included(x) => Bound::Included(x.view()),
            Bound::Excluded(x) => Bound::Excluded(x.view()),
            Bound::Unbounded => Bound::Unbounded,
        }
    }
}

impl<T: Copy> Copy for Bound<T> {
    open(pub) fn copy(&self) -> (r: Bound<T>)
        ensures r == *self
    {
        match self {
            Bound::Included(x) => Bound::Included(x.copy()),
            Bound::Excluded(x) => Bound::Excluded(x.copy()),
            Bound::Unbounded => Bound::Unbounded,
        }
    }
}

impl<T: Eq> Eq for Bound<T> {
    open(pub) fn eq(&self, other: &Bound<T>) -> (eq: bool)
        ensures eq <==> (*self == *other)
    {
        match (self, other) {
            (Bound::Included(a), Bound::Included(b)) => a.eq(b),
            (Bound::Excluded(a), Bound::Excluded(b)) => a.eq(b),
            (Bound::Unbounded, Bound::Unbounded) => true,
            _ => false,
        }
    }

    law eq_spec(a, b) by crush([Self::eq, T::eq_spec]);
}

impl<T: Ord> Ord for Bound<T> {
    open(pub) fn cmp(&self, other: &Bound<T>) -> Ordering {
        match (self, other) {
            (Bound::Included(a), Bound::Included(b)) => a.cmp(b),
            (Bound::Included(_), _) => Ordering::Less,
            (Bound::Excluded(_), Bound::Included(_)) => Ordering::Greater,
            (Bound::Excluded(a), Bound::Excluded(b)) => a.cmp(b),
            (Bound::Excluded(_), Bound::Unbounded) => Ordering::Less,
            (Bound::Unbounded, Bound::Unbounded) => Ordering::Equal,
            (Bound::Unbounded, _) => Ordering::Greater,
        }
    }

    law cmp_eq(a, b) by crush([Self::cmp, T::cmp_eq]);
    law cmp_antisym(a, b) by crush([Self::cmp, T::cmp_antisym, Ordering::reverse]);
    law cmp_trans(a, b, c) by crush([Self::cmp, T::cmp_trans]);
}

impl<T> Bound<T> {
    /// Converts `&Bound<T>` into `Bound<&T>` without moving or copying `T`.
    pub open(pub) fn as_ref(&self) -> (r: Bound<&T>)
        ensures match (self, r) {
            (Bound::Included(x), Bound::Included(y)) => *y == *x,
            (Bound::Excluded(x), Bound::Excluded(y)) => *y == *x,
            (Bound::Unbounded, Bound::Unbounded) => true,
            _ => false,
        }
    {
        match self {
            Bound::Included(x) => Bound::Included(x),
            Bound::Excluded(x) => Bound::Excluded(x),
            Bound::Unbounded => Bound::Unbounded,
        }
    }

    /// Maps `Bound<T>` to `Bound<U>` by applying `f` to an `Included` or `Excluded` payload.
    pub fn map<U, effect E, F: FnOnce(T) -> U with E>(self, f: F) -> (r: Bound<U>) with E + F::Drop
        requires match self {
            Bound::Included(x) | Bound::Excluded(x) => f.requires(x),
            Bound::Unbounded => true,
        }
        ensures match (self, r) {
            (Bound::Included(x), Bound::Included(y)) => f.ensures(x, y),
            (Bound::Excluded(x), Bound::Excluded(y)) => f.ensures(x, y),
            (Bound::Unbounded, Bound::Unbounded) => true,
            _ => false,
        }
        exits match self {
            Bound::Included(x) | Bound::Excluded(x) => f.exits(x),
            Bound::Unbounded => false,
        }
    {
        match self {
            Bound::Included(x) => Bound::Included(f(x)),
            Bound::Excluded(x) => Bound::Excluded(f(x)),
            Bound::Unbounded => Bound::Unbounded,
        }
    }
}

impl<T: Copy> Bound<&T> {
    /// Maps `Bound<&T>` to `Bound<T>` by copying the referenced endpoint.
    pub open(pub) fn copied(self) -> (r: Bound<T>)
        ensures match (self, r) {
            (Bound::Included(x), Bound::Included(y)) => y == *x,
            (Bound::Excluded(x), Bound::Excluded(y)) => y == *x,
            (Bound::Unbounded, Bound::Unbounded) => true,
            _ => false,
        }
    {
        match self {
            Bound::Included(x) => Bound::Included(x.copy()),
            Bound::Excluded(x) => Bound::Excluded(x.copy()),
            Bound::Unbounded => Bound::Unbounded,
        }
    }
}

/// Pure ghost membership check of `item` against a `(start, end)` `Bound` pair.
pub open(pub) ghost fn bounds_contain<T: Ord>(start: Bound<&T>, end: Bound<&T>, item: &T) -> bool {
    let lo_ok = match start {
        Bound::Included(lo) => *lo <= *item,
        Bound::Excluded(lo) => *lo < *item,
        Bound::Unbounded => true,
    };
    let hi_ok = match end {
        Bound::Included(hi) => *item <= *hi,
        Bound::Excluded(hi) => *item < *hi,
        Bound::Unbounded => true,
    };
    lo_ok && hi_ok
}

/// Uniform lower/upper bound queries over range types (`Range`, `RangeInclusive`, `RangeFrom`, ..).
pub trait RangeBounds<T: ?Sized> {
    /// Lower bound of `self`.
    fn start_bound(&self) -> Bound<&T>;

    /// Upper bound of `self`.
    fn end_bound(&self) -> Bound<&T>;
}

impl<T> RangeBounds<T> for Range<T> {
    open(pub) fn start_bound(&self) -> (b: Bound<&T>)
        ensures b == Bound::Included(&self.start)
    {
        Bound::Included(&self.start)
    }

    open(pub) fn end_bound(&self) -> (b: Bound<&T>)
        ensures b == Bound::Excluded(&self.end)
    {
        Bound::Excluded(&self.end)
    }
}

impl<T> RangeBounds<T> for RangeInclusive<T> {
    open(pub) fn start_bound(&self) -> (b: Bound<&T>)
        ensures b == Bound::Included(self.start())
    {
        Bound::Included(self.start())
    }

    open(pub) fn end_bound(&self) -> (b: Bound<&T>)
        ensures b == if self.is_exhausted() { Bound::Excluded(self.start()) } else { Bound::Included(self.end()) }
    {
        if self.is_exhausted() {
            Bound::Excluded(self.start())
        } else {
            Bound::Included(self.end())
        }
    }
}

impl<T> RangeBounds<T> for RangeFrom<T> {
    open(pub) fn start_bound(&self) -> (b: Bound<&T>)
        ensures b == Bound::Included(&self.start)
    {
        Bound::Included(&self.start)
    }

    open(pub) fn end_bound(&self) -> (b: Bound<&T>)
        ensures b == Bound::Unbounded
    {
        Bound::Unbounded
    }
}

impl<T> RangeBounds<T> for RangeTo<T> {
    open(pub) fn start_bound(&self) -> (b: Bound<&T>)
        ensures b == Bound::Unbounded
    {
        Bound::Unbounded
    }

    open(pub) fn end_bound(&self) -> (b: Bound<&T>)
        ensures b == Bound::Excluded(&self.end)
    {
        Bound::Excluded(&self.end)
    }
}

impl<T> RangeBounds<T> for RangeToInclusive<T> {
    open(pub) fn start_bound(&self) -> (b: Bound<&T>)
        ensures b == Bound::Unbounded
    {
        Bound::Unbounded
    }

    open(pub) fn end_bound(&self) -> (b: Bound<&T>)
        ensures b == Bound::Included(&self.end)
    {
        Bound::Included(&self.end)
    }
}

impl<T: ?Sized> RangeBounds<T> for RangeFull {
    open(pub) fn start_bound(&self) -> (b: Bound<&T>)
        ensures b == Bound::Unbounded
    {
        Bound::Unbounded
    }

    open(pub) fn end_bound(&self) -> (b: Bound<&T>)
        ensures b == Bound::Unbounded
    {
        Bound::Unbounded
    }
}

impl<T> RangeBounds<T> for (Bound<T>, Bound<T>) {
    open(pub) fn start_bound(&self) -> Bound<&T> {
        self.0.as_ref()
    }

    open(pub) fn end_bound(&self) -> Bound<&T> {
        self.1.as_ref()
    }
}

/// Checks whether `item` lies within any `R: RangeBounds<T>` when `T: Ord`.
pub open(pub) fn range_contains<T: Ord, R: RangeBounds<T>>(range: &R, item: &T) -> (inside: bool)
    ensures inside == bounds_contain(range.start_bound(), range.end_bound(), item)
{
    let lo_ok = match range.start_bound() {
        Bound::Included(lo) => *lo <= *item,
        Bound::Excluded(lo) => *lo < *item,
        Bound::Unbounded => true,
    };
    let hi_ok = match range.end_bound() {
        Bound::Included(hi) => *item <= *hi,
        Bound::Excluded(hi) => *item < *hi,
        Bound::Unbounded => true,
    };
    lo_ok && hi_ok
}

// ---- Boolean operator laws --------------------------------------------------------------------------

/// Double negation on `bool`.
#[simp]
pub law bool_not_not(a: bool)
    ensures !!a == a
    by crush;

/// Commutativity of bitwise/logical `&` on `bool`.
pub law bool_bitand_comm(a: bool, b: bool)
    ensures (a & b) == (b & a)
    by crush;

/// Associativity of `&` on `bool`.
pub law bool_bitand_assoc(a: bool, b: bool, c: bool)
    ensures ((a & b) & c) == (a & (b & c))
    by crush;

/// Commutativity of `|` on `bool`.
pub law bool_bitor_comm(a: bool, b: bool)
    ensures (a | b) == (b | a)
    by crush;

/// Associativity of `|` on `bool`.
pub law bool_bitor_assoc(a: bool, b: bool, c: bool)
    ensures ((a | b) | c) == (a | (b | c))
    by crush;

/// Commutativity of `^` on `bool`.
pub law bool_bitxor_comm(a: bool, b: bool)
    ensures (a ^ b) == (b ^ a)
    by crush;

/// Self-cancellation of `^` on `bool`.
#[simp]
pub law bool_bitxor_self(a: bool)
    ensures (a ^ a) == false
    by crush;

/// De Morgan's law for `&&`.
#[simp]
pub law bool_de_morgan_and(a: bool, b: bool)
    ensures !(a && b) == (!a || !b)
    by crush;

/// De Morgan's law for `||`.
#[simp]
pub law bool_de_morgan_or(a: bool, b: bool)
    ensures !(a || b) == (!a && !b)
    by crush;

// ---- Exact `Int` and `Nat` operator laws ------------------------------------------------------------

/// Left additive identity on `Int`.
#[simp]
pub law int_add_zero_l(a: Int)
    ensures 0 + a == a
    by lia;

/// Right additive identity on `Int`.
#[simp]
pub law int_add_zero_r(a: Int)
    ensures a + 0 == a
    by lia;

/// Right additive inverse on `Int`.
#[simp]
pub law int_add_neg_r(a: Int)
    ensures a + (-a) == 0
    by lia;

/// Subtraction equals adding the negation on `Int`.
pub law int_sub_eq_add_neg(a: Int, b: Int)
    ensures a - b == a + (-b)
    by lia;

/// Self-subtraction is zero on `Int`.
#[simp]
pub law int_sub_self(a: Int)
    ensures a - a == 0
    by lia;

/// Double negation on `Int`.
#[simp]
pub law int_neg_neg(a: Int)
    ensures -(-a) == a
    by lia;

/// Left zero absorption for `Int` multiplication.
#[simp]
pub law int_mul_zero_l(a: Int)
    ensures 0 * a == 0
    by ring;

/// Right zero absorption for `Int` multiplication.
#[simp]
pub law int_mul_zero_r(a: Int)
    ensures a * 0 == 0
    by ring;

/// Left multiplicative identity on `Int`.
#[simp]
pub law int_mul_one_l(a: Int)
    ensures 1 * a == a
    by ring;

/// Right multiplicative identity on `Int`.
#[simp]
pub law int_mul_one_r(a: Int)
    ensures a * 1 == a
    by ring;

/// Left distributivity of `Int` multiplication over subtraction.
pub law int_mul_sub(a: Int, b: Int, c: Int)
    ensures a * (b - c) == a * b - a * c
    by ring;

/// Commutativity of `Nat` addition.
pub law nat_add_comm(a: Nat, b: Nat)
    ensures a + b == b + a
    by lia;

/// Associativity of `Nat` addition.
pub law nat_add_assoc(a: Nat, b: Nat, c: Nat)
    ensures (a + b) + c == a + (b + c)
    by lia;

/// Commutativity of `Nat` multiplication.
pub law nat_mul_comm(a: Nat, b: Nat)
    ensures a * b == b * a
    by ring;

/// Associativity of `Nat` multiplication.
pub law nat_mul_assoc(a: Nat, b: Nat, c: Nat)
    ensures (a * b) * c == a * (b * c)
    by ring;

/// Left distributivity of `Nat` multiplication over addition.
pub law nat_mul_add(a: Nat, b: Nat, c: Nat)
    ensures a * (b + c) == a * b + a * c
    by ring;

// ---- Total bitwise operator laws on machine words ---------------------------------------------------

/// Commutativity of `&` on `u64`.
pub law u64_bitand_comm(a: u64, b: u64)
    ensures (a & b) == (b & a)
    by bv;

/// Associativity of `&` on `u64`.
pub law u64_bitand_assoc(a: u64, b: u64, c: u64)
    ensures ((a & b) & c) == (a & (b & c))
    by bv;

/// Idempotence of `&` on `u64`.
#[simp]
pub law u64_bitand_idem(a: u64)
    ensures (a & a) == a
    by bv;

/// Zero absorption of `&` on `u64`.
#[simp]
pub law u64_bitand_zero(a: u64)
    ensures (a & 0u64) == 0u64
    by bv;

/// All-ones identity of `&` on `u64`.
#[simp]
pub law u64_bitand_max(a: u64)
    ensures (a & u64::MAX) == a
    by bv;

/// Commutativity of `|` on `u64`.
pub law u64_bitor_comm(a: u64, b: u64)
    ensures (a | b) == (b | a)
    by bv;

/// Associativity of `|` on `u64`.
pub law u64_bitor_assoc(a: u64, b: u64, c: u64)
    ensures ((a | b) | c) == (a | (b | c))
    by bv;

/// Idempotence of `|` on `u64`.
#[simp]
pub law u64_bitor_idem(a: u64)
    ensures (a | a) == a
    by bv;

/// Zero identity of `|` on `u64`.
#[simp]
pub law u64_bitor_zero(a: u64)
    ensures (a | 0u64) == a
    by bv;

/// All-ones absorption of `|` on `u64`.
#[simp]
pub law u64_bitor_max(a: u64)
    ensures (a | u64::MAX) == u64::MAX
    by bv;

/// Commutativity of `^` on `u64`.
pub law u64_bitxor_comm(a: u64, b: u64)
    ensures (a ^ b) == (b ^ a)
    by bv;

/// Associativity of `^` on `u64`.
pub law u64_bitxor_assoc(a: u64, b: u64, c: u64)
    ensures ((a ^ b) ^ c) == (a ^ (b ^ c))
    by bv;

/// Self-cancellation of `^` on `u64`.
#[simp]
pub law u64_bitxor_self(a: u64)
    ensures (a ^ a) == 0u64
    by bv;

/// Zero identity of `^` on `u64`.
#[simp]
pub law u64_bitxor_zero(a: u64)
    ensures (a ^ 0u64) == a
    by bv;

/// Double bitwise complement on `u64`.
#[simp]
pub law u64_not_not(a: u64)
    ensures !!a == a
    by bv;

/// Bitwise De Morgan law for `&` on `u64`.
pub law u64_de_morgan_and(a: u64, b: u64)
    ensures !(a & b) == (!a | !b)
    by bv;

/// Bitwise De Morgan law for `|` on `u64`.
pub law u64_de_morgan_or(a: u64, b: u64)
    ensures !(a | b) == (!a & !b)
    by bv;

/// Self-cancellation of `^` on `u32`.
#[simp]
pub law u32_bitxor_self(a: u32)
    ensures (a ^ a) == 0u32
    by bv;

/// Double bitwise complement on `u32`.
#[simp]
pub law u32_not_not(a: u32)
    ensures !!a == a
    by bv;

/// Self-cancellation of `^` on `usize`.
#[simp]
pub law usize_bitxor_self(a: usize)
    ensures (a ^ a) == 0usize
    by bv;

/// Double bitwise complement on `usize`.
#[simp]
pub law usize_not_not(a: usize)
    ensures !!a == a
    by bv;

// ---- Range bound laws -------------------------------------------------------------------------------

/// `range_contains` on `Range<T>` agrees with `Range::contains`.
#[simp]
pub law range_bounds_contains_half_open<T: Ord>(r: Range<T>, x: T)
    ensures range_contains(&r, &x) == r.contains(&x)
    by crush([range_contains, bounds_contain, Range::start_bound, Range::end_bound, Range::contains]);

/// `range_contains` on `RangeInclusive<T>` agrees with `RangeInclusive::contains`.
#[simp]
pub law range_bounds_contains_inclusive<T: Ord>(r: RangeInclusive<T>, x: T)
    ensures range_contains(&r, &x) == r.contains(&x)
    by crush([range_contains, bounds_contain, RangeInclusive::start_bound, RangeInclusive::end_bound, RangeInclusive::contains]);
