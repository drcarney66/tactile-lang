//! Comparison utilities, the `View` abstraction trait, `Rev<T>`, and total-order laws (`std/cmp.tl`).
//!
//! Re-exports `lang::cmp::{Eq, Ord}` and `lang::ordering::Ordering` alongside `View` (no implicit
//! `Sized` bound on `Self`, so unsized `[T]` and `str` implement it directly),
//! `Rev<T>`, `min`, `max`, `clamp`, `minmax`, and derived total-order laws.
//! Hand-written trait impls only (no `#[derive]` inside `std`).

use lang::copy::Copy;
use lang::fnops::{Fn, FnOnce};
use lang::marker::Sized;
use tactics_api::attrs::simp;

pub use lang::cmp::{
    Eq, Ord, eq_refl, eq_symm, eq_trans, gt_le, le_antisym, le_lt_trans, le_refl, le_total,
    le_trans, lt_irrefl, lt_le_trans, lt_trans,
};
pub use lang::ordering::{Ordering, reverse_reverse, then_assoc, then_equal_unit};

// ---- View trait -------------------------------------------------------------------------------------

/// Mathematical ghost view of a program value.
///
/// `Self` carries no implicit `Sized` bound (matching Tactile's trait `Self` rule), so unsized
/// `[T]` and `str` implement `View` directly alongside owned containers (`Vec<T>`, `String`,
/// `HashMap<K, V>`) and fixed arrays `[T; N]`.
pub trait View {
    /// Mathematical ghost representation type of `Self`.
    ghost type V;

    /// Returns the abstract ghost model value of `*self`.
    ghost fn view(&self) -> Self::V;
}

impl<T: ?Sized + View> View for &T {
    ghost type V = T::V;

    open(pub) ghost fn view(&self) -> T::V {
        (*self).view()
    }
}

// ---- Reverse-order wrapper --------------------------------------------------------------------------

/// Wrapper inverting the `Ord` total order of `T` (so sorting `Rev<T>` sorts descending).
pub struct Rev<T>(pub T);

impl<T: View> View for Rev<T> {
    ghost type V = T::V;

    open(pub) ghost fn view(&self) -> T::V {
        self.0.view()
    }
}

impl<T: Copy> Copy for Rev<T> {
    open(pub) fn copy(&self) -> (r: Rev<T>)
        ensures r == *self
    {
        Rev(self.0.copy())
    }
}

impl<T: Eq> Eq for Rev<T> {
    open(pub) fn eq(&self, other: &Rev<T>) -> (eq: bool)
        ensures eq <==> (*self == *other)
    {
        self.0.eq(&other.0)
    }

    law eq_spec(a, b) by crush([Self::eq, T::eq_spec(a.0, b.0)]);
}

impl<T: Ord> Ord for Rev<T> {
    open(pub) fn cmp(&self, other: &Rev<T>) -> (ord: Ordering)
        ensures ord == other.0.cmp(&self.0)
    {
        other.0.cmp(&self.0)
    }

    law cmp_eq(a, b) by crush([Self::cmp, T::cmp_eq(b.0, a.0)]);
    law cmp_antisym(a, b) by crush([Self::cmp, T::cmp_antisym(b.0, a.0)]);
    law cmp_trans(a, b, c) {
        T::cmp_trans(c.0, b.0, a.0) by crush([Self::cmp]);
        by crush([Self::cmp])
    }
}

impl<T> Rev<T> {
    /// Extracts the wrapped value `self.0` by move.
    pub open(pub) fn into_inner(self) -> (v: T)
        ensures v == self.0
    {
        self.0
    }
}

// ---- Pure ghost min / max / clamp specifications ----------------------------------------------------

/// Pure ghost minimum of `a` and `b` (returns `a` on tie, matching `min`).
pub open(pub) ghost fn spec_min<T: Ord>(a: T, b: T) -> T {
    if a <= b { a } else { b }
}

/// Pure ghost maximum of `a` and `b` (returns `b` on tie, matching `max`).
pub open(pub) ghost fn spec_max<T: Ord>(a: T, b: T) -> T {
    if a < b { b } else { a }
}

/// Pure ghost clamping of `x` to `[lo, hi]`.
pub open(pub) ghost fn spec_clamp<T: Ord>(x: T, lo: T, hi: T) -> T
    requires lo <= hi
{
    if x < lo { lo } else if x > hi { hi } else { x }
}

// ---- Comparison functions ---------------------------------------------------------------------------

/// Returns the smaller of `a` and `b` (`a` when `a == b`), dropping the other value.
pub fn min<T: Ord>(a: T, b: T) -> (m: T) with T::Drop
    ensures m == spec_min(a, b)
    ensures m <= a && m <= b && (m == a || m == b)
    ensures (a <= b ==> m == a) && (b < a ==> m == b)
{
    if a <= b { a } else { b }
}

/// Returns the larger of `a` and `b` (`b` when `a == b`), dropping the other value.
pub fn max<T: Ord>(a: T, b: T) -> (m: T) with T::Drop
    ensures m == spec_max(a, b)
    ensures a <= m && b <= m && (m == a || m == b)
    ensures (a <= b ==> m == b) && (b < a ==> m == a)
{
    if a < b { b } else { a }
}

/// Restricts `x` to the closed interval `[lo, hi]`, dropping the two unused arguments.
pub fn clamp<T: Ord>(x: T, lo: T, hi: T) -> (c: T) with T::Drop
    requires lo <= hi
    ensures c == spec_clamp(x, lo, hi)
    ensures lo <= c && c <= hi
    ensures (x < lo ==> c == lo) && ((lo <= x && x <= hi) ==> c == x) && (x > hi ==> c == hi)
{
    if x < lo {
        lo
    } else if x > hi {
        hi
    } else {
        x
    }
}

/// Orders `(a, b)` into `(lo, hi)` with `lo <= hi` without dropping either value.
pub fn minmax<T: Ord>(a: T, b: T) -> (pair: (T, T))
    ensures pair.0 <= pair.1
    ensures (a <= b ==> pair == (a, b)) && (b < a ==> pair == (b, a))
{
    if a <= b { (a, b) } else { (b, a) }
}

/// Returns the smaller of `a` and `b` according to a custom comparator `compare`.
pub fn min_by<T, effect E, F: FnOnce(&T, &T) -> Ordering with E>(
    a: T,
    b: T,
    compare: F,
) -> (m: T) with E + T::Drop
    requires compare.requires(&a, &b)
    ensures exists ord: Ordering {
        compare.ensures(&a, &b, ord)
            && ((ord != Ordering::Greater ==> m == a) && (ord == Ordering::Greater ==> m == b))
    }
    exits compare.exits(&a, &b)
{
    match compare(&a, &b) {
        Ordering::Less | Ordering::Equal => a,
        Ordering::Greater => b,
    }
}

/// Returns the larger of `a` and `b` according to a custom comparator `compare`.
pub fn max_by<T, effect E, F: FnOnce(&T, &T) -> Ordering with E>(
    a: T,
    b: T,
    compare: F,
) -> (m: T) with E + T::Drop
    requires compare.requires(&a, &b)
    ensures exists ord: Ordering {
        compare.ensures(&a, &b, ord)
            && ((ord == Ordering::Greater ==> m == a) && (ord != Ordering::Greater ==> m == b))
    }
    exits compare.exits(&a, &b)
{
    match compare(&a, &b) {
        Ordering::Greater => a,
        Ordering::Less | Ordering::Equal => b,
    }
}

/// Returns the element of `(a, b)` with the smaller extracted key `f(&x)`.
pub fn min_by_key<T, K: Ord, effect E, F: Fn(&T) -> K with E>(
    a: T,
    b: T,
    f: F,
) -> (m: T) with E + T::Drop + K::Drop + F::Drop
    requires f.requires(&a) && f.requires(&b)
    ensures exists ka: K, kb: K {
        f.ensures(&a, ka) && f.ensures(&b, kb)
            && ((ka <= kb ==> m == a) && (kb < ka ==> m == b))
    }
    exits f.exits(&a) || f.exits(&b)
{
    // The keys, which may borrow `a` and `b`, are dropped before either is moved out.
    let first = {
        let ka = f(&a);
        let kb = f(&b);
        ka <= kb
    };
    if first { a } else { b }
}

/// Returns the element of `(a, b)` with the larger extracted key `f(&x)`.
pub fn max_by_key<T, K: Ord, effect E, F: Fn(&T) -> K with E>(
    a: T,
    b: T,
    f: F,
) -> (m: T) with E + T::Drop + K::Drop + F::Drop
    requires f.requires(&a) && f.requires(&b)
    ensures exists ka: K, kb: K {
        f.ensures(&a, ka) && f.ensures(&b, kb)
            && ((ka <= kb ==> m == b) && (kb < ka ==> m == a))
    }
    exits f.exits(&a) || f.exits(&b)
{
    // The keys, which may borrow `a` and `b`, are dropped before either is moved out.
    let second = {
        let ka = f(&a);
        let kb = f(&b);
        ka <= kb
    };
    if second { b } else { a }
}

// ---- Total-order and min/max/clamp laws -------------------------------------------------------------

/// Strict `<` is asymmetric (`a < b ==> !(b < a)`).
pub law lt_asymm<T: ?Sized + Ord>(a: T, b: T)
    requires a < b
    ensures !(b < a)
    by crush([T::cmp_antisym(a, b), Ordering::reverse]);

/// Strict `<` is the negation of `>=`.
#[simp]
pub law lt_iff_not_ge<T: ?Sized + Ord>(a: T, b: T)
    ensures (a < b) <==> !(a >= b)
    by crush([T::cmp_antisym(a, b), Ordering::reverse]);

/// Non-strict `<=` is the negation of `>`.
#[simp]
pub law le_iff_not_gt<T: ?Sized + Ord>(a: T, b: T)
    ensures (a <= b) <==> !(a > b)
    by crush([T::cmp_antisym(a, b), Ordering::reverse]);

/// `a > b` is equivalent to `b < a`.
#[simp]
pub law gt_iff_lt<T: ?Sized + Ord>(a: T, b: T)
    ensures (a > b) <==> (b < a)
    by crush([T::cmp_antisym(a, b), Ordering::reverse]);

/// `a >= b` is equivalent to `b <= a`.
#[simp]
pub law ge_iff_le<T: ?Sized + Ord>(a: T, b: T)
    ensures (a >= b) <==> (b <= a)
    by crush([T::cmp_antisym(a, b), Ordering::reverse]);

/// Non-strict `<=` splits into strict `<` or equality `==`.
pub law le_iff_lt_or_eq<T: ?Sized + Ord>(a: T, b: T)
    ensures (a <= b) <==> (a < b || a == b)
    by then(cases(a.cmp(&b)), crush([T::cmp_eq(a, b)]));

/// Trichotomy of `Ord`: exactly one of `a < b`, `a == b`, or `b < a` holds.
pub law ord_trichotomy<T: ?Sized + Ord>(a: T, b: T)
    ensures a < b || a == b || b < a
    by then(cases(a.cmp(&b)), crush([T::cmp_eq(a, b), T::cmp_antisym(a, b), Ordering::reverse]));

/// Disequality is equivalent to `<` or `>`.
pub law ne_iff_lt_or_gt<T: ?Sized + Ord>(a: T, b: T)
    ensures (a != b) <==> (a < b || a > b)
    by then(cases(a.cmp(&b)), crush([T::cmp_eq(a, b)]));

/// `spec_min` is commutative.
pub law spec_min_comm<T: Ord>(a: T, b: T)
    ensures spec_min(a, b) == spec_min(b, a)
    by crush([spec_min, le_antisym(a, b), le_total(a, b)]);

/// `spec_max` is commutative.
pub law spec_max_comm<T: Ord>(a: T, b: T)
    ensures spec_max(a, b) == spec_max(b, a)
    by crush([spec_max, le_antisym(a, b), ord_trichotomy(a, b)]);

/// `spec_min` is associative.
pub law spec_min_assoc<T: Ord>(a: T, b: T, c: T)
    ensures spec_min(spec_min(a, b), c) == spec_min(a, spec_min(b, c))
    by crush([spec_min, le_trans, le_total, le_antisym]);

/// `spec_max` is associative.
pub law spec_max_assoc<T: Ord>(a: T, b: T, c: T)
    ensures spec_max(spec_max(a, b), c) == spec_max(a, spec_max(b, c))
    by crush([spec_max, le_trans, ord_trichotomy, le_antisym]);

/// `spec_min` is idempotent.
#[simp]
pub law spec_min_idem<T: Ord>(a: T)
    ensures spec_min(a, a) == a
    by crush([spec_min, le_refl(a)]);

/// `spec_max` is idempotent.
#[simp]
pub law spec_max_idem<T: Ord>(a: T)
    ensures spec_max(a, a) == a
    by crush([spec_max, lt_irrefl(a)]);

/// `spec_min(a, b) <= spec_max(a, b)` for all `a, b`.
pub law spec_min_le_spec_max<T: Ord>(a: T, b: T)
    ensures spec_min(a, b) <= spec_max(a, b)
    by crush([spec_min, spec_max, le_total(a, b), le_refl, lt_iff_not_ge]);

/// `spec_clamp(x, lo, hi)` equals `spec_min(spec_max(x, lo), hi)`.
pub law spec_clamp_eq_min_max<T: Ord>(x: T, lo: T, hi: T)
    requires lo <= hi
    ensures spec_clamp(x, lo, hi) == spec_min(spec_max(x, lo), hi)
    by crush([spec_clamp, spec_min, spec_max, le_trans, le_antisym, ord_trichotomy]);

/// Clamping an already in-range value is the identity.
#[simp]
pub law spec_clamp_in_range<T: Ord>(x: T, lo: T, hi: T)
    requires lo <= x && x <= hi
    ensures spec_clamp(x, lo, hi) == x
    by crush([spec_clamp, le_trans(lo, x, hi), lt_iff_not_ge, le_iff_not_gt]);

/// Clamping is idempotent.
#[simp]
pub law spec_clamp_idem<T: Ord>(x: T, lo: T, hi: T)
    requires lo <= hi
    ensures spec_clamp(spec_clamp(x, lo, hi), lo, hi) == spec_clamp(x, lo, hi)
    by crush([spec_clamp, spec_clamp_in_range, le_refl, ord_trichotomy]);

/// `min` on `Copy + Ord` types is commutative (empty effect row).
pub law min_comm<T: Copy + Ord>(a: T, b: T)
    ensures min(a, b) == min(b, a)
    by crush([min::ensures(a, b), min::ensures(b, a), spec_min_comm(a, b)]);

/// `max` on `Copy + Ord` types is commutative (empty effect row).
pub law max_comm<T: Copy + Ord>(a: T, b: T)
    ensures max(a, b) == max(b, a)
    by crush([max::ensures(a, b), max::ensures(b, a), spec_max_comm(a, b)]);

/// `min` on `Copy + Ord` types is idempotent.
#[simp]
pub law min_idem<T: Copy + Ord>(a: T)
    ensures min(a, a) == a
    by crush([min::ensures(a, a), spec_min_idem(a)]);

/// `max` on `Copy + Ord` types is idempotent.
#[simp]
pub law max_idem<T: Copy + Ord>(a: T)
    ensures max(a, a) == a
    by crush([max::ensures(a, a), spec_max_idem(a)]);

/// `min(a, b) <= max(a, b)` for all `Copy + Ord` values.
pub law min_le_max<T: Copy + Ord>(a: T, b: T)
    ensures min(a, b) <= max(a, b)
    by crush([min::ensures(a, b), max::ensures(a, b), spec_min_le_spec_max(a, b)]);

/// `clamp` on `Copy + Ord` types is idempotent.
#[simp]
pub law clamp_idem<T: Copy + Ord>(x: T, lo: T, hi: T)
    requires lo <= hi
    ensures clamp(clamp(x, lo, hi), lo, hi) == clamp(x, lo, hi)
    by crush([clamp::ensures, spec_clamp_idem(x, lo, hi)]);
