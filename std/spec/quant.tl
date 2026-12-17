//! Decidable bounded quantifiers, range splitting/extension, and `Prop` bridge laws (`std/spec/quant.tl`).
//!
//! Backs `forall i in a..b { p(i) }` and `exists i in a..b { p(i) }` (`bool` in both exec and
//! ghost modes) with total recursive range definitions, splitting, left/right range extension,
//! De Morgan dualities, congruence/monotonicity, and exact `Prop` bridge laws to unbounded
//! kernel quantifiers.

use lang::ghost_num::{Int, Nat};
use lang::int::usize;
use lang::seq::Seq;
use tactics_api::attrs::{elim, simp};

/// Total decidable bounded universal quantifier over natural half-open interval `[a, b)`.
pub open(pub) ghost fn forall_range(a: Nat, b: Nat, p: ghost fn(Nat) -> bool) -> bool
    decreases b.saturating_sub(a)
{
    if a >= b { true } else { p(a) && forall_range(a + 1, b, p) }
}

/// Total decidable bounded existential quantifier over natural half-open interval `[a, b)`.
pub open(pub) ghost fn exists_range(a: Nat, b: Nat, p: ghost fn(Nat) -> bool) -> bool
    decreases b.saturating_sub(a)
{
    if a >= b { false } else { p(a) || exists_range(a + 1, b, p) }
}

/// Total decidable bounded universal quantifier over exact `Int` half-open interval `[a, b)`.
pub open(pub) ghost fn forall_int_range(a: Int, b: Int, p: ghost fn(Int) -> bool) -> bool
    decreases if a < b { b - a } else { 0 }
{
    if a >= b { true } else { p(a) && forall_int_range(a + 1, b, p) }
}

/// Total decidable bounded existential quantifier over exact `Int` half-open interval `[a, b)`.
pub open(pub) ghost fn exists_int_range(a: Int, b: Int, p: ghost fn(Int) -> bool) -> bool
    decreases if a < b { b - a } else { 0 }
{
    if a >= b { false } else { p(a) || exists_int_range(a + 1, b, p) }
}

/// Total decidable bounded universal quantifier over all elements of `s: Seq<T>`.
pub open(pub) ghost fn forall_seq<T>(s: Seq<T>, p: ghost fn(T) -> bool) -> bool {
    forall_range(0, s.len(), |i| i < s.len() ==> p(s.index_at(i)))
}

/// Total decidable bounded existential quantifier over all elements of `s: Seq<T>`.
pub open(pub) ghost fn exists_seq<T>(s: Seq<T>, p: ghost fn(T) -> bool) -> bool {
    exists_range(0, s.len(), |i| i < s.len() && p(s.index_at(i)))
}

// ---- Nat range base, extension, splitting, and Prop bridges -----------------------------------------

/// Empty `Nat` range makes `forall_range` vacuously `true`.
#[simp]
pub law forall_range_empty(a: Nat, b: Nat, p: ghost fn(Nat) -> bool)
    requires a >= b
    ensures forall_range(a, b, p)
    by simp([forall_range]);

/// Empty `Nat` range makes `exists_range` `false`.
#[simp]
pub law exists_range_empty(a: Nat, b: Nat, p: ghost fn(Nat) -> bool)
    requires a >= b
    ensures !exists_range(a, b, p)
    by simp([exists_range]);

/// Singleton `Nat` range `[a, a + 1)` reduces `forall_range` to `p(a)`.
#[simp]
pub law forall_range_singleton(a: Nat, p: ghost fn(Nat) -> bool)
    ensures forall_range(a, a + 1, p) == p(a)
    by crush([forall_range]);

/// Singleton `Nat` range `[a, a + 1)` reduces `exists_range` to `p(a)`.
#[simp]
pub law exists_range_singleton(a: Nat, p: ghost fn(Nat) -> bool)
    ensures exists_range(a, a + 1, p) == p(a)
    by crush([exists_range]);

/// Left peeling of `forall_range(a, b, p)` when `a < b`.
pub law forall_range_step_left(a: Nat, b: Nat, p: ghost fn(Nat) -> bool)
    requires a < b
    ensures forall_range(a, b, p) == (p(a) && forall_range(a + 1, b, p))
    by simp([forall_range]);

/// Left peeling of `exists_range(a, b, p)` when `a < b`.
pub law exists_range_step_left(a: Nat, b: Nat, p: ghost fn(Nat) -> bool)
    requires a < b
    ensures exists_range(a, b, p) == (p(a) || exists_range(a + 1, b, p))
    by simp([exists_range]);

/// Right range extension of `forall_range`: `[a, b + 1)` splits into `[a, b)` and `p(b)`.
pub law forall_range_step_right(a: Nat, b: Nat, p: ghost fn(Nat) -> bool)
    requires a <= b
    ensures forall_range(a, b + 1, p) == (forall_range(a, b, p) && p(b))
    decreases b.saturating_sub(a)
{
    if a == b {
        by crush([forall_range])
    } else {
        forall_range_step_right(a + 1, b, p);
        by crush([forall_range])
    }
}

/// Right range extension of `exists_range`: `[a, b + 1)` splits into `[a, b)` or `p(b)`.
pub law exists_range_step_right(a: Nat, b: Nat, p: ghost fn(Nat) -> bool)
    requires a <= b
    ensures exists_range(a, b + 1, p) == (exists_range(a, b, p) || p(b))
    decreases b.saturating_sub(a)
{
    if a == b {
        by crush([exists_range])
    } else {
        exists_range_step_right(a + 1, b, p);
        by crush([exists_range])
    }
}

/// Splitting `forall_range(a, b, p)` at any midpoint `a <= mid <= b`.
pub law forall_range_split(a: Nat, mid: Nat, b: Nat, p: ghost fn(Nat) -> bool)
    requires a <= mid && mid <= b
    ensures forall_range(a, b, p) == (forall_range(a, mid, p) && forall_range(mid, b, p))
    decreases mid.saturating_sub(a)
{
    if a == mid {
        by crush([forall_range])
    } else {
        forall_range_split(a + 1, mid, b, p);
        by crush([forall_range])
    }
}

/// Splitting `exists_range(a, b, p)` at any midpoint `a <= mid <= b`.
pub law exists_range_split(a: Nat, mid: Nat, b: Nat, p: ghost fn(Nat) -> bool)
    requires a <= mid && mid <= b
    ensures exists_range(a, b, p) == (exists_range(a, mid, p) || exists_range(mid, b, p))
    decreases mid.saturating_sub(a)
{
    if a == mid {
        by crush([exists_range])
    } else {
        exists_range_split(a + 1, mid, b, p);
        by crush([exists_range])
    }
}

/// `Prop` bridge for `forall_range`: decidable `bool` quantifier iff kernel `forall i: Nat`.
pub law forall_range_iff_prop(a: Nat, b: Nat, p: ghost fn(Nat) -> bool)
    ensures forall_range(a, b, p) <==> forall i: Nat { (a <= i && i < b) ==> p(i) }
    decreases b.saturating_sub(a)
{
    if a >= b {
        by crush([forall_range])
    } else {
        forall_range_iff_prop(a + 1, b, p);
        by crush([forall_range])
    }
}

/// `Prop` bridge for `exists_range`: decidable `bool` quantifier iff kernel `exists i: Nat`.
pub law exists_range_iff_prop(a: Nat, b: Nat, p: ghost fn(Nat) -> bool)
    ensures exists_range(a, b, p) <==> exists i: Nat { a <= i && i < b && p(i) }
    decreases b.saturating_sub(a)
{
    if a >= b {
        by crush([exists_range])
    } else {
        exists_range_iff_prop(a + 1, b, p);
        by crush([exists_range])
    }
}

/// Pointwise elimination of `forall_range(a, b, p)` at any index `a <= i < b`.
#[elim]
pub law forall_range_elim(a: Nat, b: Nat, p: ghost fn(Nat) -> bool, i: Nat)
    requires forall_range(a, b, p) && a <= i && i < b
    ensures p(i)
    by crush([forall_range_iff_prop(a, b, p)]);

/// Witness introduction for `exists_range(a, b, p)` from `a <= i < b` and `p(i)`.
pub law exists_range_intro(a: Nat, b: Nat, p: ghost fn(Nat) -> bool, i: Nat)
    requires a <= i && i < b && p(i)
    ensures exists_range(a, b, p)
    by crush([exists_range_iff_prop(a, b, p)]);

/// Restricting `forall_range` to any subinterval `[lo, hi) ⊆ [a, b)`.
pub law forall_range_subrange(a: Nat, lo: Nat, hi: Nat, b: Nat, p: ghost fn(Nat) -> bool)
    requires a <= lo && hi <= b && forall_range(a, b, p)
    ensures forall_range(lo, hi, p)
    by crush([forall_range_iff_prop]);

/// Widening `exists_range` from any subinterval `[lo, hi) ⊆ [a, b)`.
pub law exists_range_widen(a: Nat, lo: Nat, hi: Nat, b: Nat, p: ghost fn(Nat) -> bool)
    requires a <= lo && hi <= b && exists_range(lo, hi, p)
    ensures exists_range(a, b, p)
    by crush([exists_range_iff_prop]);

/// De Morgan duality: negating `forall_range` yields `exists_range` of the negated predicate.
#[simp]
pub law not_forall_range(a: Nat, b: Nat, p: ghost fn(Nat) -> bool)
    ensures !forall_range(a, b, p) == exists_range(a, b, |i| !p(i))
    decreases b.saturating_sub(a)
{
    if a >= b {
        by simp([forall_range, exists_range])
    } else {
        not_forall_range(a + 1, b, p);
        by crush([forall_range, exists_range])
    }
}

/// De Morgan duality: negating `exists_range` yields `forall_range` of the negated predicate.
#[simp]
pub law not_exists_range(a: Nat, b: Nat, p: ghost fn(Nat) -> bool)
    ensures !exists_range(a, b, p) == forall_range(a, b, |i| !p(i))
    decreases b.saturating_sub(a)
{
    if a >= b {
        by simp([forall_range, exists_range])
    } else {
        not_exists_range(a + 1, b, p);
        by crush([forall_range, exists_range])
    }
}

/// Extensional congruence of `forall_range` over pointwise-equal predicates on `[a, b)`.
pub law forall_range_congr(a: Nat, b: Nat, p: ghost fn(Nat) -> bool, q: ghost fn(Nat) -> bool)
    requires forall i: Nat { (a <= i && i < b) ==> p(i) == q(i) }
    ensures forall_range(a, b, p) == forall_range(a, b, q)
    by crush([forall_range_iff_prop]);

/// Extensional congruence of `exists_range` over pointwise-equal predicates on `[a, b)`.
pub law exists_range_congr(a: Nat, b: Nat, p: ghost fn(Nat) -> bool, q: ghost fn(Nat) -> bool)
    requires forall i: Nat { (a <= i && i < b) ==> p(i) == q(i) }
    ensures exists_range(a, b, p) == exists_range(a, b, q)
    by crush([exists_range_iff_prop]);

/// Pointwise monotonicity of `forall_range`.
pub law forall_range_mono(a: Nat, b: Nat, p: ghost fn(Nat) -> bool, q: ghost fn(Nat) -> bool)
    requires forall_range(a, b, p)
    requires forall i: Nat { (a <= i && i < b && p(i)) ==> q(i) }
    ensures forall_range(a, b, q)
    by crush([forall_range_iff_prop]);

/// Index shifting for `forall_range`: `[a + k, b + k)` shifts to `[a, b)`.
pub law forall_range_shift(a: Nat, b: Nat, k: Nat, p: ghost fn(Nat) -> bool)
    ensures forall_range(a + k, b + k, p) == forall_range(a, b, |i| p(i + k))
    decreases b.saturating_sub(a)
{
    if a >= b {
        by crush([forall_range])
    } else {
        forall_range_shift(a + 1, b, k, p);
        by crush([forall_range])
    }
}

/// Index shifting for `exists_range`: `[a + k, b + k)` shifts to `[a, b)`.
pub law exists_range_shift(a: Nat, b: Nat, k: Nat, p: ghost fn(Nat) -> bool)
    ensures exists_range(a + k, b + k, p) == exists_range(a, b, |i| p(i + k))
    decreases b.saturating_sub(a)
{
    if a >= b {
        by crush([exists_range])
    } else {
        exists_range_shift(a + 1, b, k, p);
        by crush([exists_range])
    }
}

// ---- Surface `forall i in a..b { p(i) }` / `exists i in a..b { p(i) }` bridges ----------------------

/// Bridges surface bounded `forall i in a..b { p(i) }` (`Nat`) to `Prop` quantification.
#[simp]
pub law forall_in_range_iff_prop(a: Nat, b: Nat, p: ghost fn(Nat) -> bool)
    ensures (forall i in a..b { p(i) }) <==> forall i: Nat { (a <= i && i < b) ==> p(i) }
    by crush([forall_range_iff_prop]);

/// Bridges surface bounded `exists i in a..b { p(i) }` (`Nat`) to `Prop` quantification.
#[simp]
pub law exists_in_range_iff_prop(a: Nat, b: Nat, p: ghost fn(Nat) -> bool)
    ensures (exists i in a..b { p(i) }) <==> exists i: Nat { a <= i && i < b && p(i) }
    by crush([exists_range_iff_prop]);

/// Splitting surface `forall i in a..b { p(i) }` at midpoint `mid`.
pub law forall_in_range_split(a: Nat, mid: Nat, b: Nat, p: ghost fn(Nat) -> bool)
    requires a <= mid && mid <= b
    ensures (forall i in a..b { p(i) })
        == ((forall i in a..mid { p(i) }) && (forall i in mid..b { p(i) }))
    by crush([forall_in_range_iff_prop, forall_range_split]);

/// Splitting surface `exists i in a..b { p(i) }` at midpoint `mid`.
pub law exists_in_range_split(a: Nat, mid: Nat, b: Nat, p: ghost fn(Nat) -> bool)
    requires a <= mid && mid <= b
    ensures (exists i in a..b { p(i) })
        == ((exists i in a..mid { p(i) }) || (exists i in mid..b { p(i) }))
    by crush([exists_in_range_iff_prop, exists_range_split]);

/// Extending surface `forall i in a..b { p(i) }` by one step on the right.
pub law forall_in_range_extend(a: Nat, b: Nat, p: ghost fn(Nat) -> bool)
    requires a <= b
    ensures (forall i in a..(b + 1) { p(i) }) == ((forall i in a..b { p(i) }) && p(b))
    by crush([forall_in_range_iff_prop, forall_range_step_right]);

/// Extending surface `exists i in a..b { p(i) }` by one step on the right.
pub law exists_in_range_extend(a: Nat, b: Nat, p: ghost fn(Nat) -> bool)
    requires a <= b
    ensures (exists i in a..(b + 1) { p(i) }) == ((exists i in a..b { p(i) }) || p(b))
    by crush([exists_in_range_iff_prop, exists_range_step_right]);

/// Bridges surface `usize` range `forall i in a..b { p(i) }` to `Prop` quantification.
#[simp]
pub law forall_in_usize_range_iff_prop(a: usize, b: usize, p: ghost fn(usize) -> bool)
    ensures (forall i in a..b { p(i) }) <==> forall i: usize { (a <= i && i < b) ==> p(i) }
    by crush([forall_range_iff_prop]);

/// Bridges surface `usize` range `exists i in a..b { p(i) }` to `Prop` quantification.
#[simp]
pub law exists_in_usize_range_iff_prop(a: usize, b: usize, p: ghost fn(usize) -> bool)
    ensures (exists i in a..b { p(i) }) <==> exists i: usize { a <= i && i < b && p(i) }
    by crush([exists_range_iff_prop]);

/// Splitting surface `usize` range `forall i in a..b { p(i) }` at `mid`.
pub law forall_in_usize_range_split(a: usize, mid: usize, b: usize, p: ghost fn(usize) -> bool)
    requires a <= mid && mid <= b
    ensures (forall i in a..b { p(i) })
        == ((forall i in a..mid { p(i) }) && (forall i in mid..b { p(i) }))
    by crush([forall_in_usize_range_iff_prop]);

/// Extending surface `usize` range `forall i in a..b { p(i) }` by one step on the right.
pub law forall_in_usize_range_extend(a: usize, b: usize, p: ghost fn(usize) -> bool)
    requires a <= b && (b as Int) < (usize::MAX as Int)
    ensures (forall i in a..usize::narrow(b + 1) { p(i) }) == ((forall i in a..b { p(i) }) && p(b))
    by crush([forall_in_usize_range_iff_prop]);

/// Splitting surface `usize` range `exists i in a..b { p(i) }` at `mid`.
pub law exists_in_usize_range_split(a: usize, mid: usize, b: usize, p: ghost fn(usize) -> bool)
    requires a <= mid && mid <= b
    ensures (exists i in a..b { p(i) })
        == ((exists i in a..mid { p(i) }) || (exists i in mid..b { p(i) }))
    by crush([exists_in_usize_range_iff_prop]);

/// Extending surface `usize` range `exists i in a..b { p(i) }` by one step on the right.
pub law exists_in_usize_range_extend(a: usize, b: usize, p: ghost fn(usize) -> bool)
    requires a <= b && (b as Int) < (usize::MAX as Int)
    ensures (exists i in a..usize::narrow(b + 1) { p(i) }) == ((exists i in a..b { p(i) }) || p(b))
    by crush([exists_in_usize_range_iff_prop]);

// ---- Exact `Int` range bridges, extension, and splitting --------------------------------------------

/// `Prop` bridge for `forall_int_range`.
pub law forall_int_range_iff_prop(a: Int, b: Int, p: ghost fn(Int) -> bool)
    ensures forall_int_range(a, b, p) <==> forall i: Int { (a <= i && i < b) ==> p(i) }
    decreases if a < b { b - a } else { 0 }
{
    if a >= b {
        by crush([forall_int_range])
    } else {
        forall_int_range_iff_prop(a + 1, b, p);
        by crush([forall_int_range])
    }
}

/// `Prop` bridge for `exists_int_range`.
pub law exists_int_range_iff_prop(a: Int, b: Int, p: ghost fn(Int) -> bool)
    ensures exists_int_range(a, b, p) <==> exists i: Int { a <= i && i < b && p(i) }
    decreases if a < b { b - a } else { 0 }
{
    if a >= b {
        by crush([exists_int_range])
    } else {
        exists_int_range_iff_prop(a + 1, b, p);
        by crush([exists_int_range])
    }
}

/// Splitting `forall_int_range(a, b, p)` at midpoint `mid`.
pub law forall_int_range_split(a: Int, mid: Int, b: Int, p: ghost fn(Int) -> bool)
    requires a <= mid && mid <= b
    ensures forall_int_range(a, b, p) == (forall_int_range(a, mid, p) && forall_int_range(mid, b, p))
    by crush([forall_int_range_iff_prop]);

/// Splitting `exists_int_range(a, b, p)` at midpoint `mid`.
pub law exists_int_range_split(a: Int, mid: Int, b: Int, p: ghost fn(Int) -> bool)
    requires a <= mid && mid <= b
    ensures exists_int_range(a, b, p) == (exists_int_range(a, mid, p) || exists_int_range(mid, b, p))
    by crush([exists_int_range_iff_prop]);

/// Right extension of `forall_int_range` by one element.
pub law forall_int_range_step_right(a: Int, b: Int, p: ghost fn(Int) -> bool)
    requires a <= b
    ensures forall_int_range(a, b + 1, p) == (forall_int_range(a, b, p) && p(b))
    by crush([forall_int_range_iff_prop]);

/// Right extension of `exists_int_range` by one element.
pub law exists_int_range_step_right(a: Int, b: Int, p: ghost fn(Int) -> bool)
    requires a <= b
    ensures exists_int_range(a, b + 1, p) == (exists_int_range(a, b, p) || p(b))
    by crush([exists_int_range_iff_prop]);

// ---- Sequence bounded quantifier bridges ------------------------------------------------------------

/// `Prop` bridge for `forall_seq`.
#[simp]
pub law forall_seq_iff_prop<T>(s: Seq<T>, p: ghost fn(T) -> bool)
    ensures forall_seq(s, p) <==> forall i: Nat { i < s.len() ==> p(s.index_at(i)) }
    by crush([forall_seq, forall_range_iff_prop]);

/// `Prop` bridge for `exists_seq`.
#[simp]
pub law exists_seq_iff_prop<T>(s: Seq<T>, p: ghost fn(T) -> bool)
    ensures exists_seq(s, p) <==> exists i: Nat { i < s.len() && p(s.index_at(i)) }
    by crush([exists_seq, exists_range_iff_prop]);

/// `forall_seq` distributes over `++`.
#[simp]
pub law forall_seq_append<T>(a: Seq<T>, b: Seq<T>, p: ghost fn(T) -> bool)
    ensures forall_seq(a ++ b, p) == (forall_seq(a, p) && forall_seq(b, p))
    by crush([forall_seq_iff_prop, Seq::len_append]);

/// `exists_seq` distributes over `++`.
#[simp]
pub law exists_seq_append<T>(a: Seq<T>, b: Seq<T>, p: ghost fn(T) -> bool)
    ensures exists_seq(a ++ b, p) == (exists_seq(a, p) || exists_seq(b, p))
    by crush([exists_seq_iff_prop, Seq::len_append]);

/// `forall_seq` on `s.push(x)`.
#[simp]
pub law forall_seq_push<T>(s: Seq<T>, x: T, p: ghost fn(T) -> bool)
    ensures forall_seq(s.push(x), p) == (forall_seq(s, p) && p(x))
    by crush([forall_seq_iff_prop, Seq::push]);

/// `exists_seq` on `s.push(x)`.
#[simp]
pub law exists_seq_push<T>(s: Seq<T>, x: T, p: ghost fn(T) -> bool)
    ensures exists_seq(s.push(x), p) == (exists_seq(s, p) || p(x))
    by crush([exists_seq_iff_prop, Seq::push]);
