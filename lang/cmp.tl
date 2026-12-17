//! Programmable equality and total-order traits with core algebraic laws (`lang/cmp.tl`).
//! `Eq` (`#[lang("eq")]`) binds exec `==` and `!=`; `Ord` (`#[lang("ord")]`) binds `<`, `<=`, `>`, `>=`.

use crate::marker::Sized;
use crate::ordering::Ordering;

/// Decidable equality whose `eq` method agrees with kernel equality.
#[lang("eq")]
pub trait Eq {
    fn eq(&self, other: &Self) -> bool;
    law eq_spec(a: Self, b: Self) ensures a.eq(&b) <==> a == b;
}

/// Reflexivity of `Eq::eq`, derived generically from `Eq::eq_spec`.
pub law eq_refl<T: ?Sized + Eq>(a: T) ensures a.eq(&a) by crush([T::eq_spec(a, a)]);

/// Symmetry of `Eq::eq`, derived generically from `Eq::eq_spec`.
pub law eq_symm<T: ?Sized + Eq>(a: T, b: T)
    requires a.eq(&b)
    ensures b.eq(&a)
    by crush([T::eq_spec(a, b), T::eq_spec(b, a)]);

/// Transitivity of `Eq::eq`, derived generically from `Eq::eq_spec`.
pub law eq_trans<T: ?Sized + Eq>(a: T, b: T, c: T)
    requires a.eq(&b) && b.eq(&c)
    ensures a.eq(&c)
    by crush([T::eq_spec(a, b), T::eq_spec(b, c), T::eq_spec(a, c)]);

/// Total order decided by three-way `Ordering` comparison.
#[lang("ord")]
pub trait Ord: Eq {
    fn cmp(&self, other: &Self) -> Ordering;
    law cmp_eq(a: Self, b: Self) ensures a.cmp(&b) == Ordering::Equal <==> a == b;
    law cmp_antisym(a: Self, b: Self) ensures a.cmp(&b) == b.cmp(&a).reverse();
    law cmp_trans(a: Self, b: Self, c: Self)
        requires a.cmp(&b) != Ordering::Greater && b.cmp(&c) != Ordering::Greater
        ensures a.cmp(&c) != Ordering::Greater;
}

/// Non-strict `<=` is reflexive.
pub law le_refl<T: ?Sized + Ord>(a: T) ensures a <= a by crush([T::cmp_eq(a, a), eq_refl(a)]);

/// Non-strict `<=` is antisymmetric.
pub law le_antisym<T: ?Sized + Ord>(a: T, b: T)
    requires a <= b && b <= a
    ensures a == b
    by then(cases(a.cmp(&b)), crush([T::cmp_antisym(b, a), T::cmp_eq(a, b), Ordering::reverse]));

/// Non-strict `<=` is transitive.
pub law le_trans<T: ?Sized + Ord>(a: T, b: T, c: T)
    requires a <= b && b <= c
    ensures a <= c
    by T::cmp_trans(a, b, c);

/// Non-strict `<=` is total.
pub law le_total<T: ?Sized + Ord>(a: T, b: T)
    ensures a <= b || b <= a
    by then(cases(a.cmp(&b)), crush([T::cmp_antisym(b, a), Ordering::reverse]));

/// Strict `<` is irreflexive.
pub law lt_irrefl<T: ?Sized + Ord>(a: T) ensures !(a < a) by crush([T::cmp_eq(a, a)]);

/// Strict descent `a > b` implies `b <= a`.
pub law gt_le<T: ?Sized + Ord>(a: T, b: T)
    requires a > b
    ensures b <= a
    by crush([T::cmp_antisym(b, a), Ordering::reverse]);

/// Strict `<` followed by `<=` yields `<`.
pub law lt_le_trans<T: ?Sized + Ord>(a: T, b: T, c: T)
    requires a < b && b <= c
    ensures a < c
    by then(cases(a.cmp(&c)), crush([T::cmp_trans(a, b, c), T::cmp_trans(b, c, a), T::cmp_eq(a, c), T::cmp_antisym(a, b), Ordering::reverse]));

/// Non-strict `<=` followed by `<` yields `<`.
pub law le_lt_trans<T: ?Sized + Ord>(a: T, b: T, c: T)
    requires a <= b && b < c
    ensures a < c
    by then(cases(a.cmp(&c)), crush([T::cmp_trans(a, b, c), T::cmp_trans(c, a, b), T::cmp_eq(a, c), T::cmp_antisym(b, c), Ordering::reverse]));

/// Strict `<` is transitive.
pub law lt_trans<T: ?Sized + Ord>(a: T, b: T, c: T)
    requires a < b && b < c
    ensures a < c
    by then(cases(b.cmp(&c)), crush([lt_le_trans(a, b, c)]));
