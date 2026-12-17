//! Core recoverable outcome `Result<T, E>` (`lang/result.tl`).
//! Binds `#[lang("result")]` with zero allocation, explicit `T::Drop` / `E::Drop` / `F::Drop` rows,
//! and `.map_err(..)` for explicit error conversion (`?` performs no implicit `From`).

use crate::cmp::{Eq, Ord};
use crate::copy::Copy;
use crate::fnops::FnOnce;
use crate::option::Option;
use crate::ordering::Ordering;
use crate::trap::unreachable;

/// Outcome of a fallible operation: `Ok(T)` on success or `Err(E)` on failure (`#[lang("result")]`).
#[lang("result")]
pub enum Result<T, E> {
    /// Success value of type `T`.
    Ok(T),
    /// Error value of type `E`.
    Err(E),
}

impl<T, E> Result<T, E> {
    /// Whether `self` is `Ok(_)`.
    pub open(pub) fn is_ok(&self) -> (b: bool) ensures b <==> !self.is_err() { match self { Result::Ok(_) => true, Result::Err(_) => false } }
    /// Whether `self` is `Err(_)`.
    pub open(pub) fn is_err(&self) -> (b: bool) ensures b <==> (match self { Result::Err(_) => true, Result::Ok(_) => false }) { match self { Result::Err(_) => true, Result::Ok(_) => false } }
    /// Borrows the `Ok` or `Err` payload of `self` without moving or copying.
    pub open(pub) fn as_ref(&self) -> (r: Result<&T, &E>) ensures r.is_ok() == self.is_ok() { match self { Result::Ok(v) => Result::Ok(v), Result::Err(e) => Result::Err(e) } }

    /// Converts `Result<T, E>` into `Option<T>`, dropping `E` when `Err` (`with E::Drop`).
    pub fn ok(self) -> (r: Option<T>) with E::Drop
        ensures match self { Result::Ok(v) => r == Option::Some(v), Result::Err(_) => r == Option::None }
    { match self { Result::Ok(v) => Option::Some(v), Result::Err(_) => Option::None } }

    /// Converts `Result<T, E>` into `Option<E>`, dropping `T` when `Ok` (`with T::Drop`).
    pub fn err(self) -> (r: Option<E>) with T::Drop
        ensures match self { Result::Err(e) => r == Option::Some(e), Result::Ok(_) => r == Option::None }
    { match self { Result::Err(e) => Option::Some(e), Result::Ok(_) => Option::None } }

    /// Extracts the `Ok(T)` payload under proof obligation `self.is_ok()` (zero `trap` row).
    pub fn unwrap(self) -> (v: T) requires self.is_ok() ensures self == Result::Ok(v) { match self { Result::Ok(v) => v, Result::Err(_) => unreachable() } }
    /// Extracts the `Err(E)` payload under proof obligation `self.is_err()` (zero `trap` row).
    pub fn unwrap_err(self) -> (e: E) requires self.is_err() ensures self == Result::Err(e) { match self { Result::Err(e) => e, Result::Ok(_) => unreachable() } }

    /// Returns the `Ok` value or `default` (dropping `default` on `Ok` and `e` on `Err`).
    pub fn unwrap_or(self, default: T) -> (v: T) with T::Drop + E::Drop
        ensures match self { Result::Ok(x) => v == x, Result::Err(_) => v == default }
    { match self { Result::Ok(x) => x, Result::Err(_) => default } }

    /// Maps `Result<T, E>` to `Result<U, E>` by applying `f` to `Ok(v)` (`f` drops uncalled on `Err`).
    pub fn map<U, effect Eff, F: FnOnce(T) -> U with Eff>(self, f: F) -> (r: Result<U, E>) with Eff + F::Drop
        requires match self { Result::Ok(v) => f.requires(v), Result::Err(_) => true }
        ensures match (self, r) { (Result::Ok(v), Result::Ok(u)) => f.ensures(v, u), (Result::Err(e1), Result::Err(e2)) => e1 == e2, _ => false }
        exits match self { Result::Ok(v) => f.exits(v), Result::Err(_) => false }
    { match self { Result::Ok(v) => Result::Ok(f(v)), Result::Err(e) => Result::Err(e) } }

    /// Maps `Result<T, E>` to `Result<T, F2>` by applying `op` to `Err(e)` (explicit error conversion before `?`).
    pub fn map_err<F2, effect Eff, Op: FnOnce(E) -> F2 with Eff>(self, op: Op) -> (r: Result<T, F2>) with Eff + Op::Drop
        requires match self { Result::Err(e) => op.requires(e), Result::Ok(_) => true }
        ensures match (self, r) { (Result::Ok(v1), Result::Ok(v2)) => v1 == v2, (Result::Err(e), Result::Err(e2)) => op.ensures(e, e2), _ => false }
        exits match self { Result::Err(e) => op.exits(e), Result::Ok(_) => false }
    { match self { Result::Ok(v) => Result::Ok(v), Result::Err(e) => Result::Err(op(e)) } }

    /// Monadic bind over `Result<T, E>`, forwarding `Err(e)` unchanged.
    pub fn and_then<U, effect Eff, F: FnOnce(T) -> Result<U, E> with Eff>(self, f: F) -> (r: Result<U, E>) with Eff + F::Drop
        requires match self { Result::Ok(v) => f.requires(v), Result::Err(_) => true }
        ensures match self { Result::Ok(v) => f.ensures(v, r), Result::Err(e) => r == Result::Err(e) }
        exits match self { Result::Ok(v) => f.exits(v), Result::Err(_) => false }
    { match self { Result::Ok(v) => f(v), Result::Err(e) => Result::Err(e) } }
}

impl<T: Copy, E: Copy> Copy for Result<T, E> {
    open(pub) fn copy(&self) -> (r: Result<T, E>) ensures r == *self { match self { Result::Ok(v) => Result::Ok(v.copy()), Result::Err(e) => Result::Err(e.copy()) } }
}
impl<T: Eq, E: Eq> Eq for Result<T, E> {
    open(pub) fn eq(&self, other: &Result<T, E>) -> (eq: bool) ensures eq <==> (*self == *other) {
        match (self, other) { (Result::Ok(a), Result::Ok(b)) => a.eq(b), (Result::Err(a), Result::Err(b)) => a.eq(b), _ => false }
    }
    law eq_spec(a, b) by crush([Self::eq, T::eq_spec, E::eq_spec]);
}
impl<T: Ord, E: Ord> Ord for Result<T, E> {
    open(pub) fn cmp(&self, other: &Result<T, E>) -> Ordering {
        match (self, other) { (Result::Ok(a), Result::Ok(b)) => a.cmp(b), (Result::Ok(_), Result::Err(_)) => Ordering::Less, (Result::Err(_), Result::Ok(_)) => Ordering::Greater, (Result::Err(a), Result::Err(b)) => a.cmp(b) }
    }
    law cmp_eq(a, b) by crush([Self::cmp, T::cmp_eq, E::cmp_eq]); law cmp_antisym(a, b) by crush([Self::cmp, T::cmp_antisym, E::cmp_antisym, Ordering::reverse]); law cmp_trans(a, b, c) by crush([Self::cmp, T::cmp_trans, E::cmp_trans]);
}
