//! Recoverable `Result<T, E>` combinators, `View` impl, and algebraic laws (`std/result.tl`).
//!
//! Re-exports `lang::result::Result` (which already provides `is_ok`, `is_err`, `as_ref`, `ok`,
//! `err`, `unwrap`, `unwrap_err`, `unwrap_or`, `map`, `map_err`, `and_then`, and
//! `Copy`/`Eq`/`Ord`/`Try`) and extends `Result<T, E>` with the remaining combinators
//! (`is_ok_and`, `is_err_and`, `unwrap_or_else`, `map_or`, `map_or_else`, `and`, `or`, `or_else`,
//! `inspect`, `inspect_err`, `update_ok`, `update_err`, `copied`, `transpose`, `flatten`,
//! `into_ok_or_err`), a `View` impl, and algebraic combinator laws.

use crate::cmp::View;
use crate::option::Option;
use lang::copy::Copy;
use lang::fnops::FnOnce;
use lang::try::{ControlFlow, Try};
use tactics_api::attrs::simp;

pub use lang::result::Result;

// ---- View impl --------------------------------------------------------------------------------------

impl<T: View, E: View> View for Result<T, E> {
    ghost type V = Result<T::V, E::V>;

    open(pub) ghost fn view(&self) -> Result<T::V, E::V> {
        match self {
            Result::Ok(v) => Result::Ok(v.view()),
            Result::Err(e) => Result::Err(e.view()),
        }
    }
}

// ---- Extended Result<T, E> combinators --------------------------------------------------------------

impl<T, E> Result<T, E> {
    /// Returns `true` if `self` is `Ok(v)` and `f(&v)` returns `true`.
    pub fn is_ok_and<effect Eff, F: FnOnce(&T) -> bool with Eff>(
        &self,
        f: F,
    ) -> (ok: bool) with Eff + F::Drop
        requires match self { Result::Ok(v) => f.requires(v), Result::Err(_) => true }
        ensures match self {
            Result::Ok(v) => f.ensures(v, ok),
            Result::Err(_) => !ok,
        }
        exits match self { Result::Ok(v) => f.exits(v), Result::Err(_) => false }
    {
        match self {
            Result::Ok(v) => f(v),
            Result::Err(_) => false,
        }
    }

    /// Returns `true` if `self` is `Err(e)` and `f(&e)` returns `true`.
    pub fn is_err_and<effect Eff, F: FnOnce(&E) -> bool with Eff>(
        &self,
        f: F,
    ) -> (ok: bool) with Eff + F::Drop
        requires match self { Result::Err(e) => f.requires(e), Result::Ok(_) => true }
        ensures match self {
            Result::Err(e) => f.ensures(e, ok),
            Result::Ok(_) => !ok,
        }
        exits match self { Result::Err(e) => f.exits(e), Result::Ok(_) => false }
    {
        match self {
            Result::Err(e) => f(e),
            Result::Ok(_) => false,
        }
    }

    /// Returns the `Ok` value (dropping `op`) or computes a fallback from `op(e)` on `Err(e)`.
    pub fn unwrap_or_else<effect Eff, F: FnOnce(E) -> T with Eff>(
        self,
        op: F,
    ) -> (v: T) with Eff + F::Drop
        requires match self { Result::Err(e) => op.requires(e), Result::Ok(_) => true }
        ensures match self {
            Result::Ok(x) => v == x,
            Result::Err(e) => op.ensures(e, v),
        }
        exits match self { Result::Err(e) => op.exits(e), Result::Ok(_) => false }
    {
        match self {
            Result::Ok(x) => x,
            Result::Err(e) => op(e),
        }
    }

    /// Applies `f` to `Ok(v)` (dropping `default`), or drops `e` and returns `default` on `Err(e)`.
    pub fn map_or<U, effect Eff, F: FnOnce(T) -> U with Eff>(
        self,
        default: U,
        f: F,
    ) -> (out: U) with Eff + E::Drop + U::Drop + F::Drop
        requires match self { Result::Ok(v) => f.requires(v), Result::Err(_) => true }
        ensures match self {
            Result::Ok(v) => f.ensures(v, out),
            Result::Err(_) => out == default,
        }
        exits match self { Result::Ok(v) => f.exits(v), Result::Err(_) => false }
    {
        match self {
            Result::Ok(v) => f(v),
            Result::Err(_) => default,
        }
    }

    /// Applies `f` to `Ok(v)` or computes a mapped fallback via `default(e)` on `Err(e)`.
    pub fn map_or_else<
        U,
        effect E1,
        effect E2,
        D: FnOnce(E) -> U with E1,
        F: FnOnce(T) -> U with E2,
    >(
        self,
        default: D,
        f: F,
    ) -> (out: U) with E1 + E2 + D::Drop + F::Drop
        requires match self { Result::Ok(v) => f.requires(v), Result::Err(e) => default.requires(e) }
        ensures match self {
            Result::Ok(v) => f.ensures(v, out),
            Result::Err(e) => default.ensures(e, out),
        }
        exits match self { Result::Ok(v) => f.exits(v), Result::Err(e) => default.exits(e) }
    {
        match self {
            Result::Ok(v) => f(v),
            Result::Err(e) => default(e),
        }
    }

    /// Returns `res` if `self` is `Ok` (dropping `self`'s payload), otherwise drops `res` and returns `self`'s `Err`.
    pub fn and<U>(self, res: Result<U, E>) -> (r: Result<U, E>) with T::Drop + U::Drop + E::Drop
        ensures match self {
            Result::Ok(_) => r == res,
            Result::Err(e) => r == Result::Err(e),
        }
    {
        match self {
            Result::Ok(_) => res,
            Result::Err(e) => Result::Err(e),
        }
    }

    /// Returns `self`'s `Ok` (dropping `res`), otherwise drops `self`'s `Err` and returns `res`.
    pub fn or<F2>(self, res: Result<T, F2>) -> (r: Result<T, F2>) with T::Drop + E::Drop + F2::Drop
        ensures match self {
            Result::Ok(v) => r == Result::Ok(v),
            Result::Err(_) => r == res,
        }
    {
        match self {
            Result::Ok(v) => Result::Ok(v),
            Result::Err(_) => res,
        }
    }

    /// Recovers from `Err(e)` by calling `op(e)`, forwarding `Ok(v)` unchanged (dropping `op`).
    pub fn or_else<F2, effect Eff, Op: FnOnce(E) -> Result<T, F2> with Eff>(
        self,
        op: Op,
    ) -> (r: Result<T, F2>) with Eff + Op::Drop
        requires match self { Result::Err(e) => op.requires(e), Result::Ok(_) => true }
        ensures match self {
            Result::Ok(v) => r == Result::Ok(v),
            Result::Err(e) => op.ensures(e, r),
        }
        exits match self { Result::Err(e) => op.exits(e), Result::Ok(_) => false }
    {
        match self {
            Result::Ok(v) => Result::Ok(v),
            Result::Err(e) => op(e),
        }
    }

    /// Calls `f(&v)` on `Ok(v)` for side effects and returns `self` unchanged.
    pub fn inspect<effect Eff, F: FnOnce(&T) -> () with Eff>(
        self,
        f: F,
    ) -> (r: Result<T, E>) with Eff + T::Drop + F::Drop
        requires match self { Result::Ok(v) => f.requires(&v), Result::Err(_) => true }
        ensures r == self
        ensures match self { Result::Ok(v) => f.ensures(&v, ()), Result::Err(_) => true }
        exits match self { Result::Ok(v) => f.exits(&v), Result::Err(_) => false }
    {
        match self {
            Result::Ok(v) => {
                f(&v);
                Result::Ok(v)
            }
            Result::Err(e) => Result::Err(e),
        }
    }

    /// Calls `f(&e)` on `Err(e)` for side effects and returns `self` unchanged.
    pub fn inspect_err<effect Eff, F: FnOnce(&E) -> () with Eff>(
        self,
        f: F,
    ) -> (r: Result<T, E>) with Eff + E::Drop + F::Drop
        requires match self { Result::Err(e) => f.requires(&e), Result::Ok(_) => true }
        ensures r == self
        ensures match self { Result::Err(e) => f.ensures(&e, ()), Result::Ok(_) => true }
        exits match self { Result::Err(e) => f.exits(&e), Result::Ok(_) => false }
    {
        match self {
            Result::Ok(v) => Result::Ok(v),
            Result::Err(e) => {
                f(&e);
                Result::Err(e)
            }
        }
    }

    /// Scoped in-place mutation of an `Ok` payload (replaces `Result::as_mut` under second-class `&mut`).
    pub fn update_ok<R, effect Eff, F: FnOnce(&mut T) -> R with Eff>(
        &mut self,
        f: F,
    ) -> (out: Option<R>) with Eff + F::Drop
        requires match *self { Result::Ok(v) => f.requires(v), Result::Err(_) => true }
        ensures match (*old(self), *self, out) {
            (Result::Ok(v0), Result::Ok(v1), Option::Some(r)) => f.ensures(v0, v1, r),
            (Result::Err(e0), Result::Err(e1), Option::None) => e0 == e1,
            _ => false,
        }
        exits match (*old(self), *self) {
            (Result::Ok(v0), Result::Ok(v1)) => f.exits(v0, v1),
            _ => false,
        }
    {
        match self {
            Result::Ok(v) => Option::Some(f(v)),
            Result::Err(_) => Option::None,
        }
    }

    /// Scoped in-place mutation of an `Err` payload (replaces `Result::as_mut` under second-class `&mut`).
    pub fn update_err<R, effect Eff, F: FnOnce(&mut E) -> R with Eff>(
        &mut self,
        f: F,
    ) -> (out: Option<R>) with Eff + F::Drop
        requires match *self { Result::Err(e) => f.requires(e), Result::Ok(_) => true }
        ensures match (*old(self), *self, out) {
            (Result::Err(e0), Result::Err(e1), Option::Some(r)) => f.ensures(e0, e1, r),
            (Result::Ok(v0), Result::Ok(v1), Option::None) => v0 == v1,
            _ => false,
        }
        exits match (*old(self), *self) {
            (Result::Err(e0), Result::Err(e1)) => f.exits(e0, e1),
            _ => false,
        }
    {
        match self {
            Result::Err(e) => Option::Some(f(e)),
            Result::Ok(_) => Option::None,
        }
    }
}

impl<T: Copy, E> Result<&T, E> {
    /// Maps `Result<&T, E>` to `Result<T, E>` by copying the referenced `Ok` payload.
    pub open(pub) fn copied(self) -> (r: Result<T, E>)
        ensures match (self, r) {
            (Result::Ok(v), Result::Ok(u)) => u == *v,
            (Result::Err(e1), Result::Err(e2)) => e1 == e2,
            _ => false,
        }
    {
        match self {
            Result::Ok(v) => Result::Ok(v.copy()),
            Result::Err(e) => Result::Err(e),
        }
    }
}

impl<T, E> Result<Option<T>, E> {
    /// Transposes a `Result` of an `Option` into an `Option` of a `Result`.
    pub open(pub) fn transpose(self) -> (r: Option<Result<T, E>>)
        ensures match self {
            Result::Ok(Option::None) => r == Option::None,
            Result::Ok(Option::Some(v)) => r == Option::Some(Result::Ok(v)),
            Result::Err(e) => r == Option::Some(Result::Err(e)),
        }
    {
        match self {
            Result::Ok(Option::None) => Option::None,
            Result::Ok(Option::Some(v)) => Option::Some(Result::Ok(v)),
            Result::Err(e) => Option::Some(Result::Err(e)),
        }
    }
}

impl<T, E> Result<Result<T, E>, E> {
    /// Removes one level of `Result` nesting (`Ok(Ok(v)) -> Ok(v)`, `Ok(Err(e)) -> Err(e)`).
    pub open(pub) fn flatten(self) -> (r: Result<T, E>)
        ensures match self {
            Result::Ok(inner) => r == inner,
            Result::Err(e) => r == Result::Err(e),
        }
    {
        match self {
            Result::Ok(inner) => inner,
            Result::Err(e) => Result::Err(e),
        }
    }
}

impl<T> Result<T, T> {
    /// Unwraps either `Ok(v)` or `Err(v)` when both payloads share type `T`.
    pub open(pub) fn into_ok_or_err(self) -> (v: T)
        ensures match self {
            Result::Ok(x) | Result::Err(x) => v == x,
        }
    {
        match self {
            Result::Ok(x) => x,
            Result::Err(x) => x,
        }
    }
}

// ---- Result combinator and algebraic laws -----------------------------------------------------------

/// `Result::Ok(v).is_ok()` is `true`.
#[simp]
pub law result_is_ok_ok<T, E>(v: T)
    ensures Result::<T, E>::Ok(v).is_ok()
    by simp([Result::is_ok, Result::is_err]);

/// `Result::Err(e).is_err()` is `true`.
#[simp]
pub law result_is_err_err<T, E>(e: E)
    ensures Result::<T, E>::Err(e).is_err()
    by simp([Result::is_err]);

/// `Result::Ok(v).unwrap() == v`.
#[simp]
pub law result_unwrap_ok<T, E>(v: T)
    ensures Result::<T, E>::Ok(v).unwrap() == v
    by crush([Result::unwrap::ensures(Result::<T, E>::Ok(v)), Result::is_ok]);

/// `Result::Err(e).unwrap_err() == e`.
#[simp]
pub law result_unwrap_err_err<T, E>(e: E)
    ensures Result::<T, E>::Err(e).unwrap_err() == e
    by crush([Result::unwrap_err::ensures(Result::<T, E>::Err(e)), Result::is_err]);

/// `Result::Ok(v).ok() == Option::Some(v)` for `Copy` errors.
#[simp]
pub law result_ok_of_ok<T, E: Copy>(v: T)
    ensures Result::<T, E>::Ok(v).ok() == Option::Some(v)
    by crush([Result::ok::ensures(Result::<T, E>::Ok(v))]);

/// `Result::Err(e).ok() == Option::None` for `Copy` errors.
#[simp]
pub law result_ok_of_err<T, E: Copy>(e: E)
    ensures Result::<T, E>::Err(e).ok() == Option::None
    by crush([Result::ok::ensures(Result::<T, E>::Err(e))]);

/// `Result::Err(e).err() == Option::Some(e)` for `Copy` values.
#[simp]
pub law result_err_of_err<T: Copy, E>(e: E)
    ensures Result::<T, E>::Err(e).err() == Option::Some(e)
    by crush([Result::err::ensures(Result::<T, E>::Err(e))]);

/// `Result::Ok(v).err() == Option::None` for `Copy` values.
#[simp]
pub law result_err_of_ok<T: Copy, E>(v: T)
    ensures Result::<T, E>::Ok(v).err() == Option::None
    by crush([Result::err::ensures(Result::<T, E>::Ok(v))]);

/// `Result::Ok(v).unwrap_or(d) == v` for `Copy` values and errors.
#[simp]
pub law result_unwrap_or_ok<T: Copy, E: Copy>(v: T, d: T)
    ensures Result::<T, E>::Ok(v).unwrap_or(d) == v
    by crush([Result::unwrap_or::ensures(Result::<T, E>::Ok(v), d)]);

/// `Result::Err(e).unwrap_or(d) == d` for `Copy` values and errors.
#[simp]
pub law result_unwrap_or_err<T: Copy, E: Copy>(e: E, d: T)
    ensures Result::<T, E>::Err(e).unwrap_or(d) == d
    by crush([Result::unwrap_or::ensures(Result::<T, E>::Err(e), d)]);

/// `Result::ok` after `Option::ok_or` recovers the original `Option` for `Copy` errors.
pub law option_ok_or_ok_roundtrip<T, E: Copy>(x: Option<T>, e: E)
    ensures x.ok_or(e).ok() == x
    by crush([Option::ok_or::ensures(x, e), Result::ok::ensures]);

/// `Result::flatten` on `Ok(inner)` yields `inner`.
#[simp]
pub law result_flatten_ok<T, E>(inner: Result<T, E>)
    ensures Result::<Result<T, E>, E>::Ok(inner).flatten() == inner
    by simp([Result::flatten]);

/// `Result::transpose` is inverse to `Option::transpose` on `Result<Option<T>, E>`.
pub law result_transpose_roundtrip<T, E>(r: Result<Option<T>, E>)
    ensures r.transpose().transpose() == r
    by crush([Result::transpose, Option::transpose]);

/// `Option::transpose` followed by `Result::transpose` recovers the original `Option<Result<T, E>>`.
pub law option_transpose_roundtrip<T, E>(o: Option<Result<T, E>>)
    ensures o.transpose().transpose() == o
    by crush([Option::transpose, Result::transpose]);

/// `Try::branch` on `Result::Err(e)` produces `ControlFlow::Break(e)`.
#[simp]
pub law result_try_err_residual<T, E>(e: E)
    ensures Result::<T, E>::Err(e).branch() == ControlFlow::Break(e)
    by simp([<Result<T, E> as Try>::branch]);
