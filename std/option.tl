//! Optional value combinators, `View` impl, and algebraic laws (`std/option.tl`).
//!
//! Re-exports `lang::option::{Option, NoneError}` (which already provides `is_some`, `is_none`,
//! `as_ref`, `unwrap`, `unwrap_or`, `unwrap_or_else`, `map`, `and_then`, `ok_or`, `ok_or_else`,
//! `take`, `replace`, `Option<&T>::copied`, and `Copy`/`Eq`/`Ord`/`Try`) and extends `Option<T>`
//! with the remaining combinators (`is_some_and`, `is_none_or`, `map_or`, `map_or_else`, `filter`,
//! `and`, `or`, `or_else`, `xor`, `zip`, `zip_with`, `inspect`, `insert`, `update_some`,
//! `with_or_insert`, `with_or_insert_with`, `take_if`, `flatten`, `transpose`, `unzip`), a `View`
//! impl, and algebraic combinator laws.

use crate::cmp::View;
use lang::copy::Copy;
use lang::fnops::FnOnce;
use lang::result::Result;
use lang::trap::unreachable;
use lang::try::{ControlFlow, Try};
use tactics_api::attrs::simp;

pub use lang::option::{NoneError, Option};

// ---- View impl --------------------------------------------------------------------------------------

impl<T: View> View for Option<T> {
    ghost type V = Option<T::V>;

    open(pub) ghost fn view(&self) -> Option<T::V> {
        match self {
            Option::Some(x) => Option::Some(x.view()),
            Option::None => Option::None,
        }
    }
}

// ---- Extended Option<T> combinators -----------------------------------------------------------------

impl<T> Option<T> {
    /// Returns `true` if `self` is `Some(x)` and `f(&x)` returns `true`.
    pub fn is_some_and<effect E, F: FnOnce(&T) -> bool with E>(&self, f: F) -> (ok: bool) with E + F::Drop
        requires match self { Option::Some(x) => f.requires(x), Option::None => true }
        ensures match self {
            Option::Some(x) => f.ensures(x, ok),
            Option::None => !ok,
        }
        exits match self { Option::Some(x) => f.exits(x), Option::None => false }
    {
        match self {
            Option::Some(x) => f(x),
            Option::None => false,
        }
    }

    /// Returns `true` if `self` is `None` or `self` is `Some(x)` and `f(&x)` returns `true`.
    pub fn is_none_or<effect E, F: FnOnce(&T) -> bool with E>(&self, f: F) -> (ok: bool) with E + F::Drop
        requires match self { Option::Some(x) => f.requires(x), Option::None => true }
        ensures match self {
            Option::Some(x) => f.ensures(x, ok),
            Option::None => ok,
        }
        exits match self { Option::Some(x) => f.exits(x), Option::None => false }
    {
        match self {
            Option::Some(x) => f(x),
            Option::None => true,
        }
    }

    /// Applies `f` to a contained `Some(x)` value (dropping `default`), or returns `default` on `None`.
    pub fn map_or<U, effect E, F: FnOnce(T) -> U with E>(
        self,
        default: U,
        f: F,
    ) -> (out: U) with E + U::Drop + F::Drop
        requires match self { Option::Some(x) => f.requires(x), Option::None => true }
        ensures match self {
            Option::Some(x) => f.ensures(x, out),
            Option::None => out == default,
        }
        exits match self { Option::Some(x) => f.exits(x), Option::None => false }
    {
        match self {
            Option::Some(x) => f(x),
            Option::None => default,
        }
    }

    /// Applies `f` to `Some(x)` or computes a default value lazily via `default()` on `None`.
    pub fn map_or_else<
        U,
        effect E1,
        effect E2,
        D: FnOnce() -> U with E1,
        F: FnOnce(T) -> U with E2,
    >(
        self,
        default: D,
        f: F,
    ) -> (out: U) with E1 + E2 + D::Drop + F::Drop
        requires match self { Option::Some(x) => f.requires(x), Option::None => default.requires() }
        ensures match self {
            Option::Some(x) => f.ensures(x, out),
            Option::None => default.ensures(out),
        }
        exits match self { Option::Some(x) => f.exits(x), Option::None => default.exits() }
    {
        match self {
            Option::Some(x) => f(x),
            Option::None => default(),
        }
    }

    /// Returns `Some(x)` if `self` is `Some(x)` and `pred(&x)` holds; otherwise drops `x` and returns `None`.
    pub fn filter<effect E, P: FnOnce(&T) -> bool with E>(
        self,
        pred: P,
    ) -> (r: Option<T>) with E + T::Drop + P::Drop
        requires match self { Option::Some(x) => pred.requires(&x), Option::None => true }
        ensures match self {
            Option::Some(x) => exists keep: bool {
                pred.ensures(&x, keep) && (r == if keep { Option::Some(x) } else { Option::None })
            },
            Option::None => r == Option::None,
        }
        exits match self { Option::Some(x) => pred.exits(&x), Option::None => false }
    {
        match self {
            Option::Some(x) => if pred(&x) { Option::Some(x) } else { Option::None },
            Option::None => Option::None,
        }
    }

    /// Returns `None` if `self` is `None` (dropping `optb`), otherwise drops `self` and returns `optb`.
    pub fn and<U>(self, optb: Option<U>) -> (r: Option<U>) with T::Drop + U::Drop
        ensures match self {
            Option::Some(_) => r == optb,
            Option::None => r == Option::None,
        }
    {
        match self {
            Option::Some(_) => optb,
            Option::None => Option::None,
        }
    }

    /// Returns `self` if it is `Some` (dropping `optb`), otherwise returns `optb`.
    pub fn or(self, optb: Option<T>) -> (r: Option<T>) with T::Drop
        ensures match self {
            Option::Some(x) => r == Option::Some(x),
            Option::None => r == optb,
        }
    {
        match self {
            Option::Some(x) => Option::Some(x),
            Option::None => optb,
        }
    }

    /// Returns `self` if it is `Some` (dropping `f`), otherwise evaluates `f()`.
    pub fn or_else<effect E, F: FnOnce() -> Option<T> with E>(
        self,
        f: F,
    ) -> (r: Option<T>) with E + F::Drop
        requires self.is_none() ==> f.requires()
        ensures match self {
            Option::Some(x) => r == Option::Some(x),
            Option::None => f.ensures(r),
        }
        exits self.is_none() && f.exits()
    {
        match self {
            Option::Some(x) => Option::Some(x),
            Option::None => f(),
        }
    }

    /// Returns `Some` iff exactly one of `self` and `optb` is `Some` (dropping both if both are `Some`).
    pub fn xor(self, optb: Option<T>) -> (r: Option<T>) with T::Drop
        ensures match (self, optb) {
            (Option::Some(a), Option::None) => r == Option::Some(a),
            (Option::None, Option::Some(b)) => r == Option::Some(b),
            _ => r == Option::None,
        }
    {
        match (self, optb) {
            (Option::Some(a), Option::None) => Option::Some(a),
            (Option::None, Option::Some(b)) => Option::Some(b),
            _ => Option::None,
        }
    }

    /// Zips `self` and `other` into `Some((a, b))` when both are `Some`, dropping any unpaired payload.
    pub fn zip<U>(self, other: Option<U>) -> (r: Option<(T, U)>) with T::Drop + U::Drop
        ensures match (self, other) {
            (Option::Some(a), Option::Some(b)) => r == Option::Some((a, b)),
            _ => r == Option::None,
        }
    {
        match (self, other) {
            (Option::Some(a), Option::Some(b)) => Option::Some((a, b)),
            _ => Option::None,
        }
    }

    /// Combines two `Some` payloads with `f(a, b)`, returning `None` and dropping unused inputs otherwise.
    pub fn zip_with<U, R, effect E, F: FnOnce(T, U) -> R with E>(
        self,
        other: Option<U>,
        f: F,
    ) -> (r: Option<R>) with E + T::Drop + U::Drop + F::Drop
        requires match (self, other) {
            (Option::Some(a), Option::Some(b)) => f.requires(a, b),
            _ => true,
        }
        ensures match (self, other, r) {
            (Option::Some(a), Option::Some(b), Option::Some(out)) => f.ensures(a, b, out),
            (Option::Some(_), Option::Some(_), Option::None) => false,
            (_, _, Option::None) => true,
            _ => false,
        }
        exits match (self, other) {
            (Option::Some(a), Option::Some(b)) => f.exits(a, b),
            _ => false,
        }
    {
        match (self, other) {
            (Option::Some(a), Option::Some(b)) => Option::Some(f(a, b)),
            _ => Option::None,
        }
    }

    /// Calls `f(&x)` on a contained `Some(x)` value for side effects and returns `self` unchanged.
    pub fn inspect<effect E, F: FnOnce(&T) -> () with E>(
        self,
        f: F,
    ) -> (r: Option<T>) with E + T::Drop + F::Drop
        requires match self { Option::Some(x) => f.requires(&x), Option::None => true }
        ensures r == self
        ensures match self { Option::Some(x) => f.ensures(&x, ()), Option::None => true }
        exits match self { Option::Some(x) => f.exits(&x), Option::None => false }
    {
        match self {
            Option::Some(x) => {
                f(&x);
                Option::Some(x)
            }
            Option::None => Option::None,
        }
    }

    /// Overwrites `*self` with `Some(value)`, dropping any previous contained value.
    pub fn insert(&mut self, value: T) with T::Drop
        ensures *self == Option::Some(value)
    {
        *self = Option::Some(value);
    }

    /// Scoped in-place mutation of a `Some` payload (replaces Rust's `Option::as_mut` under second-class `&mut`).
    pub fn update_some<R, effect E, F: FnOnce(&mut T) -> R with E>(
        &mut self,
        f: F,
    ) -> (out: Option<R>) with E + F::Drop
        requires match *self { Option::Some(x) => f.requires(x), Option::None => true }
        ensures match (*old(self), *self, out) {
            (Option::Some(x0), Option::Some(x1), Option::Some(r)) => f.ensures(x0, x1, r),
            (Option::None, Option::None, Option::None) => true,
            _ => false,
        }
        exits match (*old(self), *self) {
            (Option::Some(x0), Option::Some(x1)) => f.exits(x0, x1),
            _ => false,
        }
    {
        match self {
            Option::Some(x) => Option::Some(f(x)),
            Option::None => Option::None,
        }
    }

    /// Inserts `value` if `*self` is `None` (dropping `value` if already `Some`), then runs `f(&mut x)`.
    pub fn with_or_insert<R, effect E, F: FnOnce(&mut T) -> R with E>(
        &mut self,
        value: T,
        f: F,
    ) -> (out: R) with E + T::Drop
        requires match *self {
            Option::Some(x) => f.requires(x),
            Option::None => f.requires(value),
        }
        ensures match (*old(self), *self) {
            (Option::Some(x0), Option::Some(x1)) => f.ensures(x0, x1, out),
            (Option::None, Option::Some(x1)) => f.ensures(value, x1, out),
            _ => false,
        }
        exits match (*old(self), *self) {
            (Option::Some(x0), Option::Some(x1)) => f.exits(x0, x1),
            (Option::None, Option::Some(x1)) => f.exits(value, x1),
            _ => false,
        }
    {
        match self {
            Option::Some(x) => f(x),
            Option::None => {
                match self.replace(value) {
                    Option::None => {}
                    Option::Some(_) => unreachable(),
                }
                match self {
                    Option::Some(x) => f(x),
                    Option::None => unreachable(),
                }
            }
        }
    }

    /// Lazily inserts `init()` if `*self` is `None`, then runs `f(&mut x)` in place.
    pub fn with_or_insert_with<
        R,
        effect E1,
        effect E2,
        Init: FnOnce() -> T with E1,
        F: FnOnce(&mut T) -> R with E2,
    >(
        &mut self,
        init: Init,
        f: F,
    ) -> (out: R) with E1 + E2 + Init::Drop + F::Drop
        requires match *self {
            Option::Some(x) => f.requires(x),
            Option::None => init.requires() && forall v: T { init.ensures(v) ==> f.requires(v) },
        }
        ensures match (*old(self), *self) {
            (Option::Some(x0), Option::Some(x1)) => f.ensures(x0, x1, out),
            (Option::None, Option::Some(x1)) => exists v: T { init.ensures(v) && f.ensures(v, x1, out) },
            _ => false,
        }
        exits match (*old(self), *self) {
            (Option::Some(x0), Option::Some(x1)) => f.exits(x0, x1),
            (Option::None, Option::None) => init.exits(),
            (Option::None, Option::Some(x1)) => exists v: T { init.ensures(v) && f.exits(v, x1) },
            _ => false,
        }
    {
        match self {
            Option::Some(x) => f(x),
            Option::None => {
                let v = init();
                match self.replace(v) {
                    Option::None => {}
                    Option::Some(_) => unreachable(),
                }
                match self {
                    Option::Some(x) => f(x),
                    Option::None => unreachable(),
                }
            }
        }
    }

    /// Takes the value out of `*self` (leaving `None`) iff `*self` is `Some(x)` and `pred(&mut x)` returns `true`.
    pub fn take_if<effect E, P: FnOnce(&mut T) -> bool with E>(
        &mut self,
        pred: P,
    ) -> (taken: Option<T>) with E + P::Drop
        requires match *self { Option::Some(x) => pred.requires(x), Option::None => true }
        ensures match *old(self) {
            Option::None => *self == Option::None && taken == Option::None,
            Option::Some(x0) => exists x1: T, take_it: bool {
                pred.ensures(x0, x1, take_it)
                    && (take_it ==> (*self == Option::None && taken == Option::Some(x1)))
                    && (!take_it ==> (*self == Option::Some(x1) && taken == Option::None))
            },
        }
        exits match (*old(self), *self) {
            (Option::Some(x0), Option::Some(x1)) => pred.exits(x0, x1),
            _ => false,
        }
    {
        match self.update_some(pred) {
            Option::Some(true) => self.take(),
            _ => Option::None,
        }
    }
}

impl<T> Option<Option<T>> {
    /// Removes one level of `Option` nesting (`Some(Some(x)) -> Some(x)`, otherwise `None`).
    pub open(pub) fn flatten(self) -> (r: Option<T>)
        ensures match self {
            Option::Some(inner) => r == inner,
            Option::None => r == Option::None,
        }
    {
        match self {
            Option::Some(inner) => inner,
            Option::None => Option::None,
        }
    }
}

impl<T, E> Option<Result<T, E>> {
    /// Transposes an `Option` of a `Result` into a `Result` of an `Option`.
    pub open(pub) fn transpose(self) -> (r: Result<Option<T>, E>)
        ensures match self {
            Option::None => r == Result::Ok(Option::None),
            Option::Some(Result::Ok(v)) => r == Result::Ok(Option::Some(v)),
            Option::Some(Result::Err(e)) => r == Result::Err(e),
        }
    {
        match self {
            Option::None => Result::Ok(Option::None),
            Option::Some(Result::Ok(v)) => Result::Ok(Option::Some(v)),
            Option::Some(Result::Err(e)) => Result::Err(e),
        }
    }
}

impl<T, U> Option<(T, U)> {
    /// Unzips an `Option<(T, U)>` into a pair of `Option`s.
    pub open(pub) fn unzip(self) -> (pair: (Option<T>, Option<U>))
        ensures match self {
            Option::Some((a, b)) => pair == (Option::Some(a), Option::Some(b)),
            Option::None => pair == (Option::None, Option::None),
        }
    {
        match self {
            Option::Some((a, b)) => (Option::Some(a), Option::Some(b)),
            Option::None => (Option::None, Option::None),
        }
    }
}

// ---- Option combinator and algebraic laws -----------------------------------------------------------

/// `Option::Some(v).is_some()` is `true`.
#[simp]
pub law option_is_some_some<T>(v: T)
    ensures Option::Some(v).is_some()
    by simp([Option::is_some, Option::is_none]);

/// `Option::None.is_none()` is `true`.
#[simp]
pub law option_is_none_none<T>()
    ensures Option::<T>::None.is_none()
    by simp([Option::is_none]);

/// `Option::Some(v).unwrap() == v`.
#[simp]
pub law option_unwrap_some<T>(v: T)
    ensures Option::Some(v).unwrap() == v
    by crush([Option::unwrap::ensures(Option::Some(v)), Option::is_some]);

/// `Option::Some(v).unwrap_or(d) == v` for `Copy` payloads (empty row).
#[simp]
pub law option_unwrap_or_some<T: Copy>(v: T, d: T)
    ensures Option::Some(v).unwrap_or(d) == v
    by crush([Option::unwrap_or::ensures(Option::Some(v), d)]);

/// `Option::None.unwrap_or(d) == d` for `Copy` payloads (empty row).
#[simp]
pub law option_unwrap_or_none<T: Copy>(d: T)
    ensures Option::<T>::None.unwrap_or(d) == d
    by crush([Option::unwrap_or::ensures(Option::<T>::None, d)]);

/// `Option::Some(v).ok_or(e) == Result::Ok(v)` for `Copy` errors.
#[simp]
pub law option_ok_or_some<T, E: Copy>(v: T, e: E)
    ensures Option::Some(v).ok_or(e) == Result::Ok(v)
    by crush([Option::ok_or::ensures(Option::Some(v), e)]);

/// `Option::None.ok_or(e) == Result::Err(e)` for `Copy` errors.
#[simp]
pub law option_ok_or_none<T, E: Copy>(e: E)
    ensures Option::<T>::None.ok_or(e) == Result::Err(e)
    by crush([Option::ok_or::ensures(Option::<T>::None, e)]);

/// `Option::or` has `None` as a two-sided identity for `Copy` payloads.
#[simp]
pub law option_or_none_unit<T: Copy>(x: Option<T>)
    ensures x.or(Option::None) == x && Option::None.or(x) == x
    by crush([Option::or::ensures]);

/// `Option::or` is associative for `Copy` payloads.
pub law option_or_assoc<T: Copy>(a: Option<T>, b: Option<T>, c: Option<T>)
    ensures a.or(b).or(c) == a.or(b.or(c))
    by crush([Option::or::ensures]);

/// `Option::and` absorbs `None` on both sides for `Copy` payloads.
#[simp]
pub law option_and_none<T: Copy, U: Copy>(x: Option<T>, y: Option<U>)
    ensures Option::<T>::None.and(y) == Option::None && x.and(Option::<U>::None) == Option::None
    by crush([Option::and::ensures]);

/// `Option::xor` is commutative for `Copy` payloads.
pub law option_xor_comm<T: Copy>(a: Option<T>, b: Option<T>)
    ensures a.xor(b) == b.xor(a)
    by crush([Option::xor::ensures]);

/// `Option::xor` with `None` is the identity for `Copy` payloads.
#[simp]
pub law option_xor_none<T: Copy>(a: Option<T>)
    ensures a.xor(Option::None) == a && Option::None.xor(a) == a
    by crush([Option::xor::ensures]);

/// `Option::zip` followed by `Option::unzip` recovers both inputs when both are `Some` or both are `None`.
pub law option_zip_unzip<T: Copy, U: Copy>(a: T, b: U)
    ensures Option::Some(a).zip(Option::Some(b)).unzip() == (Option::Some(a), Option::Some(b))
    by crush([Option::zip::ensures, Option::unzip]);

/// `Option::flatten` on `Some(x)` yields `x`, and on `None` yields `None`.
#[simp]
pub law option_flatten_some<T>(x: Option<T>)
    ensures Option::Some(x).flatten() == x
    by simp([Option::flatten]);

/// `Option::as_ref` followed by `copied` is the identity for `Copy` payloads.
#[simp]
pub law option_as_ref_copied<T: Copy>(x: Option<T>)
    ensures x.as_ref().copied() == x
    by crush([Option::as_ref, Option::copied, T::copy::ensures]);

/// `Option::transpose` maps `Some(Ok(v))` to `Ok(Some(v))`.
pub law option_transpose_ok_some<T, E>(v: T)
    ensures Option::<Result<T, E>>::Some(Result::Ok(v)).transpose() == Result::Ok(Option::Some(v))
    by simp([Option::transpose]);

/// `Try::branch` on `Option::None` produces `ControlFlow::Break(NoneError)`.
#[simp]
pub law option_try_none_residual<T>()
    ensures Option::<T>::None.branch() == ControlFlow::Break(NoneError)
    by simp([<Option<T> as Try>::branch]);
