//! Core `Option<T>` sum type and its `?` residual `NoneError` (`lang/option.tl`).
//! Binds `#[lang("option")]` with zero allocation and explicit `T::Drop` / `F::Drop` rows.

use crate::cmp::{Eq, Ord};
use crate::copy::Copy;
use crate::fnops::FnOnce;
use crate::ordering::Ordering;
use crate::result::Result;
use crate::trap::unreachable;

/// Optional value: either `None` (absent) or `Some(T)` (present) (`#[lang("option")]`).
#[lang("option")]
pub enum Option<T> {
    /// No value present.
    None,
    /// Present value of type `T`.
    Some(T),
}

/// Residual carried when `e?` short-circuits on `Option::None`.
pub struct NoneError;
impl Copy for NoneError { open(pub) fn copy(&self) -> (r: NoneError) ensures r == *self { NoneError } }
impl Eq for NoneError { open(pub) fn eq(&self, _other: &NoneError) -> (eq: bool) ensures eq { true } law eq_spec(a, b) by crush([Self::eq]); }
impl Ord for NoneError { open(pub) fn cmp(&self, _other: &NoneError) -> (ord: Ordering) ensures ord == Ordering::Equal { Ordering::Equal } law cmp_eq(a, b) by crush([Self::cmp]); law cmp_antisym(a, b) by crush([Self::cmp, Ordering::reverse]); law cmp_trans(a, b, c) by crush([Self::cmp]); }

impl<T> Option<T> {
    /// Whether `self` is `Some(_)`.
    pub open(pub) fn is_some(&self) -> (b: bool) ensures b <==> !self.is_none() { match self { Option::Some(_) => true, Option::None => false } }
    /// Whether `self` is `None`.
    pub open(pub) fn is_none(&self) -> (b: bool) ensures b <==> (match self { Option::None => true, Option::Some(_) => false }) { match self { Option::None => true, Option::Some(_) => false } }
    /// Converts `&Option<T>` into `Option<&T>` without moving or copying `T`.
    pub open(pub) fn as_ref(&self) -> (r: Option<&T>) ensures r.is_some() == self.is_some() { match self { Option::Some(x) => Option::Some(x), Option::None => Option::None } }

    /// Extracts the contained `T` under proof obligation `self.is_some()` (zero `trap` row).
    pub fn unwrap(self) -> (v: T) requires self.is_some() ensures self == Option::Some(v) {
        match self { Option::Some(v) => v, Option::None => unreachable() }
    }

    /// Returns the contained `T` or `default` (dropping `default` when `self` is `Some`, `with T::Drop`).
    pub fn unwrap_or(self, default: T) -> (v: T) with T::Drop
        ensures match self { Option::Some(x) => v == x, Option::None => v == default }
    { match self { Option::Some(x) => x, Option::None => default } }

    /// Returns the contained `T` or computes it from `f()` (`f` drops uncalled when `Some`, `with E + F::Drop`).
    pub fn unwrap_or_else<effect E, F: FnOnce() -> T with E>(self, f: F) -> (v: T) with E + F::Drop
        requires self.is_none() ==> f.requires()
        ensures match self { Option::Some(x) => v == x, Option::None => f.ensures(v) }
        exits self.is_none() && f.exits()
    { match self { Option::Some(x) => x, Option::None => f() } }

    /// Maps `Option<T>` to `Option<U>` by applying `f` to a present value (`f` drops when `None`).
    pub fn map<U, effect E, F: FnOnce(T) -> U with E>(self, f: F) -> (r: Option<U>) with E + F::Drop
        requires match self { Option::Some(x) => f.requires(x), Option::None => true }
        ensures match (self, r) { (Option::Some(x), Option::Some(y)) => f.ensures(x, y), (Option::None, Option::None) => true, _ => false }
        exits match self { Option::Some(x) => f.exits(x), Option::None => false }
    { match self { Option::Some(x) => Option::Some(f(x)), Option::None => Option::None } }

    /// Monadic bind over `Option`, returning `None` if `self` is `None` or `f(x)` otherwise.
    pub fn and_then<U, effect E, F: FnOnce(T) -> Option<U> with E>(self, f: F) -> (r: Option<U>) with E + F::Drop
        requires match self { Option::Some(x) => f.requires(x), Option::None => true }
        ensures match self { Option::Some(x) => f.ensures(x, r), Option::None => r.is_none() }
        exits match self { Option::Some(x) => f.exits(x), Option::None => false }
    { match self { Option::Some(x) => f(x), Option::None => Option::None } }

    /// Transforms `Option<T>` into `Result<T, E>`, mapping `Some(v)` to `Ok(v)` (`err` drops) and `None` to `Err(err)`.
    pub fn ok_or<E>(self, err: E) -> (r: Result<T, E>) with E::Drop
        ensures match self { Option::Some(v) => r == Result::Ok(v), Option::None => r == Result::Err(err) }
    { match self { Option::Some(v) => Result::Ok(v), Option::None => Result::Err(err) } }

    /// Transforms `Option<T>` into `Result<T, Err>`, evaluating `err()` only on `None`.
    pub fn ok_or_else<Err, effect E, F: FnOnce() -> Err with E>(self, err: F) -> (r: Result<T, Err>) with E + F::Drop
        requires self.is_none() ==> err.requires()
        ensures match (self, r) { (Option::Some(v), Result::Ok(out)) => out == v, (Option::None, Result::Err(e)) => err.ensures(e), _ => false }
        exits self.is_none() && err.exits()
    { match self { Option::Some(v) => Result::Ok(v), Option::None => Result::Err(err()) } }

    /// Moves the value out of `*self`, leaving `None` in its place.
    pub fn take(&mut self) -> (r: Option<T>) ensures r == *old(self) && self.is_none() { todo() }
    /// Replaces `*self` with `Some(value)`, returning the previous `Option<T>`.
    pub fn replace(&mut self, value: T) -> (prev: Option<T>) ensures prev == *old(self) && *self == Option::Some(value) { todo() }
}

impl<T: Copy> Option<&T> {
    /// Maps `Option<&T>` to `Option<T>` by copying the referenced `T`.
    pub open(pub) fn copied(self) -> (r: Option<T>)
        ensures match (self, r) { (Option::Some(x), Option::Some(y)) => y == *x, (Option::None, Option::None) => true, _ => false }
    { match self { Option::Some(x) => Option::Some(x.copy()), Option::None => Option::None } }
}

impl<T: Copy> Copy for Option<T> {
    open(pub) fn copy(&self) -> (r: Option<T>) ensures r == *self { match self { Option::None => Option::None, Option::Some(x) => Option::Some(x.copy()) } }
}
impl<T: Eq> Eq for Option<T> {
    open(pub) fn eq(&self, other: &Option<T>) -> (eq: bool) ensures eq <==> (*self == *other) {
        match (self, other) { (Option::None, Option::None) => true, (Option::Some(a), Option::Some(b)) => a.eq(b), _ => false }
    }
    law eq_spec(a, b) by crush([Self::eq, T::eq_spec]);
}
impl<T: Ord> Ord for Option<T> {
    open(pub) fn cmp(&self, other: &Option<T>) -> Ordering {
        match (self, other) { (Option::None, Option::None) => Ordering::Equal, (Option::None, Option::Some(_)) => Ordering::Less, (Option::Some(_), Option::None) => Ordering::Greater, (Option::Some(a), Option::Some(b)) => a.cmp(b) }
    }
    law cmp_eq(a, b) by crush([Self::cmp, T::cmp_eq]); law cmp_antisym(a, b) by crush([Self::cmp, T::cmp_antisym, Ordering::reverse]); law cmp_trans(a, b, c) by crush([Self::cmp, T::cmp_trans]);
}
