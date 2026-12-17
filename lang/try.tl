//! Question-mark `?` branching, residual conversion, and `ControlFlow` (`lang/try.tl`).
//! Postfix `e?` returns `Try::from_residual(r)` early when the innermost `fn` or closure result
//! implements `Try`, and performs `Fail::fail(r)` otherwise.

use crate::cmp::Eq;
use crate::copy::Copy;
use crate::option::Option;
use crate::result::Result;

pub use crate::option::NoneError;

/// Two-arm branching outcome used by `Try::branch` and short-circuiting traversals.
pub enum ControlFlow<B, C = ()> {
    /// Normal continuation value.
    Continue(C),
    /// Early-exit residual or break payload.
    Break(B),
}

impl<B: Copy, C: Copy> Copy for ControlFlow<B, C> {
    open(pub) fn copy(&self) -> ControlFlow<B, C> {
        match self {
            ControlFlow::Continue(c) => ControlFlow::Continue(c.copy()),
            ControlFlow::Break(b) => ControlFlow::Break(b.copy()),
        }
    }
}

impl<B: Eq, C: Eq> Eq for ControlFlow<B, C> {
    open(pub) fn eq(&self, other: &ControlFlow<B, C>) -> bool {
        match (self, other) {
            (ControlFlow::Continue(a), ControlFlow::Continue(b)) => *a == *b,
            (ControlFlow::Break(a), ControlFlow::Break(b)) => *a == *b,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([ControlFlow::eq]);
}

impl<B, C> ControlFlow<B, C> {
    /// Returns `true` when `*self` is `ControlFlow::Continue(_)`.
    pub open(pub) fn is_continue(&self) -> (cont: bool)
        ensures cont == match *self { ControlFlow::Continue(_) => true, ControlFlow::Break(_) => false }
    {
        match self { ControlFlow::Continue(_) => true, ControlFlow::Break(_) => false }
    }

    /// Returns `true` when `*self` is `ControlFlow::Break(_)`.
    pub open(pub) fn is_break(&self) -> (brk: bool)
        ensures brk == match *self { ControlFlow::Continue(_) => false, ControlFlow::Break(_) => true }
    {
        match self { ControlFlow::Continue(_) => false, ControlFlow::Break(_) => true }
    }
}

/// Carrier types supporting `?` decomposition into output vs residual (`#[lang("try")]`).
#[lang("try")]
pub trait Try {
    /// Value unwrapped on the `ControlFlow::Continue` path of `e?`.
    type Output;
    /// Early-exit payload propagated on the `ControlFlow::Break` path of `e?`.
    type Residual;
    /// Wraps a normal `Output` value into `Self`.
    fn from_output(output: Self::Output) -> Self;
    /// Reconstructs `Self` from an early-exit `Residual`.
    fn from_residual(residual: Self::Residual) -> Self;
    /// Splits `self` into `Continue(output)` or `Break(residual)`.
    fn branch(self) -> ControlFlow<Self::Residual, Self::Output>;
    /// Branching `from_output(o)` continues with `o`.
    law branch_from_output(o: Self::Output) ensures Self::from_output(o).branch() == ControlFlow::Continue(o);
    /// Branching `from_residual(r)` breaks with `r`.
    law branch_from_residual(r: Self::Residual) ensures Self::from_residual(r).branch() == ControlFlow::Break(r);
    /// Reconstructing from either `branch` arm recovers `x`.
    law branch_roundtrip(x: Self)
        ensures match x.branch() {
            ControlFlow::Continue(o) => Self::from_output(o) == x,
            ControlFlow::Break(r) => Self::from_residual(r) == x,
        };
}

impl<T> Try for Option<T> {
    type Output = T;
    type Residual = NoneError;
    open(pub) fn from_output(output: T) -> Option<T> { Option::Some(output) }
    open(pub) fn from_residual(_residual: NoneError) -> Option<T> { Option::None }
    open(pub) fn branch(self) -> ControlFlow<NoneError, T> {
        match self { Option::Some(v) => ControlFlow::Continue(v), Option::None => ControlFlow::Break(NoneError) }
    }
    law branch_from_output(o) by crush([Self::from_output, Self::branch]);
    law branch_from_residual(r) by crush([Self::from_residual, Self::branch]);
    law branch_roundtrip(x) by crush([Self::from_output, Self::from_residual, Self::branch]);
}

impl<T, E> Try for Result<T, E> {
    type Output = T;
    type Residual = E;
    open(pub) fn from_output(output: T) -> Result<T, E> { Result::Ok(output) }
    open(pub) fn from_residual(residual: E) -> Result<T, E> { Result::Err(residual) }
    open(pub) fn branch(self) -> ControlFlow<E, T> {
        match self { Result::Ok(v) => ControlFlow::Continue(v), Result::Err(e) => ControlFlow::Break(e) }
    }
    law branch_from_output(o) by crush([Self::from_output, Self::branch]);
    law branch_from_residual(r) by crush([Self::from_residual, Self::branch]);
    law branch_roundtrip(x) by crush([Self::from_output, Self::from_residual, Self::branch]);
}

impl<B, C> Try for ControlFlow<B, C> {
    type Output = C;
    type Residual = B;
    open(pub) fn from_output(output: C) -> ControlFlow<B, C> { ControlFlow::Continue(output) }
    open(pub) fn from_residual(residual: B) -> ControlFlow<B, C> { ControlFlow::Break(residual) }
    open(pub) fn branch(self) -> ControlFlow<B, C> { self }
    law branch_from_output(o) by crush([Self::from_output, Self::branch]);
    law branch_from_residual(r) by crush([Self::from_residual, Self::branch]);
    law branch_roundtrip(x) by crush([Self::from_output, Self::from_residual, Self::branch]);
}
