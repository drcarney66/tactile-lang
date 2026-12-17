//! Non-resuming failure control effect (`lang/fail.tl`).
//!
//! Performed explicitly via `Fail::fail(e)` or via postfix `e?` when the innermost enclosing `fn`
//! or closure's exec result type does not implement `Try`.

use crate::fnops::FnOnce;
use crate::result::Result;

/// Control effect carrying failure payload `E` that never resumes (`ctl fn .. -> !`).
///
/// Every `Fail::fail(e)` exit runs intervening `defer` blocks and drops in reverse declaration
/// order, copies out live `&mut` parameters, and checks `exits` clauses.
#[lang("fail")]
pub effect Fail<E> {
    /// Aborts to the nearest enclosing `Fail<E>` handler arm with payload `e`; never resumes.
    ctl fn fail(e: E) -> !;
}

/// Executes `body` under a `Fail<E>` handler, converting normal completion to `Ok` and `Fail::fail(e)` to `Err(e)`.
/// Costs one exit-flag test per crossing call inside `body`.
pub fn catch_fail<T, E, effect R, F: FnOnce() -> T with Fail<E> + R>(body: F) -> (r: Result<T, E>) with R
    requires body.requires()
    ensures match r {
        Result::Ok(v) => body.ensures(v),
        Result::Err(_) => body.exits(),
    }
{
    handle Result::Ok(body()) with {
        Fail::fail(e) => Result::Err(e),
    }
}
