//! Closure and callable traits with ghost contracts (`lang/fnops.tl`).
//!
//! Tactile has first-class unboxed monomorphized closures and no exec `fn` pointer types
//! (`ghost fn(A) -> B` is the sole function type).
//!
//! Surface `FnSugar` (`F: FnOnce(A1, .., An) -> R with E`) elaborates to `FnOnce` / `FnMut` / `Fn`
//! and exposes flat ghost contract methods:
//! - `f.requires(a1, .., an)` over entry values;
//! - `f.ensures(a1, .., an, b1, .., bk, r)` over entry values, `&mut` parameter exit values in
//!   declaration order, and normal return value `r`;
//! - `f.exits(a1, .., an, b1, .., bk)` over entry values and copied-out `&mut` parameter values on
//!   `ctl` abort exits.

use crate::proof::Prop;

/// Callables invocable at least once by consuming `self` (`#[lang("fn_once")]`).
///
/// `Self::E` ranges over effect rows without `div` and `trap` unless written explicitly on the
/// enclosing signature. `Self::Outs` packs the post-state values of `&mut`
/// parameters (`()` when no parameter is `&mut`), flattened at surface `.ensures(..)` / `.exits(..)`
/// call sites.
#[lang("fn_once")]
pub trait FnOnce<Args> {
    /// Normal return type of the callable.
    type Output;

    /// Effect row performed when the callable runs (defaults to `()` when omitted).
    effect E;

    /// Tuple of copied-out `&mut` parameter post-values (`()` when no parameter is `&mut`).
    ghost type Outs;

    /// Precondition over entry argument values (`f.requires(a1, .., an)`).
    ghost fn requires(&self, args: Args) -> Prop;

    /// Normal-return postcondition over entry values, `&mut` copy-out values, and result (`f.ensures(..)`).
    ghost fn ensures(&self, args: Args, outs: Self::Outs, out: Self::Output) -> Prop;

    /// Abort-edge postcondition on `ctl` exits over entry values and `&mut` copy-out values (`f.exits(..)`).
    ghost fn exits(&self, args: Args, outs: Self::Outs) -> Prop;

    /// Consumes and invokes `self` once on `args`.
    fn call_once(self, args: Args) -> (out: Self::Output) with Self::E
        requires self.requires(args)
        ensures exists outs: Self::Outs { self.ensures(args, outs, out) }
        exits exists outs: Self::Outs { self.exits(args, outs) };
}

/// Callables invocable repeatedly through `&mut self`, mutating captured state (`#[lang("fn_mut")]`).
#[lang("fn_mut")]
pub trait FnMut<Args>: FnOnce<Args> {
    /// Invokes `self` mutably on `args`, copying out updated closure state on return and `ctl` exits.
    fn call_mut(&mut self, args: Args) -> (out: Self::Output) with Self::E
        requires self.requires(args)
        ensures exists outs: Self::Outs { old(self).ensures(args, outs, out) }
        exits exists outs: Self::Outs { old(self).exits(args, outs) };
}

/// Stateless or shared-capture callables invocable repeatedly through `&self` (`#[lang("fn")]`).
#[lang("fn")]
pub trait Fn<Args>: FnMut<Args> {
    /// Invokes `self` immutably on `args`.
    fn call(&self, args: Args) -> (out: Self::Output) with Self::E
        requires self.requires(args)
        ensures exists outs: Self::Outs { self.ensures(args, outs, out) }
        exits exists outs: Self::Outs { self.exits(args, outs) };
}
