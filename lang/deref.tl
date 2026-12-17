//! Shared and mutable smart-pointer dereferencing traits (`lang/deref.tl`).
//!
//! `Deref` drives prefix `*x` and shared coercions (`&Vec<T>` to `&[T]`, `&String` to `&str`,
//! `&Box<T>` to `&T`); `DerefMut` drives `*b = e`, `b.f = e`, `&mut` coercions, and `&mut self`
//! target methods through closure-scoped `DerefMut::update` returning exec `R`.

use crate::fnops::FnOnce;
use crate::marker::Sized;

/// Immutable dereferencing `*x` and shared reference coercion (`#[lang("deref")]`).
#[lang("deref")]
pub trait Deref {
    /// Pointee type (`?Sized` admits unsized `[T]` and `str` targets).
    type Target: ?Sized;

    /// Borrows the underlying target from `self` (default receiver loan set: `self`).
    fn deref(&self) -> &Self::Target;
}

/// Scoped in-place mutable dereferencing under second-class `&mut` (`#[lang("deref_mut")]`).
#[lang("deref_mut")]
pub trait DerefMut: Deref {
    /// Runs non-escaping `f` on `&mut *self` in place and returns `f`'s exec result `r: R`.
    fn update<R, effect E, F: FnOnce(&mut Self::Target) -> R with E>(&mut self, f: F) -> (r: R) with E
        requires f.requires(*self.deref())
        ensures f.ensures(*old(self).deref(), *self.deref(), r)
        exits f.exits(*old(self).deref(), *self.deref());
}
