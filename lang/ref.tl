//! First-class frozen shared references `&T` and second-class mutable borrows `&mut T` (`lang/ref.tl`).
//! `&T` implements `Copy`, `Eq`, `Ord`, and `Deref`; `&mut T` is second-class (parameter and local
//! positions only).

use crate::cmp::{Eq, Ord};
use crate::copy::Copy;
use crate::deref::Deref;
use crate::fnops::FnOnce;
use crate::marker::Sized;
use crate::ordering::Ordering;

impl<T: ?Sized> Copy for &T { open(pub) fn copy(&self) -> (r: &T) from *self ensures r == *self { *self } }
impl<T: ?Sized + Eq> Eq for &T {
    open(pub) fn eq(&self, other: &&T) -> (eq: bool) ensures eq <==> (**self == **other) { (*self).eq(*other) }
    law eq_spec(a, b) by crush([Self::eq, T::eq_spec]);
}
impl<T: ?Sized + Ord> Ord for &T {
    open(pub) fn cmp(&self, other: &&T) -> Ordering { (*self).cmp(*other) }
    law cmp_eq(a, b) by crush([Self::cmp, T::cmp_eq]);
    law cmp_antisym(a, b) by crush([Self::cmp, T::cmp_antisym, Ordering::reverse]);
    law cmp_trans(a, b, c) by crush([Self::cmp, T::cmp_trans]);
}
impl<T: ?Sized> Deref for &T { type Target = T; open(pub) fn deref(&self) -> &T { *self } }

/// Applies `f` to a second-class `&mut T` place and returns `f`'s exec result `R`.
pub fn with_mut_ref<T: ?Sized, R, effect E, F: FnOnce(&mut T) -> R with E>(r: &mut T, f: F) -> (out: R) with E
    requires f.requires(*r)
    ensures f.ensures(*old(r), *r, out)
    exits f.exits(*old(r), *r)
{
    f(r)
}
