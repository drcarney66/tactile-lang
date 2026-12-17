//! Primitive unit type `()` (`Unit` in the kernel, prim `"unit"`, `lang/unit.tl`).

use crate::cmp::{Eq, Ord};
use crate::copy::Copy;
use crate::ordering::Ordering;

/// Primitive singleton unit type (`Unit` in the kernel, written `()` in surface syntax; prim `"unit"`).
#[prim("unit")]
pub type unit;

impl Copy for () { open(pub) fn copy(&self) -> (r: ()) ensures r == *self { () } }
impl Eq for () { open(pub) fn eq(&self, _other: &()) -> (r: bool) ensures r { true } law eq_spec(a, b) by crush([Self::eq]); }
impl Ord for () {
    open(pub) fn cmp(&self, _other: &()) -> (r: Ordering) ensures r == Ordering::Equal { Ordering::Equal }
    law cmp_eq(a, b) by crush([Self::cmp]); law cmp_antisym(a, b) by crush([Self::cmp, Ordering::reverse]); law cmp_trans(a, b, c) by crush([Self::cmp]);
}
