//! Primitive uninhabited never type `!` (`Empty` in the kernel, prim `"never"`, `lang/never.tl`).

use crate::cmp::{Eq, Ord};
use crate::copy::Copy;
use crate::marker::Discard;
use crate::ordering::Ordering;

/// Primitive uninhabited bottom type (`Empty` in the kernel, written `!` in surface syntax; prim `"never"`).
#[prim("never")]
pub type never;

/// Eliminates an uninhabited `!` value into any target type `T` (linear types included).
pub fn absurd<T: ?Discard>(x: !) -> T ensures false { match x {} }

impl Copy for ! { fn copy(&self) -> ! { match *self {} } }
impl Eq for ! { fn eq(&self, _other: &!) -> bool { match *self {} } law eq_spec(a, b) { match a {} } }
impl Ord for ! {
    fn cmp(&self, _other: &!) -> Ordering { match *self {} }
    law cmp_eq(a, b) { match a {} } law cmp_antisym(a, b) { match a {} } law cmp_trans(a, b, _c) { match a {} }
}
