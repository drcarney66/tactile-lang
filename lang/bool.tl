//! Primitive `bool` type, logical/bitwise primitives, comparisons, and combinators (`lang/bool.tl`).

use crate::cmp::{Eq, Ord};
use crate::copy::Copy;
use crate::fnops::FnOnce;
use crate::ghost_num::Int;
use crate::ops::{BitAnd, BitOr, BitXor, Not};
use crate::option::Option;
use crate::ordering::Ordering;
use crate::prim::WidenSrc;

/// Primitive two-valued truth type (`Bool` in the kernel, distinct from `Prop`, prim `"bool"`).
#[prim("bool")]
pub type bool;

impl bool {
    #[prim("bool.eq")] fn prim_eq(a: bool, b: bool) -> (eq: bool) ensures eq <==> (a == b);
    #[prim("bool.ne")] fn prim_ne(a: bool, b: bool) -> (ne: bool) ensures ne <==> (a != b);
    #[prim("bool.lt")] fn prim_lt(a: bool, b: bool) -> (lt: bool) ensures lt <==> (!a && b);
    #[prim("bool.le")] fn prim_le(a: bool, b: bool) -> (le: bool) ensures le <==> (!a || b);

    /// Wraps `v` in `Some(v)` when `self` is `true`, or drops `v` and returns `None` (`with T::Drop`).
    pub fn then_some<T>(self, v: T) -> (r: Option<T>) with T::Drop
        ensures r == (if self { Option::Some(v) } else { Option::None })
    {
        if self { Option::Some(v) } else { Option::None }
    }

    /// Evaluates `f()` in `Some` when `self` is `true`, or drops `f` and returns `None`.
    pub fn then<T, effect E, F: FnOnce() -> T with E>(self, f: F) -> (r: Option<T>) with E + F::Drop
        requires self ==> f.requires()
        ensures match r { Option::Some(v) => self && f.ensures(v), Option::None => !self }
        exits self && f.exits()
    {
        if self { Option::Some(f()) } else { Option::None }
    }
}

impl Copy for bool { open(pub) fn copy(&self) -> (r: bool) ensures r == *self { *self } }
impl Eq for bool { open fn eq(&self, other: &bool) -> (r: bool) ensures r <==> (*self == *other) { bool::prim_eq(*self, *other) } law eq_spec(a, b) by crush([Self::eq]); }
impl Ord for bool {
    open fn cmp(&self, other: &bool) -> (ord: Ordering)
        ensures (ord == Ordering::Less <==> (!*self && *other)) && (ord == Ordering::Equal <==> (*self == *other))
    { if bool::prim_lt(*self, *other) { Ordering::Less } else if bool::prim_eq(*self, *other) { Ordering::Equal } else { Ordering::Greater } }
    law cmp_eq(a, b) by crush([Self::cmp]); law cmp_antisym(a, b) by crush([Self::cmp, Ordering::reverse]); law cmp_trans(a, b, c) by crush([Self::cmp]);
}
impl Not for bool { type Output = bool; #[prim("bool.not")] fn not(self) -> (r: bool) ensures r <==> !self; }
impl BitAnd for bool { type Output = bool; #[prim("bool.bitand")] fn bitand(self, rhs: bool) -> (r: bool) ensures r <==> (self && rhs); }
impl BitOr for bool { type Output = bool; #[prim("bool.bitor")] fn bitor(self, rhs: bool) -> (r: bool) ensures r <==> (self || rhs); }
impl BitXor for bool { type Output = bool; #[prim("bool.bitxor")] fn bitxor(self, rhs: bool) -> (r: bool) ensures r <==> (self != rhs); }
impl WidenSrc for bool { open(pub) ghost fn to_int_spec(self) -> Int { if self { 1 } else { 0 } } }
