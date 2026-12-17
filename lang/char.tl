//! Primitive Unicode scalar value `char`, comparisons, and checked/lossless conversions (`lang/char.tl`).

use crate::cmp::{Eq, Ord};
use crate::copy::Copy;
use crate::ghost_num::Int;
use crate::option::Option;
use crate::ordering::Ordering;
use crate::prim::{CharWidenSrc, NarrowSrc, WidenSrc};

/// Unicode scalar value in `0..=0xd7ff` or `0xe000..=0x10ffff` (`Char` in the kernel, prim `"char"`).
#[prim("char")]
pub type char;

impl char {
    /// Highest valid Unicode scalar value (`U+10FFFF`).
    pub const MAX: char = '\u{10ffff}';
    /// Unicode replacement scalar (`U+FFFD`).
    pub const REPLACEMENT_CHARACTER: char = '\u{fffd}';

    #[prim("char.eq")] fn prim_eq(a: char, b: char) -> (eq: bool) ensures eq <==> (a == b);
    #[prim("char.ne")] fn prim_ne(a: char, b: char) -> (ne: bool) ensures ne <==> (a != b);
    #[prim("char.lt")] fn prim_lt(a: char, b: char) -> (lt: bool) ensures lt <==> ((a as Int) < (b as Int));
    #[prim("char.le")] fn prim_le(a: char, b: char) -> (le: bool) ensures le <==> ((a as Int) <= (b as Int));
    /// Lossless widening into `char` from `u8` or `char` (`Char.ofNat`, prim `"char.widen"`).
    #[prim("char.widen")] pub(crate) fn widen<S: CharWidenSrc>(x: S) -> (c: char) ensures (c as Int) == x.to_int_spec();

    /// Whether `x` is a valid Unicode scalar value (excludes UTF-16 surrogates `0xd800..=0xdfff`).
    pub open(pub) fn is_valid_u32(x: u32) -> (ok: bool)
        ensures ok <==> (x <= 0x10ffffu32 && (x < 0xd800u32 || x > 0xdfffu32))
    {
        x <= 0x10ffffu32 && (x < 0xd800u32 || x > 0xdfffu32)
    }

    /// Checked narrowing from `u32` into `char` (`Char.ofNat`, prim `"char.narrow"`, `Narrow(Char)`).
    #[prim("char.narrow")]
    pub fn narrow(x: u32) -> (c: char)
        requires char::is_valid_u32(x)
        ensures (c as u32) == x;

    /// Converts `x` into `Some(c)` when `x` is a Unicode scalar value, or `None` otherwise.
    pub fn from_u32(x: u32) -> (r: Option<char>)
        ensures match r { Option::Some(c) => char::is_valid_u32(x) && (c as u32) == x, Option::None => !char::is_valid_u32(x) }
    {
        if char::is_valid_u32(x) { Option::Some(char::narrow(x)) } else { Option::None }
    }

    /// Whether `self` is in the 7-bit ASCII range `0..=0x7f`.
    pub open(pub) fn is_ascii(self) -> (ok: bool) ensures ok <==> ((self as u32) <= 0x7fu32) { (self as u32) <= 0x7fu32 }

    /// Number of bytes required to encode `self` in UTF-8 (`1..=4`).
    pub open(pub) fn len_utf8(self) -> (n: usize) ensures 1usize <= n && n <= 4usize {
        let code: u32 = self as u32;
        if code < 0x80u32 { 1usize } else if code < 0x800u32 { 2usize } else if code < 0x10000u32 { 3usize } else { 4usize }
    }
}

impl Copy for char { open(pub) fn copy(&self) -> (r: char) ensures r == *self { *self } }
impl Eq for char { open fn eq(&self, other: &char) -> (r: bool) ensures r <==> (*self == *other) { char::prim_eq(*self, *other) } law eq_spec(a, b) by crush([Self::eq]); }
impl Ord for char {
    open fn cmp(&self, other: &char) -> (ord: Ordering)
        ensures (ord == Ordering::Less <==> ((*self as Int) < (*other as Int))) && (ord == Ordering::Equal <==> (*self == *other))
    { if char::prim_lt(*self, *other) { Ordering::Less } else if char::prim_eq(*self, *other) { Ordering::Equal } else { Ordering::Greater } }
    law cmp_eq(a, b) by crush([Self::cmp]); law cmp_antisym(a, b) by crush([Self::cmp, Ordering::reverse]); law cmp_trans(a, b, c) by crush([Self::cmp]);
}
impl NarrowSrc for char { open(pub) ghost fn to_int_spec(self) -> Int { self as Int } }
impl WidenSrc for char { open(pub) ghost fn to_int_spec(self) -> Int { self as Int } }
impl CharWidenSrc for char { open(pub) ghost fn to_int_spec(self) -> Int { self as Int } }
