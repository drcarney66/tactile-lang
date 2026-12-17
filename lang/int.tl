//! Fixed-width machine integer primitives `u8..u64`, `usize`, `i8..i64`, `isize` (`lang/int.tl`).
//! Binds all 285 machine-integer `#[prim("..")]` entries: type declarations, checked operators,
//! explicit `wrapping_*` methods, bitwise ops, comparisons, lossless `widen`, checked `narrow`,
//! low-bit `truncate`, and same-width `cast_signed` / `cast_unsigned`.

use crate::cmp::{Eq, Ord};
use crate::copy::Copy;
use crate::ghost_num::Int;
use crate::ops::{Add, BitAnd, BitOr, BitXor, Div, Mul, Neg, Not, Rem, Shl, Shr, Sub};
use crate::ordering::Ordering;
use crate::prim::{CharWidenSrc, MachineInt, NarrowSrc, WidenSrc};

/// Unsigned 8-bit integer (`UInt8` in the kernel, prim `"u8"`).
#[prim("u8")]
pub type u8;
impl u8 {
    /// Smallest `u8` value (`0`).
    pub const MIN: u8 = 0u8;
    /// Largest `u8` value (`255`).
    pub const MAX: u8 = 255u8;
    /// Bit width of `u8` (`8`).
    pub const BITS: u32 = 8u32;
    #[prim("u8.eq")] fn prim_eq(a: u8, b: u8) -> (eq: bool) ensures eq <==> (a == b);
    #[prim("u8.ne")] fn prim_ne(a: u8, b: u8) -> (ne: bool) ensures ne <==> (a != b);
    #[prim("u8.lt")] fn prim_lt(a: u8, b: u8) -> (lt: bool) ensures lt <==> ((a as Int) < (b as Int));
    #[prim("u8.le")] fn prim_le(a: u8, b: u8) -> (le: bool) ensures le <==> ((a as Int) <= (b as Int));
    /// Lossless widening into `u8` (prim `"u8.widen"`).
    #[prim("u8.widen")] pub(crate) fn widen<S: WidenSrc>(x: S) -> (r: u8) requires 0 <= x.to_int_spec() && x.to_int_spec() <= (u8::MAX as Int) ensures (r as Int) == x.to_int_spec();
    /// Wrapping addition modulo `2^8` (prim `"u8.wrapping_add"`).
    #[prim("u8.wrapping_add")] pub fn wrapping_add(self, rhs: u8) -> (r: u8) ensures (r as Int) == (self + rhs).rem_euclid(2.pow(8));
    /// Wrapping subtraction modulo `2^8` (prim `"u8.wrapping_sub"`).
    #[prim("u8.wrapping_sub")] pub fn wrapping_sub(self, rhs: u8) -> (r: u8) ensures (r as Int) == (self - rhs).rem_euclid(2.pow(8));
    /// Wrapping multiplication modulo `2^8` (prim `"u8.wrapping_mul"`).
    #[prim("u8.wrapping_mul")] pub fn wrapping_mul(self, rhs: u8) -> (r: u8) ensures (r as Int) == (self * rhs).rem_euclid(2.pow(8));
    /// Wrapping unsigned division (prim `"u8.wrapping_div"`).
    #[prim("u8.wrapping_div")] pub fn wrapping_div(self, rhs: u8) -> (r: u8) requires rhs != 0u8 ensures (r as Int) == (self as Int) / (rhs as Int);
    /// Wrapping unsigned remainder (prim `"u8.wrapping_rem"`).
    #[prim("u8.wrapping_rem")] pub fn wrapping_rem(self, rhs: u8) -> (r: u8) requires rhs != 0u8 ensures (r as Int) == (self as Int) % (rhs as Int);
    /// Wrapping left shift masking shift amount by `7` (prim `"u8.wrapping_shl"`).
    #[prim("u8.wrapping_shl")] pub fn wrapping_shl(self, rhs: u32) -> (r: u8) ensures r == (self << (rhs & 7u32));
    /// Wrapping logical right shift masking shift amount by `7` (prim `"u8.wrapping_shr"`).
    #[prim("u8.wrapping_shr")] pub fn wrapping_shr(self, rhs: u32) -> (r: u8) ensures r == (self >> (rhs & 7u32));
    /// Wrapping two's-complement negation modulo `2^8` (prim `"u8.wrapping_neg"`).
    #[prim("u8.wrapping_neg")] pub fn wrapping_neg(self) -> (r: u8) ensures (r as Int) == (-(self as Int)).rem_euclid(2.pow(8));
    /// Checked narrowing into `u8` (prim `"u8.narrow"`).
    #[prim("u8.narrow")] pub fn narrow<S: NarrowSrc>(x: S) -> (r: u8) requires 0 <= x.to_int_spec() && x.to_int_spec() <= (u8::MAX as Int) ensures (r as Int) == x.to_int_spec();
    /// Explicit low-8-bit truncation into `u8` (prim `"u8.truncate"`).
    #[prim("u8.truncate")] pub fn truncate<S: MachineInt>(x: S) -> (r: u8) ensures (r as Int) == x.to_int_spec().rem_euclid(2.pow(8));
    /// Same-width bit-preserving sign cast to `i8` (prim `"u8.cast_signed"`).
    #[prim("u8.cast_signed")] pub fn cast_signed(self) -> (r: i8) ensures (r as Int).rem_euclid(2.pow(8)) == (self as Int);
}
impl Copy for u8 { open(pub) fn copy(&self) -> (r: u8) ensures r == *self { *self } }
impl Eq for u8 { open fn eq(&self, other: &u8) -> (r: bool) ensures r <==> (*self == *other) { u8::prim_eq(*self, *other) } law eq_spec(a, b) by crush([Self::eq]); }
impl Ord for u8 { open fn cmp(&self, other: &u8) -> Ordering { if u8::prim_lt(*self, *other) { Ordering::Less } else if u8::prim_eq(*self, *other) { Ordering::Equal } else { Ordering::Greater } } law cmp_eq(a, b) by crush([Self::cmp]); law cmp_antisym(a, b) by crush([Self::cmp, Ordering::reverse]); law cmp_trans(a, b, c) by crush([Self::cmp]); }
impl Add for u8 { type Output = u8; open(pub) fn add_ok(self, rhs: u8) -> (ok: bool) ensures ok == (self + rhs <= u8::MAX) { self <= (u8::MAX - rhs) } #[prim("u8.add_chk")] fn add(self, rhs: u8) -> (r: u8) ensures (r as Int) == self + rhs; }
impl Sub for u8 { type Output = u8; open(pub) fn sub_ok(self, rhs: u8) -> (ok: bool) ensures ok == (self - rhs >= 0) { self >= rhs } #[prim("u8.sub_chk")] fn sub(self, rhs: u8) -> (r: u8) ensures (r as Int) == self - rhs; }
impl Mul for u8 { type Output = u8; open(pub) fn mul_ok(self, rhs: u8) -> (ok: bool) ensures ok == (self * rhs <= u8::MAX) { rhs == 0u8 || self <= (u8::MAX / rhs) } #[prim("u8.mul_chk")] fn mul(self, rhs: u8) -> (r: u8) ensures (r as Int) == self * rhs; }
impl Div for u8 { type Output = u8; open(pub) fn div_ok(self, rhs: u8) -> (ok: bool) ensures ok == (rhs != 0u8) { rhs != 0u8 } #[prim("u8.div_chk")] fn div(self, rhs: u8) -> (r: u8) ensures (r as Int) == (self as Int) / (rhs as Int); }
impl Rem for u8 { type Output = u8; open(pub) fn rem_ok(self, rhs: u8) -> (ok: bool) ensures ok == (rhs != 0u8) { rhs != 0u8 } #[prim("u8.rem_chk")] fn rem(self, rhs: u8) -> (r: u8) ensures (r as Int) == (self as Int) % (rhs as Int); }
impl Shl<u32> for u8 { type Output = u8; open(pub) fn shl_ok(self, rhs: u32) -> (ok: bool) ensures ok == (rhs < u8::BITS) { rhs < u8::BITS } #[prim("u8.shl_chk")] fn shl(self, rhs: u32) -> u8; }
impl Shr<u32> for u8 { type Output = u8; open(pub) fn shr_ok(self, rhs: u32) -> (ok: bool) ensures ok == (rhs < u8::BITS) { rhs < u8::BITS } #[prim("u8.shr_chk")] fn shr(self, rhs: u32) -> u8; }
impl BitAnd for u8 { type Output = u8; #[prim("u8.bitand")] fn bitand(self, rhs: u8) -> u8; }
impl BitOr for u8 { type Output = u8; #[prim("u8.bitor")] fn bitor(self, rhs: u8) -> u8; }
impl BitXor for u8 { type Output = u8; #[prim("u8.bitxor")] fn bitxor(self, rhs: u8) -> u8; }
impl Not for u8 { type Output = u8; #[prim("u8.bitnot")] fn not(self) -> u8; }
impl MachineInt for u8 { open(pub) ghost fn to_int_spec(self) -> Int { self as Int } }
impl NarrowSrc for u8 { open(pub) ghost fn to_int_spec(self) -> Int { self as Int } }
impl WidenSrc for u8 { open(pub) ghost fn to_int_spec(self) -> Int { self as Int } }
impl CharWidenSrc for u8 { open(pub) ghost fn to_int_spec(self) -> Int { self as Int } }

/// Unsigned 16-bit integer (`UInt16` in the kernel, prim `"u16"`).
#[prim("u16")]
pub type u16;
impl u16 {
    /// Smallest `u16` value (`0`).
    pub const MIN: u16 = 0u16;
    /// Largest `u16` value (`65_535`).
    pub const MAX: u16 = 65_535u16;
    /// Bit width of `u16` (`16`).
    pub const BITS: u32 = 16u32;
    #[prim("u16.eq")] fn prim_eq(a: u16, b: u16) -> (eq: bool) ensures eq <==> (a == b);
    #[prim("u16.ne")] fn prim_ne(a: u16, b: u16) -> (ne: bool) ensures ne <==> (a != b);
    #[prim("u16.lt")] fn prim_lt(a: u16, b: u16) -> (lt: bool) ensures lt <==> ((a as Int) < (b as Int));
    #[prim("u16.le")] fn prim_le(a: u16, b: u16) -> (le: bool) ensures le <==> ((a as Int) <= (b as Int));
    /// Lossless widening into `u16` (prim `"u16.widen"`).
    #[prim("u16.widen")] pub(crate) fn widen<S: WidenSrc>(x: S) -> (r: u16) requires 0 <= x.to_int_spec() && x.to_int_spec() <= (u16::MAX as Int) ensures (r as Int) == x.to_int_spec();
    /// Wrapping addition modulo `2^16` (prim `"u16.wrapping_add"`).
    #[prim("u16.wrapping_add")] pub fn wrapping_add(self, rhs: u16) -> (r: u16) ensures (r as Int) == (self + rhs).rem_euclid(2.pow(16));
    /// Wrapping subtraction modulo `2^16` (prim `"u16.wrapping_sub"`).
    #[prim("u16.wrapping_sub")] pub fn wrapping_sub(self, rhs: u16) -> (r: u16) ensures (r as Int) == (self - rhs).rem_euclid(2.pow(16));
    /// Wrapping multiplication modulo `2^16` (prim `"u16.wrapping_mul"`).
    #[prim("u16.wrapping_mul")] pub fn wrapping_mul(self, rhs: u16) -> (r: u16) ensures (r as Int) == (self * rhs).rem_euclid(2.pow(16));
    /// Wrapping unsigned division (prim `"u16.wrapping_div"`).
    #[prim("u16.wrapping_div")] pub fn wrapping_div(self, rhs: u16) -> (r: u16) requires rhs != 0u16 ensures (r as Int) == (self as Int) / (rhs as Int);
    /// Wrapping unsigned remainder (prim `"u16.wrapping_rem"`).
    #[prim("u16.wrapping_rem")] pub fn wrapping_rem(self, rhs: u16) -> (r: u16) requires rhs != 0u16 ensures (r as Int) == (self as Int) % (rhs as Int);
    /// Wrapping left shift masking shift amount by `15` (prim `"u16.wrapping_shl"`).
    #[prim("u16.wrapping_shl")] pub fn wrapping_shl(self, rhs: u32) -> (r: u16) ensures r == (self << (rhs & 15u32));
    /// Wrapping logical right shift masking shift amount by `15` (prim `"u16.wrapping_shr"`).
    #[prim("u16.wrapping_shr")] pub fn wrapping_shr(self, rhs: u32) -> (r: u16) ensures r == (self >> (rhs & 15u32));
    /// Wrapping two's-complement negation modulo `2^16` (prim `"u16.wrapping_neg"`).
    #[prim("u16.wrapping_neg")] pub fn wrapping_neg(self) -> (r: u16) ensures (r as Int) == (-(self as Int)).rem_euclid(2.pow(16));
    /// Checked narrowing into `u16` (prim `"u16.narrow"`).
    #[prim("u16.narrow")] pub fn narrow<S: NarrowSrc>(x: S) -> (r: u16) requires 0 <= x.to_int_spec() && x.to_int_spec() <= (u16::MAX as Int) ensures (r as Int) == x.to_int_spec();
    /// Explicit low-16-bit truncation into `u16` (prim `"u16.truncate"`).
    #[prim("u16.truncate")] pub fn truncate<S: MachineInt>(x: S) -> (r: u16) ensures (r as Int) == x.to_int_spec().rem_euclid(2.pow(16));
    /// Same-width bit-preserving sign cast to `i16` (prim `"u16.cast_signed"`).
    #[prim("u16.cast_signed")] pub fn cast_signed(self) -> (r: i16) ensures (r as Int).rem_euclid(2.pow(16)) == (self as Int);
}
impl Copy for u16 { open(pub) fn copy(&self) -> (r: u16) ensures r == *self { *self } }
impl Eq for u16 { open fn eq(&self, other: &u16) -> (r: bool) ensures r <==> (*self == *other) { u16::prim_eq(*self, *other) } law eq_spec(a, b) by crush([Self::eq]); }
impl Ord for u16 { open fn cmp(&self, other: &u16) -> Ordering { if u16::prim_lt(*self, *other) { Ordering::Less } else if u16::prim_eq(*self, *other) { Ordering::Equal } else { Ordering::Greater } } law cmp_eq(a, b) by crush([Self::cmp]); law cmp_antisym(a, b) by crush([Self::cmp, Ordering::reverse]); law cmp_trans(a, b, c) by crush([Self::cmp]); }
impl Add for u16 { type Output = u16; open(pub) fn add_ok(self, rhs: u16) -> (ok: bool) ensures ok == (self + rhs <= u16::MAX) { self <= (u16::MAX - rhs) } #[prim("u16.add_chk")] fn add(self, rhs: u16) -> (r: u16) ensures (r as Int) == self + rhs; }
impl Sub for u16 { type Output = u16; open(pub) fn sub_ok(self, rhs: u16) -> (ok: bool) ensures ok == (self - rhs >= 0) { self >= rhs } #[prim("u16.sub_chk")] fn sub(self, rhs: u16) -> (r: u16) ensures (r as Int) == self - rhs; }
impl Mul for u16 { type Output = u16; open(pub) fn mul_ok(self, rhs: u16) -> (ok: bool) ensures ok == (self * rhs <= u16::MAX) { rhs == 0u16 || self <= (u16::MAX / rhs) } #[prim("u16.mul_chk")] fn mul(self, rhs: u16) -> (r: u16) ensures (r as Int) == self * rhs; }
impl Div for u16 { type Output = u16; open(pub) fn div_ok(self, rhs: u16) -> (ok: bool) ensures ok == (rhs != 0u16) { rhs != 0u16 } #[prim("u16.div_chk")] fn div(self, rhs: u16) -> (r: u16) ensures (r as Int) == (self as Int) / (rhs as Int); }
impl Rem for u16 { type Output = u16; open(pub) fn rem_ok(self, rhs: u16) -> (ok: bool) ensures ok == (rhs != 0u16) { rhs != 0u16 } #[prim("u16.rem_chk")] fn rem(self, rhs: u16) -> (r: u16) ensures (r as Int) == (self as Int) % (rhs as Int); }
impl Shl<u32> for u16 { type Output = u16; open(pub) fn shl_ok(self, rhs: u32) -> (ok: bool) ensures ok == (rhs < u16::BITS) { rhs < u16::BITS } #[prim("u16.shl_chk")] fn shl(self, rhs: u32) -> u16; }
impl Shr<u32> for u16 { type Output = u16; open(pub) fn shr_ok(self, rhs: u32) -> (ok: bool) ensures ok == (rhs < u16::BITS) { rhs < u16::BITS } #[prim("u16.shr_chk")] fn shr(self, rhs: u32) -> u16; }
impl BitAnd for u16 { type Output = u16; #[prim("u16.bitand")] fn bitand(self, rhs: u16) -> u16; }
impl BitOr for u16 { type Output = u16; #[prim("u16.bitor")] fn bitor(self, rhs: u16) -> u16; }
impl BitXor for u16 { type Output = u16; #[prim("u16.bitxor")] fn bitxor(self, rhs: u16) -> u16; }
impl Not for u16 { type Output = u16; #[prim("u16.bitnot")] fn not(self) -> u16; }
impl MachineInt for u16 { open(pub) ghost fn to_int_spec(self) -> Int { self as Int } }
impl NarrowSrc for u16 { open(pub) ghost fn to_int_spec(self) -> Int { self as Int } }
impl WidenSrc for u16 { open(pub) ghost fn to_int_spec(self) -> Int { self as Int } }

/// Unsigned 32-bit integer (`UInt32` in the kernel, prim `"u32"`).
#[prim("u32")]
pub type u32;
impl u32 {
    /// Smallest `u32` value (`0`).
    pub const MIN: u32 = 0u32;
    /// Largest `u32` value (`4_294_967_295`).
    pub const MAX: u32 = 4_294_967_295u32;
    /// Bit width of `u32` (`32`).
    pub const BITS: u32 = 32u32;
    #[prim("u32.eq")] fn prim_eq(a: u32, b: u32) -> (eq: bool) ensures eq <==> (a == b);
    #[prim("u32.ne")] fn prim_ne(a: u32, b: u32) -> (ne: bool) ensures ne <==> (a != b);
    #[prim("u32.lt")] fn prim_lt(a: u32, b: u32) -> (lt: bool) ensures lt <==> ((a as Int) < (b as Int));
    #[prim("u32.le")] fn prim_le(a: u32, b: u32) -> (le: bool) ensures le <==> ((a as Int) <= (b as Int));
    /// Lossless widening into `u32` (prim `"u32.widen"`).
    #[prim("u32.widen")] pub(crate) fn widen<S: WidenSrc>(x: S) -> (r: u32) requires 0 <= x.to_int_spec() && x.to_int_spec() <= (u32::MAX as Int) ensures (r as Int) == x.to_int_spec();
    /// Wrapping addition modulo `2^32` (prim `"u32.wrapping_add"`).
    #[prim("u32.wrapping_add")] pub fn wrapping_add(self, rhs: u32) -> (r: u32) ensures (r as Int) == (self + rhs).rem_euclid(2.pow(32));
    /// Wrapping subtraction modulo `2^32` (prim `"u32.wrapping_sub"`).
    #[prim("u32.wrapping_sub")] pub fn wrapping_sub(self, rhs: u32) -> (r: u32) ensures (r as Int) == (self - rhs).rem_euclid(2.pow(32));
    /// Wrapping multiplication modulo `2^32` (prim `"u32.wrapping_mul"`).
    #[prim("u32.wrapping_mul")] pub fn wrapping_mul(self, rhs: u32) -> (r: u32) ensures (r as Int) == (self * rhs).rem_euclid(2.pow(32));
    /// Wrapping unsigned division (prim `"u32.wrapping_div"`).
    #[prim("u32.wrapping_div")] pub fn wrapping_div(self, rhs: u32) -> (r: u32) requires rhs != 0u32 ensures (r as Int) == (self as Int) / (rhs as Int);
    /// Wrapping unsigned remainder (prim `"u32.wrapping_rem"`).
    #[prim("u32.wrapping_rem")] pub fn wrapping_rem(self, rhs: u32) -> (r: u32) requires rhs != 0u32 ensures (r as Int) == (self as Int) % (rhs as Int);
    /// Wrapping left shift masking shift amount by `31` (prim `"u32.wrapping_shl"`).
    #[prim("u32.wrapping_shl")] pub fn wrapping_shl(self, rhs: u32) -> (r: u32) ensures r == (self << (rhs & 31u32));
    /// Wrapping logical right shift masking shift amount by `31` (prim `"u32.wrapping_shr"`).
    #[prim("u32.wrapping_shr")] pub fn wrapping_shr(self, rhs: u32) -> (r: u32) ensures r == (self >> (rhs & 31u32));
    /// Wrapping two's-complement negation modulo `2^32` (prim `"u32.wrapping_neg"`).
    #[prim("u32.wrapping_neg")] pub fn wrapping_neg(self) -> (r: u32) ensures (r as Int) == (-(self as Int)).rem_euclid(2.pow(32));
    /// Checked narrowing into `u32` (prim `"u32.narrow"`).
    #[prim("u32.narrow")] pub fn narrow<S: NarrowSrc>(x: S) -> (r: u32) requires 0 <= x.to_int_spec() && x.to_int_spec() <= (u32::MAX as Int) ensures (r as Int) == x.to_int_spec();
    /// Explicit low-32-bit truncation into `u32` (prim `"u32.truncate"`).
    #[prim("u32.truncate")] pub fn truncate<S: MachineInt>(x: S) -> (r: u32) ensures (r as Int) == x.to_int_spec().rem_euclid(2.pow(32));
    /// Same-width bit-preserving sign cast to `i32` (prim `"u32.cast_signed"`).
    #[prim("u32.cast_signed")] pub fn cast_signed(self) -> (r: i32) ensures (r as Int).rem_euclid(2.pow(32)) == (self as Int);
}
impl Copy for u32 { open(pub) fn copy(&self) -> (r: u32) ensures r == *self { *self } }
impl Eq for u32 { open fn eq(&self, other: &u32) -> (r: bool) ensures r <==> (*self == *other) { u32::prim_eq(*self, *other) } law eq_spec(a, b) by crush([Self::eq]); }
impl Ord for u32 { open fn cmp(&self, other: &u32) -> Ordering { if u32::prim_lt(*self, *other) { Ordering::Less } else if u32::prim_eq(*self, *other) { Ordering::Equal } else { Ordering::Greater } } law cmp_eq(a, b) by crush([Self::cmp]); law cmp_antisym(a, b) by crush([Self::cmp, Ordering::reverse]); law cmp_trans(a, b, c) by crush([Self::cmp]); }
impl Add for u32 { type Output = u32; open(pub) fn add_ok(self, rhs: u32) -> (ok: bool) ensures ok == (self + rhs <= u32::MAX) { self <= (u32::MAX - rhs) } #[prim("u32.add_chk")] fn add(self, rhs: u32) -> (r: u32) ensures (r as Int) == self + rhs; }
impl Sub for u32 { type Output = u32; open(pub) fn sub_ok(self, rhs: u32) -> (ok: bool) ensures ok == (self - rhs >= 0) { self >= rhs } #[prim("u32.sub_chk")] fn sub(self, rhs: u32) -> (r: u32) ensures (r as Int) == self - rhs; }
impl Mul for u32 { type Output = u32; open(pub) fn mul_ok(self, rhs: u32) -> (ok: bool) ensures ok == (self * rhs <= u32::MAX) { rhs == 0u32 || self <= (u32::MAX / rhs) } #[prim("u32.mul_chk")] fn mul(self, rhs: u32) -> (r: u32) ensures (r as Int) == self * rhs; }
impl Div for u32 { type Output = u32; open(pub) fn div_ok(self, rhs: u32) -> (ok: bool) ensures ok == (rhs != 0u32) { rhs != 0u32 } #[prim("u32.div_chk")] fn div(self, rhs: u32) -> (r: u32) ensures (r as Int) == (self as Int) / (rhs as Int); }
impl Rem for u32 { type Output = u32; open(pub) fn rem_ok(self, rhs: u32) -> (ok: bool) ensures ok == (rhs != 0u32) { rhs != 0u32 } #[prim("u32.rem_chk")] fn rem(self, rhs: u32) -> (r: u32) ensures (r as Int) == (self as Int) % (rhs as Int); }
impl Shl<u32> for u32 { type Output = u32; open(pub) fn shl_ok(self, rhs: u32) -> (ok: bool) ensures ok == (rhs < u32::BITS) { rhs < u32::BITS } #[prim("u32.shl_chk")] fn shl(self, rhs: u32) -> u32; }
impl Shr<u32> for u32 { type Output = u32; open(pub) fn shr_ok(self, rhs: u32) -> (ok: bool) ensures ok == (rhs < u32::BITS) { rhs < u32::BITS } #[prim("u32.shr_chk")] fn shr(self, rhs: u32) -> u32; }
impl BitAnd for u32 { type Output = u32; #[prim("u32.bitand")] fn bitand(self, rhs: u32) -> u32; }
impl BitOr for u32 { type Output = u32; #[prim("u32.bitor")] fn bitor(self, rhs: u32) -> u32; }
impl BitXor for u32 { type Output = u32; #[prim("u32.bitxor")] fn bitxor(self, rhs: u32) -> u32; }
impl Not for u32 { type Output = u32; #[prim("u32.bitnot")] fn not(self) -> u32; }
impl MachineInt for u32 { open(pub) ghost fn to_int_spec(self) -> Int { self as Int } }
impl NarrowSrc for u32 { open(pub) ghost fn to_int_spec(self) -> Int { self as Int } }
impl WidenSrc for u32 { open(pub) ghost fn to_int_spec(self) -> Int { self as Int } }

/// Unsigned 64-bit integer (`UInt64` in the kernel, prim `"u64"`).
#[prim("u64")]
pub type u64;
impl u64 {
    /// Smallest `u64` value (`0`).
    pub const MIN: u64 = 0u64;
    /// Largest `u64` value (`2^64 - 1`).
    pub const MAX: u64 = 0xffff_ffff_ffff_ffffu64;
    /// Bit width of `u64` (`64`).
    pub const BITS: u32 = 64u32;
    #[prim("u64.eq")] fn prim_eq(a: u64, b: u64) -> (eq: bool) ensures eq <==> (a == b);
    #[prim("u64.ne")] fn prim_ne(a: u64, b: u64) -> (ne: bool) ensures ne <==> (a != b);
    #[prim("u64.lt")] fn prim_lt(a: u64, b: u64) -> (lt: bool) ensures lt <==> ((a as Int) < (b as Int));
    #[prim("u64.le")] fn prim_le(a: u64, b: u64) -> (le: bool) ensures le <==> ((a as Int) <= (b as Int));
    /// Lossless widening into `u64` (prim `"u64.widen"`).
    #[prim("u64.widen")] pub(crate) fn widen<S: WidenSrc>(x: S) -> (r: u64) requires 0 <= x.to_int_spec() && x.to_int_spec() <= (u64::MAX as Int) ensures (r as Int) == x.to_int_spec();
    /// Wrapping addition modulo `2^64` (prim `"u64.wrapping_add"`).
    #[prim("u64.wrapping_add")] pub fn wrapping_add(self, rhs: u64) -> (r: u64) ensures (r as Int) == (self + rhs).rem_euclid(2.pow(64));
    /// Wrapping subtraction modulo `2^64` (prim `"u64.wrapping_sub"`).
    #[prim("u64.wrapping_sub")] pub fn wrapping_sub(self, rhs: u64) -> (r: u64) ensures (r as Int) == (self - rhs).rem_euclid(2.pow(64));
    /// Wrapping multiplication modulo `2^64` (prim `"u64.wrapping_mul"`).
    #[prim("u64.wrapping_mul")] pub fn wrapping_mul(self, rhs: u64) -> (r: u64) ensures (r as Int) == (self * rhs).rem_euclid(2.pow(64));
    /// Wrapping unsigned division (prim `"u64.wrapping_div"`).
    #[prim("u64.wrapping_div")] pub fn wrapping_div(self, rhs: u64) -> (r: u64) requires rhs != 0u64 ensures (r as Int) == (self as Int) / (rhs as Int);
    /// Wrapping unsigned remainder (prim `"u64.wrapping_rem"`).
    #[prim("u64.wrapping_rem")] pub fn wrapping_rem(self, rhs: u64) -> (r: u64) requires rhs != 0u64 ensures (r as Int) == (self as Int) % (rhs as Int);
    /// Wrapping left shift masking shift amount by `63` (prim `"u64.wrapping_shl"`).
    #[prim("u64.wrapping_shl")] pub fn wrapping_shl(self, rhs: u32) -> (r: u64) ensures r == (self << (rhs & 63u32));
    /// Wrapping logical right shift masking shift amount by `63` (prim `"u64.wrapping_shr"`).
    #[prim("u64.wrapping_shr")] pub fn wrapping_shr(self, rhs: u32) -> (r: u64) ensures r == (self >> (rhs & 63u32));
    /// Wrapping two's-complement negation modulo `2^64` (prim `"u64.wrapping_neg"`).
    #[prim("u64.wrapping_neg")] pub fn wrapping_neg(self) -> (r: u64) ensures (r as Int) == (-(self as Int)).rem_euclid(2.pow(64));
    /// Checked narrowing into `u64` (prim `"u64.narrow"`).
    #[prim("u64.narrow")] pub fn narrow<S: NarrowSrc>(x: S) -> (r: u64) requires 0 <= x.to_int_spec() && x.to_int_spec() <= (u64::MAX as Int) ensures (r as Int) == x.to_int_spec();
    /// Explicit low-64-bit truncation into `u64` (prim `"u64.truncate"`).
    #[prim("u64.truncate")] pub fn truncate<S: MachineInt>(x: S) -> (r: u64) ensures (r as Int) == x.to_int_spec().rem_euclid(2.pow(64));
    /// Same-width bit-preserving sign cast to `i64` (prim `"u64.cast_signed"`).
    #[prim("u64.cast_signed")] pub fn cast_signed(self) -> (r: i64) ensures (r as Int).rem_euclid(2.pow(64)) == (self as Int);
}
impl Copy for u64 { open(pub) fn copy(&self) -> (r: u64) ensures r == *self { *self } }
impl Eq for u64 { open fn eq(&self, other: &u64) -> (r: bool) ensures r <==> (*self == *other) { u64::prim_eq(*self, *other) } law eq_spec(a, b) by crush([Self::eq]); }
impl Ord for u64 { open fn cmp(&self, other: &u64) -> Ordering { if u64::prim_lt(*self, *other) { Ordering::Less } else if u64::prim_eq(*self, *other) { Ordering::Equal } else { Ordering::Greater } } law cmp_eq(a, b) by crush([Self::cmp]); law cmp_antisym(a, b) by crush([Self::cmp, Ordering::reverse]); law cmp_trans(a, b, c) by crush([Self::cmp]); }
impl Add for u64 { type Output = u64; open(pub) fn add_ok(self, rhs: u64) -> (ok: bool) ensures ok == (self + rhs <= u64::MAX) { self <= (u64::MAX - rhs) } #[prim("u64.add_chk")] fn add(self, rhs: u64) -> (r: u64) ensures (r as Int) == self + rhs; }
impl Sub for u64 { type Output = u64; open(pub) fn sub_ok(self, rhs: u64) -> (ok: bool) ensures ok == (self - rhs >= 0) { self >= rhs } #[prim("u64.sub_chk")] fn sub(self, rhs: u64) -> (r: u64) ensures (r as Int) == self - rhs; }
impl Mul for u64 { type Output = u64; open(pub) fn mul_ok(self, rhs: u64) -> (ok: bool) ensures ok == (self * rhs <= u64::MAX) { rhs == 0u64 || self <= (u64::MAX / rhs) } #[prim("u64.mul_chk")] fn mul(self, rhs: u64) -> (r: u64) ensures (r as Int) == self * rhs; }
impl Div for u64 { type Output = u64; open(pub) fn div_ok(self, rhs: u64) -> (ok: bool) ensures ok == (rhs != 0u64) { rhs != 0u64 } #[prim("u64.div_chk")] fn div(self, rhs: u64) -> (r: u64) ensures (r as Int) == (self as Int) / (rhs as Int); }
impl Rem for u64 { type Output = u64; open(pub) fn rem_ok(self, rhs: u64) -> (ok: bool) ensures ok == (rhs != 0u64) { rhs != 0u64 } #[prim("u64.rem_chk")] fn rem(self, rhs: u64) -> (r: u64) ensures (r as Int) == (self as Int) % (rhs as Int); }
impl Shl<u32> for u64 { type Output = u64; open(pub) fn shl_ok(self, rhs: u32) -> (ok: bool) ensures ok == (rhs < u64::BITS) { rhs < u64::BITS } #[prim("u64.shl_chk")] fn shl(self, rhs: u32) -> u64; }
impl Shr<u32> for u64 { type Output = u64; open(pub) fn shr_ok(self, rhs: u32) -> (ok: bool) ensures ok == (rhs < u64::BITS) { rhs < u64::BITS } #[prim("u64.shr_chk")] fn shr(self, rhs: u32) -> u64; }
impl BitAnd for u64 { type Output = u64; #[prim("u64.bitand")] fn bitand(self, rhs: u64) -> u64; }
impl BitOr for u64 { type Output = u64; #[prim("u64.bitor")] fn bitor(self, rhs: u64) -> u64; }
impl BitXor for u64 { type Output = u64; #[prim("u64.bitxor")] fn bitxor(self, rhs: u64) -> u64; }
impl Not for u64 { type Output = u64; #[prim("u64.bitnot")] fn not(self) -> u64; }
impl MachineInt for u64 { open(pub) ghost fn to_int_spec(self) -> Int { self as Int } }
impl NarrowSrc for u64 { open(pub) ghost fn to_int_spec(self) -> Int { self as Int } }
impl WidenSrc for u64 { open(pub) ghost fn to_int_spec(self) -> Int { self as Int } }

/// Pointer-sized unsigned 64-bit integer (`USize` in the kernel, prim `"usize"`).
#[prim("usize")]
pub type usize;
impl usize {
    /// Smallest `usize` value (`0`).
    pub const MIN: usize = 0usize;
    /// Largest `usize` value (`2^64 - 1`).
    pub const MAX: usize = 0xffff_ffff_ffff_ffffusize;
    /// Bit width of `usize` (`64`).
    pub const BITS: u32 = 64u32;
    #[prim("usize.eq")] fn prim_eq(a: usize, b: usize) -> (eq: bool) ensures eq <==> (a == b);
    #[prim("usize.ne")] fn prim_ne(a: usize, b: usize) -> (ne: bool) ensures ne <==> (a != b);
    #[prim("usize.lt")] fn prim_lt(a: usize, b: usize) -> (lt: bool) ensures lt <==> ((a as Int) < (b as Int));
    #[prim("usize.le")] fn prim_le(a: usize, b: usize) -> (le: bool) ensures le <==> ((a as Int) <= (b as Int));
    /// Lossless widening into `usize` (prim `"usize.widen"`).
    #[prim("usize.widen")] pub(crate) fn widen<S: WidenSrc>(x: S) -> (r: usize) requires 0 <= x.to_int_spec() && x.to_int_spec() <= (usize::MAX as Int) ensures (r as Int) == x.to_int_spec();
    /// Wrapping addition modulo `2^64` (prim `"usize.wrapping_add"`).
    #[prim("usize.wrapping_add")] pub fn wrapping_add(self, rhs: usize) -> (r: usize) ensures (r as Int) == (self + rhs).rem_euclid(2.pow(64));
    /// Wrapping subtraction modulo `2^64` (prim `"usize.wrapping_sub"`).
    #[prim("usize.wrapping_sub")] pub fn wrapping_sub(self, rhs: usize) -> (r: usize) ensures (r as Int) == (self - rhs).rem_euclid(2.pow(64));
    /// Wrapping multiplication modulo `2^64` (prim `"usize.wrapping_mul"`).
    #[prim("usize.wrapping_mul")] pub fn wrapping_mul(self, rhs: usize) -> (r: usize) ensures (r as Int) == (self * rhs).rem_euclid(2.pow(64));
    /// Wrapping unsigned division (prim `"usize.wrapping_div"`).
    #[prim("usize.wrapping_div")] pub fn wrapping_div(self, rhs: usize) -> (r: usize) requires rhs != 0usize ensures (r as Int) == (self as Int) / (rhs as Int);
    /// Wrapping unsigned remainder (prim `"usize.wrapping_rem"`).
    #[prim("usize.wrapping_rem")] pub fn wrapping_rem(self, rhs: usize) -> (r: usize) requires rhs != 0usize ensures (r as Int) == (self as Int) % (rhs as Int);
    /// Wrapping left shift masking shift amount by `63` (prim `"usize.wrapping_shl"`).
    #[prim("usize.wrapping_shl")] pub fn wrapping_shl(self, rhs: u32) -> (r: usize) ensures r == (self << (rhs & 63u32));
    /// Wrapping logical right shift masking shift amount by `63` (prim `"usize.wrapping_shr"`).
    #[prim("usize.wrapping_shr")] pub fn wrapping_shr(self, rhs: u32) -> (r: usize) ensures r == (self >> (rhs & 63u32));
    /// Wrapping two's-complement negation modulo `2^64` (prim `"usize.wrapping_neg"`).
    #[prim("usize.wrapping_neg")] pub fn wrapping_neg(self) -> (r: usize) ensures (r as Int) == (-(self as Int)).rem_euclid(2.pow(64));
    /// Checked narrowing into `usize` (prim `"usize.narrow"`).
    #[prim("usize.narrow")] pub fn narrow<S: NarrowSrc>(x: S) -> (r: usize) requires 0 <= x.to_int_spec() && x.to_int_spec() <= (usize::MAX as Int) ensures (r as Int) == x.to_int_spec();
    /// Explicit low-64-bit truncation into `usize` (prim `"usize.truncate"`).
    #[prim("usize.truncate")] pub fn truncate<S: MachineInt>(x: S) -> (r: usize) ensures (r as Int) == x.to_int_spec().rem_euclid(2.pow(64));
    /// Same-width bit-preserving sign cast to `isize` (prim `"usize.cast_signed"`).
    #[prim("usize.cast_signed")] pub fn cast_signed(self) -> (r: isize) ensures (r as Int).rem_euclid(2.pow(64)) == (self as Int);
}
impl Copy for usize { open(pub) fn copy(&self) -> (r: usize) ensures r == *self { *self } }
impl Eq for usize { open fn eq(&self, other: &usize) -> (r: bool) ensures r <==> (*self == *other) { usize::prim_eq(*self, *other) } law eq_spec(a, b) by crush([Self::eq]); }
impl Ord for usize { open fn cmp(&self, other: &usize) -> Ordering { if usize::prim_lt(*self, *other) { Ordering::Less } else if usize::prim_eq(*self, *other) { Ordering::Equal } else { Ordering::Greater } } law cmp_eq(a, b) by crush([Self::cmp]); law cmp_antisym(a, b) by crush([Self::cmp, Ordering::reverse]); law cmp_trans(a, b, c) by crush([Self::cmp]); }
impl Add for usize { type Output = usize; open(pub) fn add_ok(self, rhs: usize) -> (ok: bool) ensures ok == (self + rhs <= usize::MAX) { self <= (usize::MAX - rhs) } #[prim("usize.add_chk")] fn add(self, rhs: usize) -> (r: usize) ensures (r as Int) == self + rhs; }
impl Sub for usize { type Output = usize; open(pub) fn sub_ok(self, rhs: usize) -> (ok: bool) ensures ok == (self - rhs >= 0) { self >= rhs } #[prim("usize.sub_chk")] fn sub(self, rhs: usize) -> (r: usize) ensures (r as Int) == self - rhs; }
impl Mul for usize { type Output = usize; open(pub) fn mul_ok(self, rhs: usize) -> (ok: bool) ensures ok == (self * rhs <= usize::MAX) { rhs == 0usize || self <= (usize::MAX / rhs) } #[prim("usize.mul_chk")] fn mul(self, rhs: usize) -> (r: usize) ensures (r as Int) == self * rhs; }
impl Div for usize { type Output = usize; open(pub) fn div_ok(self, rhs: usize) -> (ok: bool) ensures ok == (rhs != 0usize) { rhs != 0usize } #[prim("usize.div_chk")] fn div(self, rhs: usize) -> (r: usize) ensures (r as Int) == (self as Int) / (rhs as Int); }
impl Rem for usize { type Output = usize; open(pub) fn rem_ok(self, rhs: usize) -> (ok: bool) ensures ok == (rhs != 0usize) { rhs != 0usize } #[prim("usize.rem_chk")] fn rem(self, rhs: usize) -> (r: usize) ensures (r as Int) == (self as Int) % (rhs as Int); }
impl Shl<u32> for usize { type Output = usize; open(pub) fn shl_ok(self, rhs: u32) -> (ok: bool) ensures ok == (rhs < usize::BITS) { rhs < usize::BITS } #[prim("usize.shl_chk")] fn shl(self, rhs: u32) -> usize; }
impl Shr<u32> for usize { type Output = usize; open(pub) fn shr_ok(self, rhs: u32) -> (ok: bool) ensures ok == (rhs < usize::BITS) { rhs < usize::BITS } #[prim("usize.shr_chk")] fn shr(self, rhs: u32) -> usize; }
impl BitAnd for usize { type Output = usize; #[prim("usize.bitand")] fn bitand(self, rhs: usize) -> usize; }
impl BitOr for usize { type Output = usize; #[prim("usize.bitor")] fn bitor(self, rhs: usize) -> usize; }
impl BitXor for usize { type Output = usize; #[prim("usize.bitxor")] fn bitxor(self, rhs: usize) -> usize; }
impl Not for usize { type Output = usize; #[prim("usize.bitnot")] fn not(self) -> usize; }
impl MachineInt for usize { open(pub) ghost fn to_int_spec(self) -> Int { self as Int } }
impl NarrowSrc for usize { open(pub) ghost fn to_int_spec(self) -> Int { self as Int } }
impl WidenSrc for usize { open(pub) ghost fn to_int_spec(self) -> Int { self as Int } }

/// Signed two's-complement 8-bit integer (`Int8` in the kernel, prim `"i8"`).
#[prim("i8")]
pub type i8;
impl i8 {
    /// Smallest `i8` value (`-128`).
    pub const MIN: i8 = -128i8;
    /// Largest `i8` value (`127`).
    pub const MAX: i8 = 127i8;
    /// Bit width of `i8` (`8`).
    pub const BITS: u32 = 8u32;
    #[prim("i8.eq")] fn prim_eq(a: i8, b: i8) -> (eq: bool) ensures eq <==> (a == b);
    #[prim("i8.ne")] fn prim_ne(a: i8, b: i8) -> (ne: bool) ensures ne <==> (a != b);
    #[prim("i8.lt")] fn prim_lt(a: i8, b: i8) -> (lt: bool) ensures lt <==> ((a as Int) < (b as Int));
    #[prim("i8.le")] fn prim_le(a: i8, b: i8) -> (le: bool) ensures le <==> ((a as Int) <= (b as Int));
    /// Lossless widening into `i8` (prim `"i8.widen"`).
    #[prim("i8.widen")] pub(crate) fn widen<S: WidenSrc>(x: S) -> (r: i8) requires (i8::MIN as Int) <= x.to_int_spec() && x.to_int_spec() <= (i8::MAX as Int) ensures (r as Int) == x.to_int_spec();
    /// Wrapping signed addition modulo `2^8` (prim `"i8.wrapping_add"`).
    #[prim("i8.wrapping_add")] pub fn wrapping_add(self, rhs: i8) -> (r: i8) ensures (r as Int).rem_euclid(2.pow(8)) == (self + rhs).rem_euclid(2.pow(8));
    /// Wrapping signed subtraction modulo `2^8` (prim `"i8.wrapping_sub"`).
    #[prim("i8.wrapping_sub")] pub fn wrapping_sub(self, rhs: i8) -> (r: i8) ensures (r as Int).rem_euclid(2.pow(8)) == (self - rhs).rem_euclid(2.pow(8));
    /// Wrapping signed multiplication modulo `2^8` (prim `"i8.wrapping_mul"`).
    #[prim("i8.wrapping_mul")] pub fn wrapping_mul(self, rhs: i8) -> (r: i8) ensures (r as Int).rem_euclid(2.pow(8)) == (self * rhs).rem_euclid(2.pow(8));
    /// Wrapping signed truncating division (`MIN / -1 == MIN`, prim `"i8.wrapping_div"`).
    #[prim("i8.wrapping_div")] pub fn wrapping_div(self, rhs: i8) -> (r: i8) requires rhs != 0i8 ensures (r as Int).rem_euclid(2.pow(8)) == ((self as Int) / (rhs as Int)).rem_euclid(2.pow(8));
    /// Wrapping signed truncating remainder (`MIN % -1 == 0`, prim `"i8.wrapping_rem"`).
    #[prim("i8.wrapping_rem")] pub fn wrapping_rem(self, rhs: i8) -> (r: i8) requires rhs != 0i8 ensures (r as Int) == (self as Int) % (rhs as Int);
    /// Wrapping left shift masking shift amount by `7` (prim `"i8.wrapping_shl"`).
    #[prim("i8.wrapping_shl")] pub fn wrapping_shl(self, rhs: u32) -> (r: i8) ensures r == (self << (rhs & 7u32));
    /// Wrapping arithmetic right shift masking shift amount by `7` (prim `"i8.wrapping_shr"`).
    #[prim("i8.wrapping_shr")] pub fn wrapping_shr(self, rhs: u32) -> (r: i8) ensures r == (self >> (rhs & 7u32));
    /// Wrapping two's-complement negation (`MIN.wrapping_neg() == MIN`, prim `"i8.wrapping_neg"`).
    #[prim("i8.wrapping_neg")] pub fn wrapping_neg(self) -> (r: i8) ensures (r as Int).rem_euclid(2.pow(8)) == (-(self as Int)).rem_euclid(2.pow(8));
    /// Checked narrowing into `i8` (prim `"i8.narrow"`).
    #[prim("i8.narrow")] pub fn narrow<S: NarrowSrc>(x: S) -> (r: i8) requires (i8::MIN as Int) <= x.to_int_spec() && x.to_int_spec() <= (i8::MAX as Int) ensures (r as Int) == x.to_int_spec();
    /// Explicit low-8-bit two's-complement truncation into `i8` (prim `"i8.truncate"`).
    #[prim("i8.truncate")] pub fn truncate<S: MachineInt>(x: S) -> (r: i8) ensures (r as Int).rem_euclid(2.pow(8)) == x.to_int_spec().rem_euclid(2.pow(8));
    /// Same-width bit-preserving sign cast to `u8` (prim `"i8.cast_unsigned"`).
    #[prim("i8.cast_unsigned")] pub fn cast_unsigned(self) -> (r: u8) ensures (r as Int) == (self as Int).rem_euclid(2.pow(8));
}
impl Copy for i8 { open(pub) fn copy(&self) -> (r: i8) ensures r == *self { *self } }
impl Eq for i8 { open fn eq(&self, other: &i8) -> (r: bool) ensures r <==> (*self == *other) { i8::prim_eq(*self, *other) } law eq_spec(a, b) by crush([Self::eq]); }
impl Ord for i8 { open fn cmp(&self, other: &i8) -> Ordering { if i8::prim_lt(*self, *other) { Ordering::Less } else if i8::prim_eq(*self, *other) { Ordering::Equal } else { Ordering::Greater } } law cmp_eq(a, b) by crush([Self::cmp]); law cmp_antisym(a, b) by crush([Self::cmp, Ordering::reverse]); law cmp_trans(a, b, c) by crush([Self::cmp]); }
impl Add for i8 { type Output = i8; open(pub) fn add_ok(self, rhs: i8) -> (ok: bool) ensures ok == (i8::MIN <= self + rhs && self + rhs <= i8::MAX) { if rhs >= 0i8 { self <= (i8::MAX - rhs) } else { self >= (i8::MIN - rhs) } } #[prim("i8.add_chk")] fn add(self, rhs: i8) -> (r: i8) ensures (r as Int) == self + rhs; }
impl Sub for i8 { type Output = i8; open(pub) fn sub_ok(self, rhs: i8) -> (ok: bool) ensures ok == (i8::MIN <= self - rhs && self - rhs <= i8::MAX) { if rhs >= 0i8 { self >= (i8::MIN + rhs) } else { self <= (i8::MAX + rhs) } } #[prim("i8.sub_chk")] fn sub(self, rhs: i8) -> (r: i8) ensures (r as Int) == self - rhs; }
impl Mul for i8 { type Output = i8; open(pub) fn mul_ok(self, rhs: i8) -> (ok: bool) ensures ok == (i8::MIN <= self * rhs && self * rhs <= i8::MAX) { let p: i16 = (self as i16) * (rhs as i16); (i8::MIN as i16) <= p && p <= (i8::MAX as i16) } #[prim("i8.mul_chk")] fn mul(self, rhs: i8) -> (r: i8) ensures (r as Int) == self * rhs; }
impl Div for i8 { type Output = i8; open(pub) fn div_ok(self, rhs: i8) -> (ok: bool) ensures ok == (rhs != 0i8 && !(self == i8::MIN && rhs == -1i8)) { rhs != 0i8 && !(self == i8::MIN && rhs == -1i8) } #[prim("i8.div_chk")] fn div(self, rhs: i8) -> (r: i8) ensures (r as Int) == (self as Int) / (rhs as Int); }
impl Rem for i8 { type Output = i8; open(pub) fn rem_ok(self, rhs: i8) -> (ok: bool) ensures ok == (rhs != 0i8 && !(self == i8::MIN && rhs == -1i8)) { rhs != 0i8 && !(self == i8::MIN && rhs == -1i8) } #[prim("i8.rem_chk")] fn rem(self, rhs: i8) -> (r: i8) ensures (r as Int) == (self as Int) % (rhs as Int); }
impl Neg for i8 { type Output = i8; open(pub) fn neg_ok(self) -> (ok: bool) ensures ok == (self != i8::MIN) { self != i8::MIN } #[prim("i8.neg_chk")] fn neg(self) -> (r: i8) ensures (r as Int) == -(self as Int); }
impl Shl<u32> for i8 { type Output = i8; open(pub) fn shl_ok(self, rhs: u32) -> (ok: bool) ensures ok == (rhs < i8::BITS) { rhs < i8::BITS } #[prim("i8.shl_chk")] fn shl(self, rhs: u32) -> i8; }
impl Shr<u32> for i8 { type Output = i8; open(pub) fn shr_ok(self, rhs: u32) -> (ok: bool) ensures ok == (rhs < i8::BITS) { rhs < i8::BITS } #[prim("i8.shr_chk")] fn shr(self, rhs: u32) -> i8; }
impl BitAnd for i8 { type Output = i8; #[prim("i8.bitand")] fn bitand(self, rhs: i8) -> i8; }
impl BitOr for i8 { type Output = i8; #[prim("i8.bitor")] fn bitor(self, rhs: i8) -> i8; }
impl BitXor for i8 { type Output = i8; #[prim("i8.bitxor")] fn bitxor(self, rhs: i8) -> i8; }
impl Not for i8 { type Output = i8; #[prim("i8.bitnot")] fn not(self) -> i8; }
impl MachineInt for i8 { open(pub) ghost fn to_int_spec(self) -> Int { self as Int } }
impl NarrowSrc for i8 { open(pub) ghost fn to_int_spec(self) -> Int { self as Int } }
impl WidenSrc for i8 { open(pub) ghost fn to_int_spec(self) -> Int { self as Int } }

/// Signed two's-complement 16-bit integer (`Int16` in the kernel, prim `"i16"`).
#[prim("i16")]
pub type i16;
impl i16 {
    /// Smallest `i16` value (`-32_768`).
    pub const MIN: i16 = -32_768i16;
    /// Largest `i16` value (`32_767`).
    pub const MAX: i16 = 32_767i16;
    /// Bit width of `i16` (`16`).
    pub const BITS: u32 = 16u32;
    #[prim("i16.eq")] fn prim_eq(a: i16, b: i16) -> (eq: bool) ensures eq <==> (a == b);
    #[prim("i16.ne")] fn prim_ne(a: i16, b: i16) -> (ne: bool) ensures ne <==> (a != b);
    #[prim("i16.lt")] fn prim_lt(a: i16, b: i16) -> (lt: bool) ensures lt <==> ((a as Int) < (b as Int));
    #[prim("i16.le")] fn prim_le(a: i16, b: i16) -> (le: bool) ensures le <==> ((a as Int) <= (b as Int));
    /// Lossless widening into `i16` (prim `"i16.widen"`).
    #[prim("i16.widen")] pub(crate) fn widen<S: WidenSrc>(x: S) -> (r: i16) requires (i16::MIN as Int) <= x.to_int_spec() && x.to_int_spec() <= (i16::MAX as Int) ensures (r as Int) == x.to_int_spec();
    /// Wrapping signed addition modulo `2^16` (prim `"i16.wrapping_add"`).
    #[prim("i16.wrapping_add")] pub fn wrapping_add(self, rhs: i16) -> (r: i16) ensures (r as Int).rem_euclid(2.pow(16)) == (self + rhs).rem_euclid(2.pow(16));
    /// Wrapping signed subtraction modulo `2^16` (prim `"i16.wrapping_sub"`).
    #[prim("i16.wrapping_sub")] pub fn wrapping_sub(self, rhs: i16) -> (r: i16) ensures (r as Int).rem_euclid(2.pow(16)) == (self - rhs).rem_euclid(2.pow(16));
    /// Wrapping signed multiplication modulo `2^16` (prim `"i16.wrapping_mul"`).
    #[prim("i16.wrapping_mul")] pub fn wrapping_mul(self, rhs: i16) -> (r: i16) ensures (r as Int).rem_euclid(2.pow(16)) == (self * rhs).rem_euclid(2.pow(16));
    /// Wrapping signed truncating division (`MIN / -1 == MIN`, prim `"i16.wrapping_div"`).
    #[prim("i16.wrapping_div")] pub fn wrapping_div(self, rhs: i16) -> (r: i16) requires rhs != 0i16 ensures (r as Int).rem_euclid(2.pow(16)) == ((self as Int) / (rhs as Int)).rem_euclid(2.pow(16));
    /// Wrapping signed truncating remainder (`MIN % -1 == 0`, prim `"i16.wrapping_rem"`).
    #[prim("i16.wrapping_rem")] pub fn wrapping_rem(self, rhs: i16) -> (r: i16) requires rhs != 0i16 ensures (r as Int) == (self as Int) % (rhs as Int);
    /// Wrapping left shift masking shift amount by `15` (prim `"i16.wrapping_shl"`).
    #[prim("i16.wrapping_shl")] pub fn wrapping_shl(self, rhs: u32) -> (r: i16) ensures r == (self << (rhs & 15u32));
    /// Wrapping arithmetic right shift masking shift amount by `15` (prim `"i16.wrapping_shr"`).
    #[prim("i16.wrapping_shr")] pub fn wrapping_shr(self, rhs: u32) -> (r: i16) ensures r == (self >> (rhs & 15u32));
    /// Wrapping two's-complement negation (`MIN.wrapping_neg() == MIN`, prim `"i16.wrapping_neg"`).
    #[prim("i16.wrapping_neg")] pub fn wrapping_neg(self) -> (r: i16) ensures (r as Int).rem_euclid(2.pow(16)) == (-(self as Int)).rem_euclid(2.pow(16));
    /// Checked narrowing into `i16` (prim `"i16.narrow"`).
    #[prim("i16.narrow")] pub fn narrow<S: NarrowSrc>(x: S) -> (r: i16) requires (i16::MIN as Int) <= x.to_int_spec() && x.to_int_spec() <= (i16::MAX as Int) ensures (r as Int) == x.to_int_spec();
    /// Explicit low-16-bit two's-complement truncation into `i16` (prim `"i16.truncate"`).
    #[prim("i16.truncate")] pub fn truncate<S: MachineInt>(x: S) -> (r: i16) ensures (r as Int).rem_euclid(2.pow(16)) == x.to_int_spec().rem_euclid(2.pow(16));
    /// Same-width bit-preserving sign cast to `u16` (prim `"i16.cast_unsigned"`).
    #[prim("i16.cast_unsigned")] pub fn cast_unsigned(self) -> (r: u16) ensures (r as Int) == (self as Int).rem_euclid(2.pow(16));
}
impl Copy for i16 { open(pub) fn copy(&self) -> (r: i16) ensures r == *self { *self } }
impl Eq for i16 { open fn eq(&self, other: &i16) -> (r: bool) ensures r <==> (*self == *other) { i16::prim_eq(*self, *other) } law eq_spec(a, b) by crush([Self::eq]); }
impl Ord for i16 { open fn cmp(&self, other: &i16) -> Ordering { if i16::prim_lt(*self, *other) { Ordering::Less } else if i16::prim_eq(*self, *other) { Ordering::Equal } else { Ordering::Greater } } law cmp_eq(a, b) by crush([Self::cmp]); law cmp_antisym(a, b) by crush([Self::cmp, Ordering::reverse]); law cmp_trans(a, b, c) by crush([Self::cmp]); }
impl Add for i16 { type Output = i16; open(pub) fn add_ok(self, rhs: i16) -> (ok: bool) ensures ok == (i16::MIN <= self + rhs && self + rhs <= i16::MAX) { if rhs >= 0i16 { self <= (i16::MAX - rhs) } else { self >= (i16::MIN - rhs) } } #[prim("i16.add_chk")] fn add(self, rhs: i16) -> (r: i16) ensures (r as Int) == self + rhs; }
impl Sub for i16 { type Output = i16; open(pub) fn sub_ok(self, rhs: i16) -> (ok: bool) ensures ok == (i16::MIN <= self - rhs && self - rhs <= i16::MAX) { if rhs >= 0i16 { self >= (i16::MIN + rhs) } else { self <= (i16::MAX + rhs) } } #[prim("i16.sub_chk")] fn sub(self, rhs: i16) -> (r: i16) ensures (r as Int) == self - rhs; }
impl Mul for i16 { type Output = i16; open(pub) fn mul_ok(self, rhs: i16) -> (ok: bool) ensures ok == (i16::MIN <= self * rhs && self * rhs <= i16::MAX) { let p: i32 = (self as i32) * (rhs as i32); (i16::MIN as i32) <= p && p <= (i16::MAX as i32) } #[prim("i16.mul_chk")] fn mul(self, rhs: i16) -> (r: i16) ensures (r as Int) == self * rhs; }
impl Div for i16 { type Output = i16; open(pub) fn div_ok(self, rhs: i16) -> (ok: bool) ensures ok == (rhs != 0i16 && !(self == i16::MIN && rhs == -1i16)) { rhs != 0i16 && !(self == i16::MIN && rhs == -1i16) } #[prim("i16.div_chk")] fn div(self, rhs: i16) -> (r: i16) ensures (r as Int) == (self as Int) / (rhs as Int); }
impl Rem for i16 { type Output = i16; open(pub) fn rem_ok(self, rhs: i16) -> (ok: bool) ensures ok == (rhs != 0i16 && !(self == i16::MIN && rhs == -1i16)) { rhs != 0i16 && !(self == i16::MIN && rhs == -1i16) } #[prim("i16.rem_chk")] fn rem(self, rhs: i16) -> (r: i16) ensures (r as Int) == (self as Int) % (rhs as Int); }
impl Neg for i16 { type Output = i16; open(pub) fn neg_ok(self) -> (ok: bool) ensures ok == (self != i16::MIN) { self != i16::MIN } #[prim("i16.neg_chk")] fn neg(self) -> (r: i16) ensures (r as Int) == -(self as Int); }
impl Shl<u32> for i16 { type Output = i16; open(pub) fn shl_ok(self, rhs: u32) -> (ok: bool) ensures ok == (rhs < i16::BITS) { rhs < i16::BITS } #[prim("i16.shl_chk")] fn shl(self, rhs: u32) -> i16; }
impl Shr<u32> for i16 { type Output = i16; open(pub) fn shr_ok(self, rhs: u32) -> (ok: bool) ensures ok == (rhs < i16::BITS) { rhs < i16::BITS } #[prim("i16.shr_chk")] fn shr(self, rhs: u32) -> i16; }
impl BitAnd for i16 { type Output = i16; #[prim("i16.bitand")] fn bitand(self, rhs: i16) -> i16; }
impl BitOr for i16 { type Output = i16; #[prim("i16.bitor")] fn bitor(self, rhs: i16) -> i16; }
impl BitXor for i16 { type Output = i16; #[prim("i16.bitxor")] fn bitxor(self, rhs: i16) -> i16; }
impl Not for i16 { type Output = i16; #[prim("i16.bitnot")] fn not(self) -> i16; }
impl MachineInt for i16 { open(pub) ghost fn to_int_spec(self) -> Int { self as Int } }
impl NarrowSrc for i16 { open(pub) ghost fn to_int_spec(self) -> Int { self as Int } }
impl WidenSrc for i16 { open(pub) ghost fn to_int_spec(self) -> Int { self as Int } }

/// Signed two's-complement 32-bit integer (`Int32` in the kernel, prim `"i32"`).
#[prim("i32")]
pub type i32;
impl i32 {
    /// Smallest `i32` value (`-2_147_483_648`).
    pub const MIN: i32 = -2_147_483_648i32;
    /// Largest `i32` value (`2_147_483_647`).
    pub const MAX: i32 = 2_147_483_647i32;
    /// Bit width of `i32` (`32`).
    pub const BITS: u32 = 32u32;
    #[prim("i32.eq")] fn prim_eq(a: i32, b: i32) -> (eq: bool) ensures eq <==> (a == b);
    #[prim("i32.ne")] fn prim_ne(a: i32, b: i32) -> (ne: bool) ensures ne <==> (a != b);
    #[prim("i32.lt")] fn prim_lt(a: i32, b: i32) -> (lt: bool) ensures lt <==> ((a as Int) < (b as Int));
    #[prim("i32.le")] fn prim_le(a: i32, b: i32) -> (le: bool) ensures le <==> ((a as Int) <= (b as Int));
    /// Lossless widening into `i32` (prim `"i32.widen"`).
    #[prim("i32.widen")] pub(crate) fn widen<S: WidenSrc>(x: S) -> (r: i32) requires (i32::MIN as Int) <= x.to_int_spec() && x.to_int_spec() <= (i32::MAX as Int) ensures (r as Int) == x.to_int_spec();
    /// Wrapping signed addition modulo `2^32` (prim `"i32.wrapping_add"`).
    #[prim("i32.wrapping_add")] pub fn wrapping_add(self, rhs: i32) -> (r: i32) ensures (r as Int).rem_euclid(2.pow(32)) == (self + rhs).rem_euclid(2.pow(32));
    /// Wrapping signed subtraction modulo `2^32` (prim `"i32.wrapping_sub"`).
    #[prim("i32.wrapping_sub")] pub fn wrapping_sub(self, rhs: i32) -> (r: i32) ensures (r as Int).rem_euclid(2.pow(32)) == (self - rhs).rem_euclid(2.pow(32));
    /// Wrapping signed multiplication modulo `2^32` (prim `"i32.wrapping_mul"`).
    #[prim("i32.wrapping_mul")] pub fn wrapping_mul(self, rhs: i32) -> (r: i32) ensures (r as Int).rem_euclid(2.pow(32)) == (self * rhs).rem_euclid(2.pow(32));
    /// Wrapping signed truncating division (`MIN / -1 == MIN`, prim `"i32.wrapping_div"`).
    #[prim("i32.wrapping_div")] pub fn wrapping_div(self, rhs: i32) -> (r: i32) requires rhs != 0i32 ensures (r as Int).rem_euclid(2.pow(32)) == ((self as Int) / (rhs as Int)).rem_euclid(2.pow(32));
    /// Wrapping signed truncating remainder (`MIN % -1 == 0`, prim `"i32.wrapping_rem"`).
    #[prim("i32.wrapping_rem")] pub fn wrapping_rem(self, rhs: i32) -> (r: i32) requires rhs != 0i32 ensures (r as Int) == (self as Int) % (rhs as Int);
    /// Wrapping left shift masking shift amount by `31` (prim `"i32.wrapping_shl"`).
    #[prim("i32.wrapping_shl")] pub fn wrapping_shl(self, rhs: u32) -> (r: i32) ensures r == (self << (rhs & 31u32));
    /// Wrapping arithmetic right shift masking shift amount by `31` (prim `"i32.wrapping_shr"`).
    #[prim("i32.wrapping_shr")] pub fn wrapping_shr(self, rhs: u32) -> (r: i32) ensures r == (self >> (rhs & 31u32));
    /// Wrapping two's-complement negation (`MIN.wrapping_neg() == MIN`, prim `"i32.wrapping_neg"`).
    #[prim("i32.wrapping_neg")] pub fn wrapping_neg(self) -> (r: i32) ensures (r as Int).rem_euclid(2.pow(32)) == (-(self as Int)).rem_euclid(2.pow(32));
    /// Checked narrowing into `i32` (prim `"i32.narrow"`).
    #[prim("i32.narrow")] pub fn narrow<S: NarrowSrc>(x: S) -> (r: i32) requires (i32::MIN as Int) <= x.to_int_spec() && x.to_int_spec() <= (i32::MAX as Int) ensures (r as Int) == x.to_int_spec();
    /// Explicit low-32-bit two's-complement truncation into `i32` (prim `"i32.truncate"`).
    #[prim("i32.truncate")] pub fn truncate<S: MachineInt>(x: S) -> (r: i32) ensures (r as Int).rem_euclid(2.pow(32)) == x.to_int_spec().rem_euclid(2.pow(32));
    /// Same-width bit-preserving sign cast to `u32` (prim `"i32.cast_unsigned"`).
    #[prim("i32.cast_unsigned")] pub fn cast_unsigned(self) -> (r: u32) ensures (r as Int) == (self as Int).rem_euclid(2.pow(32));
}
impl Copy for i32 { open(pub) fn copy(&self) -> (r: i32) ensures r == *self { *self } }
impl Eq for i32 { open fn eq(&self, other: &i32) -> (r: bool) ensures r <==> (*self == *other) { i32::prim_eq(*self, *other) } law eq_spec(a, b) by crush([Self::eq]); }
impl Ord for i32 { open fn cmp(&self, other: &i32) -> Ordering { if i32::prim_lt(*self, *other) { Ordering::Less } else if i32::prim_eq(*self, *other) { Ordering::Equal } else { Ordering::Greater } } law cmp_eq(a, b) by crush([Self::cmp]); law cmp_antisym(a, b) by crush([Self::cmp, Ordering::reverse]); law cmp_trans(a, b, c) by crush([Self::cmp]); }
impl Add for i32 { type Output = i32; open(pub) fn add_ok(self, rhs: i32) -> (ok: bool) ensures ok == (i32::MIN <= self + rhs && self + rhs <= i32::MAX) { if rhs >= 0i32 { self <= (i32::MAX - rhs) } else { self >= (i32::MIN - rhs) } } #[prim("i32.add_chk")] fn add(self, rhs: i32) -> (r: i32) ensures (r as Int) == self + rhs; }
impl Sub for i32 { type Output = i32; open(pub) fn sub_ok(self, rhs: i32) -> (ok: bool) ensures ok == (i32::MIN <= self - rhs && self - rhs <= i32::MAX) { if rhs >= 0i32 { self >= (i32::MIN + rhs) } else { self <= (i32::MAX + rhs) } } #[prim("i32.sub_chk")] fn sub(self, rhs: i32) -> (r: i32) ensures (r as Int) == self - rhs; }
impl Mul for i32 { type Output = i32; open(pub) fn mul_ok(self, rhs: i32) -> (ok: bool) ensures ok == (i32::MIN <= self * rhs && self * rhs <= i32::MAX) { let p: i64 = (self as i64) * (rhs as i64); (i32::MIN as i64) <= p && p <= (i32::MAX as i64) } #[prim("i32.mul_chk")] fn mul(self, rhs: i32) -> (r: i32) ensures (r as Int) == self * rhs; }
impl Div for i32 { type Output = i32; open(pub) fn div_ok(self, rhs: i32) -> (ok: bool) ensures ok == (rhs != 0i32 && !(self == i32::MIN && rhs == -1i32)) { rhs != 0i32 && !(self == i32::MIN && rhs == -1i32) } #[prim("i32.div_chk")] fn div(self, rhs: i32) -> (r: i32) ensures (r as Int) == (self as Int) / (rhs as Int); }
impl Rem for i32 { type Output = i32; open(pub) fn rem_ok(self, rhs: i32) -> (ok: bool) ensures ok == (rhs != 0i32 && !(self == i32::MIN && rhs == -1i32)) { rhs != 0i32 && !(self == i32::MIN && rhs == -1i32) } #[prim("i32.rem_chk")] fn rem(self, rhs: i32) -> (r: i32) ensures (r as Int) == (self as Int) % (rhs as Int); }
impl Neg for i32 { type Output = i32; open(pub) fn neg_ok(self) -> (ok: bool) ensures ok == (self != i32::MIN) { self != i32::MIN } #[prim("i32.neg_chk")] fn neg(self) -> (r: i32) ensures (r as Int) == -(self as Int); }
impl Shl<u32> for i32 { type Output = i32; open(pub) fn shl_ok(self, rhs: u32) -> (ok: bool) ensures ok == (rhs < i32::BITS) { rhs < i32::BITS } #[prim("i32.shl_chk")] fn shl(self, rhs: u32) -> i32; }
impl Shr<u32> for i32 { type Output = i32; open(pub) fn shr_ok(self, rhs: u32) -> (ok: bool) ensures ok == (rhs < i32::BITS) { rhs < i32::BITS } #[prim("i32.shr_chk")] fn shr(self, rhs: u32) -> i32; }
impl BitAnd for i32 { type Output = i32; #[prim("i32.bitand")] fn bitand(self, rhs: i32) -> i32; }
impl BitOr for i32 { type Output = i32; #[prim("i32.bitor")] fn bitor(self, rhs: i32) -> i32; }
impl BitXor for i32 { type Output = i32; #[prim("i32.bitxor")] fn bitxor(self, rhs: i32) -> i32; }
impl Not for i32 { type Output = i32; #[prim("i32.bitnot")] fn not(self) -> i32; }
impl MachineInt for i32 { open(pub) ghost fn to_int_spec(self) -> Int { self as Int } }
impl NarrowSrc for i32 { open(pub) ghost fn to_int_spec(self) -> Int { self as Int } }
impl WidenSrc for i32 { open(pub) ghost fn to_int_spec(self) -> Int { self as Int } }

/// Signed two's-complement 64-bit integer (`Int64` in the kernel, prim `"i64"`).
#[prim("i64")]
pub type i64;
impl i64 {
    /// Smallest `i64` value (`-2^63`).
    pub const MIN: i64 = -9_223_372_036_854_775_808i64;
    /// Largest `i64` value (`2^63 - 1`).
    pub const MAX: i64 = 9_223_372_036_854_775_807i64;
    /// Bit width of `i64` (`64`).
    pub const BITS: u32 = 64u32;
    #[prim("i64.eq")] fn prim_eq(a: i64, b: i64) -> (eq: bool) ensures eq <==> (a == b);
    #[prim("i64.ne")] fn prim_ne(a: i64, b: i64) -> (ne: bool) ensures ne <==> (a != b);
    #[prim("i64.lt")] fn prim_lt(a: i64, b: i64) -> (lt: bool) ensures lt <==> ((a as Int) < (b as Int));
    #[prim("i64.le")] fn prim_le(a: i64, b: i64) -> (le: bool) ensures le <==> ((a as Int) <= (b as Int));
    /// Lossless widening into `i64` (prim `"i64.widen"`).
    #[prim("i64.widen")] pub(crate) fn widen<S: WidenSrc>(x: S) -> (r: i64) requires (i64::MIN as Int) <= x.to_int_spec() && x.to_int_spec() <= (i64::MAX as Int) ensures (r as Int) == x.to_int_spec();
    /// Wrapping signed addition modulo `2^64` (prim `"i64.wrapping_add"`).
    #[prim("i64.wrapping_add")] pub fn wrapping_add(self, rhs: i64) -> (r: i64) ensures (r as Int).rem_euclid(2.pow(64)) == (self + rhs).rem_euclid(2.pow(64));
    /// Wrapping signed subtraction modulo `2^64` (prim `"i64.wrapping_sub"`).
    #[prim("i64.wrapping_sub")] pub fn wrapping_sub(self, rhs: i64) -> (r: i64) ensures (r as Int).rem_euclid(2.pow(64)) == (self - rhs).rem_euclid(2.pow(64));
    /// Wrapping signed multiplication modulo `2^64` (prim `"i64.wrapping_mul"`).
    #[prim("i64.wrapping_mul")] pub fn wrapping_mul(self, rhs: i64) -> (r: i64) ensures (r as Int).rem_euclid(2.pow(64)) == (self * rhs).rem_euclid(2.pow(64));
    /// Wrapping signed truncating division (`MIN / -1 == MIN`, prim `"i64.wrapping_div"`).
    #[prim("i64.wrapping_div")] pub fn wrapping_div(self, rhs: i64) -> (r: i64) requires rhs != 0i64 ensures (r as Int).rem_euclid(2.pow(64)) == ((self as Int) / (rhs as Int)).rem_euclid(2.pow(64));
    /// Wrapping signed truncating remainder (`MIN % -1 == 0`, prim `"i64.wrapping_rem"`).
    #[prim("i64.wrapping_rem")] pub fn wrapping_rem(self, rhs: i64) -> (r: i64) requires rhs != 0i64 ensures (r as Int) == (self as Int) % (rhs as Int);
    /// Wrapping left shift masking shift amount by `63` (prim `"i64.wrapping_shl"`).
    #[prim("i64.wrapping_shl")] pub fn wrapping_shl(self, rhs: u32) -> (r: i64) ensures r == (self << (rhs & 63u32));
    /// Wrapping arithmetic right shift masking shift amount by `63` (prim `"i64.wrapping_shr"`).
    #[prim("i64.wrapping_shr")] pub fn wrapping_shr(self, rhs: u32) -> (r: i64) ensures r == (self >> (rhs & 63u32));
    /// Wrapping two's-complement negation (`MIN.wrapping_neg() == MIN`, prim `"i64.wrapping_neg"`).
    #[prim("i64.wrapping_neg")] pub fn wrapping_neg(self) -> (r: i64) ensures (r as Int).rem_euclid(2.pow(64)) == (-(self as Int)).rem_euclid(2.pow(64));
    /// Checked narrowing into `i64` (prim `"i64.narrow"`).
    #[prim("i64.narrow")] pub fn narrow<S: NarrowSrc>(x: S) -> (r: i64) requires (i64::MIN as Int) <= x.to_int_spec() && x.to_int_spec() <= (i64::MAX as Int) ensures (r as Int) == x.to_int_spec();
    /// Explicit low-64-bit two's-complement truncation into `i64` (prim `"i64.truncate"`).
    #[prim("i64.truncate")] pub fn truncate<S: MachineInt>(x: S) -> (r: i64) ensures (r as Int).rem_euclid(2.pow(64)) == x.to_int_spec().rem_euclid(2.pow(64));
    /// Same-width bit-preserving sign cast to `u64` (prim `"i64.cast_unsigned"`).
    #[prim("i64.cast_unsigned")] pub fn cast_unsigned(self) -> (r: u64) ensures (r as Int) == (self as Int).rem_euclid(2.pow(64));
}
impl Copy for i64 { open(pub) fn copy(&self) -> (r: i64) ensures r == *self { *self } }
impl Eq for i64 { open fn eq(&self, other: &i64) -> (r: bool) ensures r <==> (*self == *other) { i64::prim_eq(*self, *other) } law eq_spec(a, b) by crush([Self::eq]); }
impl Ord for i64 { open fn cmp(&self, other: &i64) -> Ordering { if i64::prim_lt(*self, *other) { Ordering::Less } else if i64::prim_eq(*self, *other) { Ordering::Equal } else { Ordering::Greater } } law cmp_eq(a, b) by crush([Self::cmp]); law cmp_antisym(a, b) by crush([Self::cmp, Ordering::reverse]); law cmp_trans(a, b, c) by crush([Self::cmp]); }
impl Add for i64 { type Output = i64; open(pub) fn add_ok(self, rhs: i64) -> (ok: bool) ensures ok == (i64::MIN <= self + rhs && self + rhs <= i64::MAX) { if rhs >= 0i64 { self <= (i64::MAX - rhs) } else { self >= (i64::MIN - rhs) } } #[prim("i64.add_chk")] fn add(self, rhs: i64) -> (r: i64) ensures (r as Int) == self + rhs; }
impl Sub for i64 { type Output = i64; open(pub) fn sub_ok(self, rhs: i64) -> (ok: bool) ensures ok == (i64::MIN <= self - rhs && self - rhs <= i64::MAX) { if rhs >= 0i64 { self >= (i64::MIN + rhs) } else { self <= (i64::MAX + rhs) } } #[prim("i64.sub_chk")] fn sub(self, rhs: i64) -> (r: i64) ensures (r as Int) == self - rhs; }
impl Mul for i64 { type Output = i64; open(pub) fn mul_ok(self, rhs: i64) -> (ok: bool) ensures ok == (i64::MIN <= self * rhs && self * rhs <= i64::MAX) { if self == 0i64 || rhs == 0i64 { true } else if self > 0i64 { if rhs > 0i64 { self <= (i64::MAX / rhs) } else { rhs >= (i64::MIN / self) } } else if rhs > 0i64 { self >= (i64::MIN / rhs) } else { self != i64::MIN && rhs >= (i64::MAX / self) } } #[prim("i64.mul_chk")] fn mul(self, rhs: i64) -> (r: i64) ensures (r as Int) == self * rhs; }
impl Div for i64 { type Output = i64; open(pub) fn div_ok(self, rhs: i64) -> (ok: bool) ensures ok == (rhs != 0i64 && !(self == i64::MIN && rhs == -1i64)) { rhs != 0i64 && !(self == i64::MIN && rhs == -1i64) } #[prim("i64.div_chk")] fn div(self, rhs: i64) -> (r: i64) ensures (r as Int) == (self as Int) / (rhs as Int); }
impl Rem for i64 { type Output = i64; open(pub) fn rem_ok(self, rhs: i64) -> (ok: bool) ensures ok == (rhs != 0i64 && !(self == i64::MIN && rhs == -1i64)) { rhs != 0i64 && !(self == i64::MIN && rhs == -1i64) } #[prim("i64.rem_chk")] fn rem(self, rhs: i64) -> (r: i64) ensures (r as Int) == (self as Int) % (rhs as Int); }
impl Neg for i64 { type Output = i64; open(pub) fn neg_ok(self) -> (ok: bool) ensures ok == (self != i64::MIN) { self != i64::MIN } #[prim("i64.neg_chk")] fn neg(self) -> (r: i64) ensures (r as Int) == -(self as Int); }
impl Shl<u32> for i64 { type Output = i64; open(pub) fn shl_ok(self, rhs: u32) -> (ok: bool) ensures ok == (rhs < i64::BITS) { rhs < i64::BITS } #[prim("i64.shl_chk")] fn shl(self, rhs: u32) -> i64; }
impl Shr<u32> for i64 { type Output = i64; open(pub) fn shr_ok(self, rhs: u32) -> (ok: bool) ensures ok == (rhs < i64::BITS) { rhs < i64::BITS } #[prim("i64.shr_chk")] fn shr(self, rhs: u32) -> i64; }
impl BitAnd for i64 { type Output = i64; #[prim("i64.bitand")] fn bitand(self, rhs: i64) -> i64; }
impl BitOr for i64 { type Output = i64; #[prim("i64.bitor")] fn bitor(self, rhs: i64) -> i64; }
impl BitXor for i64 { type Output = i64; #[prim("i64.bitxor")] fn bitxor(self, rhs: i64) -> i64; }
impl Not for i64 { type Output = i64; #[prim("i64.bitnot")] fn not(self) -> i64; }
impl MachineInt for i64 { open(pub) ghost fn to_int_spec(self) -> Int { self as Int } }
impl NarrowSrc for i64 { open(pub) ghost fn to_int_spec(self) -> Int { self as Int } }
impl WidenSrc for i64 { open(pub) ghost fn to_int_spec(self) -> Int { self as Int } }

/// Pointer-sized signed two's-complement 64-bit integer (`ISize` in the kernel, prim `"isize"`).
#[prim("isize")]
pub type isize;
impl isize {
    /// Smallest `isize` value (`-2^63`).
    pub const MIN: isize = -9_223_372_036_854_775_808isize;
    /// Largest `isize` value (`2^63 - 1`).
    pub const MAX: isize = 9_223_372_036_854_775_807isize;
    /// Bit width of `isize` (`64`).
    pub const BITS: u32 = 64u32;
    #[prim("isize.eq")] fn prim_eq(a: isize, b: isize) -> (eq: bool) ensures eq <==> (a == b);
    #[prim("isize.ne")] fn prim_ne(a: isize, b: isize) -> (ne: bool) ensures ne <==> (a != b);
    #[prim("isize.lt")] fn prim_lt(a: isize, b: isize) -> (lt: bool) ensures lt <==> ((a as Int) < (b as Int));
    #[prim("isize.le")] fn prim_le(a: isize, b: isize) -> (le: bool) ensures le <==> ((a as Int) <= (b as Int));
    /// Lossless widening into `isize` (prim `"isize.widen"`).
    #[prim("isize.widen")] pub(crate) fn widen<S: WidenSrc>(x: S) -> (r: isize) requires (isize::MIN as Int) <= x.to_int_spec() && x.to_int_spec() <= (isize::MAX as Int) ensures (r as Int) == x.to_int_spec();
    /// Wrapping signed addition modulo `2^64` (prim `"isize.wrapping_add"`).
    #[prim("isize.wrapping_add")] pub fn wrapping_add(self, rhs: isize) -> (r: isize) ensures (r as Int).rem_euclid(2.pow(64)) == (self + rhs).rem_euclid(2.pow(64));
    /// Wrapping signed subtraction modulo `2^64` (prim `"isize.wrapping_sub"`).
    #[prim("isize.wrapping_sub")] pub fn wrapping_sub(self, rhs: isize) -> (r: isize) ensures (r as Int).rem_euclid(2.pow(64)) == (self - rhs).rem_euclid(2.pow(64));
    /// Wrapping signed multiplication modulo `2^64` (prim `"isize.wrapping_mul"`).
    #[prim("isize.wrapping_mul")] pub fn wrapping_mul(self, rhs: isize) -> (r: isize) ensures (r as Int).rem_euclid(2.pow(64)) == (self * rhs).rem_euclid(2.pow(64));
    /// Wrapping signed truncating division (`MIN / -1 == MIN`, prim `"isize.wrapping_div"`).
    #[prim("isize.wrapping_div")] pub fn wrapping_div(self, rhs: isize) -> (r: isize) requires rhs != 0isize ensures (r as Int).rem_euclid(2.pow(64)) == ((self as Int) / (rhs as Int)).rem_euclid(2.pow(64));
    /// Wrapping signed truncating remainder (`MIN % -1 == 0`, prim `"isize.wrapping_rem"`).
    #[prim("isize.wrapping_rem")] pub fn wrapping_rem(self, rhs: isize) -> (r: isize) requires rhs != 0isize ensures (r as Int) == (self as Int) % (rhs as Int);
    /// Wrapping left shift masking shift amount by `63` (prim `"isize.wrapping_shl"`).
    #[prim("isize.wrapping_shl")] pub fn wrapping_shl(self, rhs: u32) -> (r: isize) ensures r == (self << (rhs & 63u32));
    /// Wrapping arithmetic right shift masking shift amount by `63` (prim `"isize.wrapping_shr"`).
    #[prim("isize.wrapping_shr")] pub fn wrapping_shr(self, rhs: u32) -> (r: isize) ensures r == (self >> (rhs & 63u32));
    /// Wrapping two's-complement negation (`MIN.wrapping_neg() == MIN`, prim `"isize.wrapping_neg"`).
    #[prim("isize.wrapping_neg")] pub fn wrapping_neg(self) -> (r: isize) ensures (r as Int).rem_euclid(2.pow(64)) == (-(self as Int)).rem_euclid(2.pow(64));
    /// Checked narrowing into `isize` (prim `"isize.narrow"`).
    #[prim("isize.narrow")] pub fn narrow<S: NarrowSrc>(x: S) -> (r: isize) requires (isize::MIN as Int) <= x.to_int_spec() && x.to_int_spec() <= (isize::MAX as Int) ensures (r as Int) == x.to_int_spec();
    /// Explicit low-64-bit two's-complement truncation into `isize` (prim `"isize.truncate"`).
    #[prim("isize.truncate")] pub fn truncate<S: MachineInt>(x: S) -> (r: isize) ensures (r as Int).rem_euclid(2.pow(64)) == x.to_int_spec().rem_euclid(2.pow(64));
    /// Same-width bit-preserving sign cast to `usize` (prim `"isize.cast_unsigned"`).
    #[prim("isize.cast_unsigned")] pub fn cast_unsigned(self) -> (r: usize) ensures (r as Int) == (self as Int).rem_euclid(2.pow(64));
}
impl Copy for isize { open(pub) fn copy(&self) -> (r: isize) ensures r == *self { *self } }
impl Eq for isize { open fn eq(&self, other: &isize) -> (r: bool) ensures r <==> (*self == *other) { isize::prim_eq(*self, *other) } law eq_spec(a, b) by crush([Self::eq]); }
impl Ord for isize { open fn cmp(&self, other: &isize) -> Ordering { if isize::prim_lt(*self, *other) { Ordering::Less } else if isize::prim_eq(*self, *other) { Ordering::Equal } else { Ordering::Greater } } law cmp_eq(a, b) by crush([Self::cmp]); law cmp_antisym(a, b) by crush([Self::cmp, Ordering::reverse]); law cmp_trans(a, b, c) by crush([Self::cmp]); }
impl Add for isize { type Output = isize; open(pub) fn add_ok(self, rhs: isize) -> (ok: bool) ensures ok == (isize::MIN <= self + rhs && self + rhs <= isize::MAX) { if rhs >= 0isize { self <= (isize::MAX - rhs) } else { self >= (isize::MIN - rhs) } } #[prim("isize.add_chk")] fn add(self, rhs: isize) -> (r: isize) ensures (r as Int) == self + rhs; }
impl Sub for isize { type Output = isize; open(pub) fn sub_ok(self, rhs: isize) -> (ok: bool) ensures ok == (isize::MIN <= self - rhs && self - rhs <= isize::MAX) { if rhs >= 0isize { self >= (isize::MIN + rhs) } else { self <= (isize::MAX + rhs) } } #[prim("isize.sub_chk")] fn sub(self, rhs: isize) -> (r: isize) ensures (r as Int) == self - rhs; }
impl Mul for isize { type Output = isize; open(pub) fn mul_ok(self, rhs: isize) -> (ok: bool) ensures ok == (isize::MIN <= self * rhs && self * rhs <= isize::MAX) { if self == 0isize || rhs == 0isize { true } else if self > 0isize { if rhs > 0isize { self <= (isize::MAX / rhs) } else { rhs >= (isize::MIN / self) } } else if rhs > 0isize { self >= (isize::MIN / rhs) } else { self != isize::MIN && rhs >= (isize::MAX / self) } } #[prim("isize.mul_chk")] fn mul(self, rhs: isize) -> (r: isize) ensures (r as Int) == self * rhs; }
impl Div for isize { type Output = isize; open(pub) fn div_ok(self, rhs: isize) -> (ok: bool) ensures ok == (rhs != 0isize && !(self == isize::MIN && rhs == -1isize)) { rhs != 0isize && !(self == isize::MIN && rhs == -1isize) } #[prim("isize.div_chk")] fn div(self, rhs: isize) -> (r: isize) ensures (r as Int) == (self as Int) / (rhs as Int); }
impl Rem for isize { type Output = isize; open(pub) fn rem_ok(self, rhs: isize) -> (ok: bool) ensures ok == (rhs != 0isize && !(self == isize::MIN && rhs == -1isize)) { rhs != 0isize && !(self == isize::MIN && rhs == -1isize) } #[prim("isize.rem_chk")] fn rem(self, rhs: isize) -> (r: isize) ensures (r as Int) == (self as Int) % (rhs as Int); }
impl Neg for isize { type Output = isize; open(pub) fn neg_ok(self) -> (ok: bool) ensures ok == (self != isize::MIN) { self != isize::MIN } #[prim("isize.neg_chk")] fn neg(self) -> (r: isize) ensures (r as Int) == -(self as Int); }
impl Shl<u32> for isize { type Output = isize; open(pub) fn shl_ok(self, rhs: u32) -> (ok: bool) ensures ok == (rhs < isize::BITS) { rhs < isize::BITS } #[prim("isize.shl_chk")] fn shl(self, rhs: u32) -> isize; }
impl Shr<u32> for isize { type Output = isize; open(pub) fn shr_ok(self, rhs: u32) -> (ok: bool) ensures ok == (rhs < isize::BITS) { rhs < isize::BITS } #[prim("isize.shr_chk")] fn shr(self, rhs: u32) -> isize; }
impl BitAnd for isize { type Output = isize; #[prim("isize.bitand")] fn bitand(self, rhs: isize) -> isize; }
impl BitOr for isize { type Output = isize; #[prim("isize.bitor")] fn bitor(self, rhs: isize) -> isize; }
impl BitXor for isize { type Output = isize; #[prim("isize.bitxor")] fn bitxor(self, rhs: isize) -> isize; }
impl Not for isize { type Output = isize; #[prim("isize.bitnot")] fn not(self) -> isize; }
impl MachineInt for isize { open(pub) ghost fn to_int_spec(self) -> Int { self as Int } }
impl NarrowSrc for isize { open(pub) ghost fn to_int_spec(self) -> Int { self as Int } }
impl WidenSrc for isize { open(pub) ghost fn to_int_spec(self) -> Int { self as Int } }
