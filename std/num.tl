//! Fixed-width numeric operations, bit intrinsics, `#[ext_op]` bindings, and rewrite rules (`std/num.tl`).
//!
//! Re-exports `lang::int::{u8..u64, usize, i8..i64, isize}` (which already bind `MIN`/`MAX`/`BITS`,
//! checked operators `+ - * / % << >> -`, `wrapping_*`, `narrow`, `truncate`, `cast_signed`, and
//! `cast_unsigned`), `lang::ghost_num::{Int, Nat}`, and `std::spec::arith::{IntBounds, fits}`.
//! Adds per-width `checked_*`, `overflowing_*`, `saturating_*`, `div_euclid`/`rem_euclid`,
//! `carrying_add`/`borrowing_sub`/`widening_mul`, `try_from`, bit-counting/rotation/reversal ops,
//! `is_power_of_two`, `ilog2`, `align_up`, `#[ext_op]` bindings (`clz64`, `rbit64`, `popcnt64`,
//! `crc32c_u64`), `Int`-bridge laws, and `#[rule]` compiler rewrite laws.

use lang::char::char;
use lang::cmp::{Eq, Ord};
use lang::copy::Copy;
use lang::ops::{Add, Div, Mul, Rem, Sub};
use lang::option::Option;
use lang::ordering::Ordering;
use lang::result::Result;
use tactics_api::attrs::{rule, simp};

pub use crate::spec::arith::{IntBounds, fits};
pub use lang::ghost_num::{Int, Nat};
pub use lang::int::{i8, i16, i32, i64, isize, u8, u16, u32, u64, usize};
pub use lang::prim::{MachineInt, NarrowSrc, WidenSrc};

// ---- Error type for fallible integer conversions ----------------------------------------------------

/// Error returned by `T::try_from(x)` when `x` lies outside `[T::MIN, T::MAX]`.
pub struct TryFromIntError;

impl Copy for TryFromIntError {
    open(pub) fn copy(&self) -> (r: TryFromIntError)
        ensures r == *self
    {
        TryFromIntError
    }
}

impl Eq for TryFromIntError {
    open(pub) fn eq(&self, _other: &TryFromIntError) -> (eq: bool)
        ensures eq
    {
        true
    }

    law eq_spec(a, b) by crush([Self::eq]);
}

impl Ord for TryFromIntError {
    open(pub) fn cmp(&self, _other: &TryFromIntError) -> (ord: Ordering)
        ensures ord == Ordering::Equal
    {
        Ordering::Equal
    }

    law cmp_eq(a, b) by crush([Self::cmp]);
    law cmp_antisym(a, b) by crush([Self::cmp, Ordering::reverse]);
    law cmp_trans(a, b, c) by crush([Self::cmp]);
}

/// Executable sign-magnitude decomposition of every `NarrowSrc` scalar for fallible `T::try_from(x)`.
pub trait TryFromIntSrc: NarrowSrc {
    /// Decomposes `self` into `(is_neg, mag)` agreeing with `self.to_int_spec()`.
    fn to_sign_mag(self) -> (is_neg: bool, mag: u64)
        ensures (if is_neg { -(mag as Int) } else { mag as Int }) == self.to_int_spec()
        ensures is_neg ==> mag > 0u64;
}

impl TryFromIntSrc for u8 {
    fn to_sign_mag(self) -> (is_neg: bool, mag: u64) { (false, self as u64) }
}

impl TryFromIntSrc for u16 {
    fn to_sign_mag(self) -> (is_neg: bool, mag: u64) { (false, self as u64) }
}

impl TryFromIntSrc for u32 {
    fn to_sign_mag(self) -> (is_neg: bool, mag: u64) { (false, self as u64) }
}

impl TryFromIntSrc for u64 {
    fn to_sign_mag(self) -> (is_neg: bool, mag: u64) { (false, self) }
}

impl TryFromIntSrc for usize {
    fn to_sign_mag(self) -> (is_neg: bool, mag: u64) { (false, self as u64) }
}

impl TryFromIntSrc for char {
    fn to_sign_mag(self) -> (is_neg: bool, mag: u64) { (false, (self as u32) as u64) }
}

impl TryFromIntSrc for i8 {
    fn to_sign_mag(self) -> (is_neg: bool, mag: u64) { (self < 0i8, self.unsigned_abs() as u64) }
}

impl TryFromIntSrc for i16 {
    fn to_sign_mag(self) -> (is_neg: bool, mag: u64) { (self < 0i16, self.unsigned_abs() as u64) }
}

impl TryFromIntSrc for i32 {
    fn to_sign_mag(self) -> (is_neg: bool, mag: u64) { (self < 0i32, self.unsigned_abs() as u64) }
}

impl TryFromIntSrc for i64 {
    fn to_sign_mag(self) -> (is_neg: bool, mag: u64) { (self < 0i64, self.unsigned_abs()) }
}

impl TryFromIntSrc for isize {
    fn to_sign_mag(self) -> (is_neg: bool, mag: u64) { (self < 0isize, self.unsigned_abs() as u64) }
}

// ---- Pure ghost bit-level specifications ------------------------------------------------------------

/// Mathematical count of leading zero bits of `x` in an unsigned `width`-bit field (`x < 2^width`).
pub open(pub) ghost fn leading_zeros_nat(x: Nat, width: Nat) -> Nat
    decreases width
{
    if width == 0 {
        0
    } else if x >= (2 as Nat).pow(width - 1) {
        0
    } else {
        1 + leading_zeros_nat(x, width - 1)
    }
}

/// Mathematical count of trailing zero bits of `x` in an unsigned `width`-bit field.
pub open(pub) ghost fn trailing_zeros_nat(x: Nat, width: Nat) -> Nat
    decreases width
{
    if width == 0 {
        0
    } else if x % 2 == 1 {
        0
    } else {
        1 + trailing_zeros_nat(x / 2, width - 1)
    }
}

/// Mathematical population count (number of set bits) in the low `width` bits of `x`.
pub open(pub) ghost fn count_ones_nat(x: Nat, width: Nat) -> Nat
    decreases width
{
    if width == 0 {
        0
    } else {
        (x % 2) + count_ones_nat(x / 2, width - 1)
    }
}

/// Mathematical bit-reversal of the low `width` bits of `x` into `acc`.
pub open(pub) ghost fn reverse_bits_acc(x: Nat, width: Nat, acc: Nat) -> Nat
    decreases width
{
    if width == 0 {
        acc
    } else {
        reverse_bits_acc(x / 2, width - 1, acc * 2 + (x % 2))
    }
}

/// Mathematical bit-reversal of a `width`-bit unsigned value `x`.
pub open(pub) ghost fn reverse_bits_nat(x: Nat, width: Nat) -> Nat {
    reverse_bits_acc(x, width, 0)
}

/// Mathematical byte-order reversal of a `nbytes`-byte unsigned value `x`.
pub open(pub) ghost fn swap_bytes_acc(x: Nat, nbytes: Nat, acc: Nat) -> Nat
    decreases nbytes
{
    if nbytes == 0 {
        acc
    } else {
        swap_bytes_acc(x / 256, nbytes - 1, acc * 256 + (x % 256))
    }
}

/// Mathematical floor base-2 logarithm of `x > 0`.
pub open(pub) ghost fn ilog2_nat(x: Nat) -> Nat
    requires x > 0
    decreases x
{
    if x < 2 { 0 } else { 1 + ilog2_nat(x / 2) }
}

/// Mathematical left rotation of a `width`-bit unsigned word `x` by `n` bits.
pub open(pub) ghost fn rotl_nat(x: Nat, n: Nat, width: Nat) -> Nat
    requires width > 0
{
    let k = n % width;
    if k == 0 {
        x % (2 as Nat).pow(width)
    } else {
        let hi = (x * (2 as Nat).pow(k)) % (2 as Nat).pow(width);
        let lo = (x % (2 as Nat).pow(width)) / (2 as Nat).pow(width - k);
        hi + lo
    }
}

/// Mathematical right rotation of a `width`-bit unsigned word `x` by `n` bits.
pub open(pub) ghost fn rotr_nat(x: Nat, n: Nat, width: Nat) -> Nat
    requires width > 0
{
    let k = n % width;
    if k == 0 {
        x % (2 as Nat).pow(width)
    } else {
        rotl_nat(x, width - k, width)
    }
}

/// Smallest multiple of `align > 0` that is `>= x`.
pub open(pub) ghost fn align_up_nat(x: Nat, align: Nat) -> Nat
    requires align > 0
{
    ((x + align - 1) / align) * align
}

/// Castagnoli CRC-32C polynomial (`0x82f6_3b78`, bit-reversed form).
pub const CRC32C_POLY: u32 = 0x82f6_3b78u32;

/// Pure bit-by-bit CRC-32C step helper over `bits` low bits of `data` (total, over `Val` shapes).
pub open(pub) ghost fn crc32c_u64_step(crc: u32, data: u64, bits: u32) -> u32
    decreases bits
{
    if bits == 0u32 {
        crc
    } else {
        let low_bit = (crc ^ u32::truncate(data)) & 1u32;
        let shifted = crc >> 1u32;
        let next_crc = if low_bit != 0u32 { shifted ^ CRC32C_POLY } else { shifted };
        crc32c_u64_step(next_crc, data >> 1u32, bits.wrapping_sub(1u32))
    }
}

// ---- Unsigned 8-bit integer (`u8`) ------------------------------------------------------------------

impl u8 {
    /// Checked addition returning `Some(self + rhs)` iff the exact sum fits in `u8`.
    pub fn checked_add(self, rhs: u8) -> (r: Option<u8>)
        ensures match r { Option::Some(v) => (v as Int) == self + rhs, Option::None => self + rhs > u8::MAX }
    { if self <= u8::MAX - rhs { Option::Some(self + rhs) } else { Option::None } }

    /// Checked subtraction returning `Some(self - rhs)` iff `self >= rhs`.
    pub fn checked_sub(self, rhs: u8) -> (r: Option<u8>)
        ensures match r { Option::Some(v) => (v as Int) == self - rhs, Option::None => self < rhs }
    { if self >= rhs { Option::Some(self - rhs) } else { Option::None } }

    /// Checked multiplication returning `Some(self * rhs)` iff the exact product fits in `u8`.
    pub fn checked_mul(self, rhs: u8) -> (r: Option<u8>)
        ensures match r { Option::Some(v) => (v as Int) == self * rhs, Option::None => self * rhs > u8::MAX }
    { if rhs == 0u8 || self <= u8::MAX / rhs { Option::Some(self * rhs) } else { Option::None } }

    /// Checked division returning `Some(self / rhs)` iff `rhs != 0`.
    pub fn checked_div(self, rhs: u8) -> (r: Option<u8>)
        ensures match r { Option::Some(v) => rhs != 0u8 && (v as Int) == (self as Int) / (rhs as Int), Option::None => rhs == 0u8 }
    { if rhs != 0u8 { Option::Some(self / rhs) } else { Option::None } }

    /// Checked remainder returning `Some(self % rhs)` iff `rhs != 0`.
    pub fn checked_rem(self, rhs: u8) -> (r: Option<u8>)
        ensures match r { Option::Some(v) => rhs != 0u8 && (v as Int) == (self as Int) % (rhs as Int), Option::None => rhs == 0u8 }
    { if rhs != 0u8 { Option::Some(self % rhs) } else { Option::None } }

    /// Checked left shift returning `Some(self << rhs)` iff `rhs < u8::BITS`.
    pub fn checked_shl(self, rhs: u32) -> (r: Option<u8>)
        ensures match r { Option::Some(v) => rhs < u8::BITS && v == self << rhs, Option::None => rhs >= u8::BITS }
    { if rhs < u8::BITS { Option::Some(self << rhs) } else { Option::None } }

    /// Checked logical right shift returning `Some(self >> rhs)` iff `rhs < u8::BITS`.
    pub fn checked_shr(self, rhs: u32) -> (r: Option<u8>)
        ensures match r { Option::Some(v) => rhs < u8::BITS && v == self >> rhs, Option::None => rhs >= u8::BITS }
    { if rhs < u8::BITS { Option::Some(self >> rhs) } else { Option::None } }

    /// Checked negation returning `Some(0)` iff `self == 0`.
    pub fn checked_neg(self) -> (r: Option<u8>)
        ensures match r { Option::Some(v) => self == 0u8 && v == 0u8, Option::None => self != 0u8 }
    { if self == 0u8 { Option::Some(0u8) } else { Option::None } }

    /// Overflowing addition returning `(wrapping_sum, overflowed)`.
    pub fn overflowing_add(self, rhs: u8) -> (res: u8, ovf: bool)
        ensures res == self.wrapping_add(rhs) && ovf == (self + rhs > u8::MAX)
    { (self.wrapping_add(rhs), self > u8::MAX - rhs) }

    /// Overflowing subtraction returning `(wrapping_diff, borrowed)`.
    pub fn overflowing_sub(self, rhs: u8) -> (res: u8, ovf: bool)
        ensures res == self.wrapping_sub(rhs) && ovf == (self < rhs)
    { (self.wrapping_sub(rhs), self < rhs) }

    /// Overflowing multiplication returning `(wrapping_prod, overflowed)`.
    pub fn overflowing_mul(self, rhs: u8) -> (res: u8, ovf: bool)
        ensures res == self.wrapping_mul(rhs) && ovf == (self * rhs > u8::MAX)
    { (self.wrapping_mul(rhs), rhs != 0u8 && self > u8::MAX / rhs) }

    /// Overflowing unsigned division (`ovf` is always `false`).
    pub fn overflowing_div(self, rhs: u8) -> (res: u8, ovf: bool)
        requires rhs != 0u8
        ensures (res as Int) == (self as Int) / (rhs as Int) && !ovf
    { (self / rhs, false) }

    /// Overflowing unsigned remainder (`ovf` is always `false`).
    pub fn overflowing_rem(self, rhs: u8) -> (res: u8, ovf: bool)
        requires rhs != 0u8
        ensures (res as Int) == (self as Int) % (rhs as Int) && !ovf
    { (self % rhs, false) }

    /// Overflowing left shift masking shift amount by `7`.
    pub fn overflowing_shl(self, rhs: u32) -> (res: u8, ovf: bool)
        ensures res == self.wrapping_shl(rhs) && ovf == (rhs >= u8::BITS)
    { (self.wrapping_shl(rhs), rhs >= u8::BITS) }

    /// Overflowing right shift masking shift amount by `7`.
    pub fn overflowing_shr(self, rhs: u32) -> (res: u8, ovf: bool)
        ensures res == self.wrapping_shr(rhs) && ovf == (rhs >= u8::BITS)
    { (self.wrapping_shr(rhs), rhs >= u8::BITS) }

    /// Overflowing negation (`ovf` holds iff `self != 0`).
    pub fn overflowing_neg(self) -> (res: u8, ovf: bool)
        ensures res == self.wrapping_neg() && ovf == (self != 0u8)
    { (self.wrapping_neg(), self != 0u8) }

    /// Saturating addition clamping at `u8::MAX`.
    pub fn saturating_add(self, rhs: u8) -> (r: u8)
        ensures (r as Int) == (self + rhs).min(u8::MAX as Int)
    { if self <= u8::MAX - rhs { self + rhs } else { u8::MAX } }

    /// Saturating subtraction clamping at `0`.
    pub fn saturating_sub(self, rhs: u8) -> (r: u8)
        ensures (r as Int) == (self - rhs).max(0)
    { if self >= rhs { self - rhs } else { 0u8 } }

    /// Saturating multiplication clamping at `u8::MAX`.
    pub fn saturating_mul(self, rhs: u8) -> (r: u8)
        ensures (r as Int) == (self * rhs).min(u8::MAX as Int)
    { if rhs == 0u8 || self <= u8::MAX / rhs { self * rhs } else { u8::MAX } }

    /// Unsigned Euclidean division (coincides with `/`).
    pub fn div_euclid(self, rhs: u8) -> (q: u8)
        requires rhs != 0u8
        ensures (q as Int) == (self as Int).div_euclid(rhs as Int)
    { self / rhs }

    /// Unsigned Euclidean remainder (coincides with `%`).
    pub fn rem_euclid(self, rhs: u8) -> (r: u8)
        requires rhs != 0u8
        ensures (r as Int) == (self as Int).rem_euclid(rhs as Int)
    { self % rhs }

    /// Checked unsigned Euclidean division.
    pub fn checked_div_euclid(self, rhs: u8) -> (r: Option<u8>)
        ensures match r { Option::Some(q) => rhs != 0u8 && (q as Int) == (self as Int).div_euclid(rhs as Int), Option::None => rhs == 0u8 }
    { self.checked_div(rhs) }

    /// Checked unsigned Euclidean remainder.
    pub fn checked_rem_euclid(self, rhs: u8) -> (r: Option<u8>)
        ensures match r { Option::Some(m) => rhs != 0u8 && (m as Int) == (self as Int).rem_euclid(rhs as Int), Option::None => rhs == 0u8 }
    { self.checked_rem(rhs) }

    /// Addition with carry-in and carry-out (`sum + 2^8 * carry_out == self + rhs + carry`).
    pub fn carrying_add(self, rhs: u8, carry: bool) -> (sum: u8, carry_out: bool)
        ensures (sum as Int) + (carry_out as Int) * (2 as Int).pow(8) == self + rhs + (carry as Int)
    {
        let (s1, c1) = self.overflowing_add(rhs);
        let (s2, c2) = s1.overflowing_add(carry as u8);
        (s2, c1 || c2)
    }

    /// Subtraction with borrow-in and borrow-out (`diff - 2^8 * borrow_out == self - rhs - borrow`).
    pub fn borrowing_sub(self, rhs: u8, borrow: bool) -> (diff: u8, borrow_out: bool)
        ensures (diff as Int) - (borrow_out as Int) * (2 as Int).pow(8) == self - rhs - (borrow as Int)
    {
        let (d1, b1) = self.overflowing_sub(rhs);
        let (d2, b2) = d1.overflowing_sub(borrow as u8);
        (d2, b1 || b2)
    }

    /// Full-width 8x8 -> 16-bit multiplication returning `(lo, hi)`.
    pub fn widening_mul(self, rhs: u8) -> (lo: u8, hi: u8)
        ensures (lo as Int) + (hi as Int) * (2 as Int).pow(8) == self * rhs
    {
        let prod: u16 = (self as u16) * (rhs as u16);
        (u8::truncate(prod), u8::truncate(prod >> 8u32))
    }

    /// Checked fallible conversion from any `S: TryFromIntSrc` into `u8`.
    pub fn try_from<S: TryFromIntSrc>(x: S) -> (r: Result<u8, TryFromIntError>)
        ensures match r {
            Result::Ok(v) => fits::<u8>(x.to_int_spec()) && (v as Int) == x.to_int_spec(),
            Result::Err(_) => !fits::<u8>(x.to_int_spec()),
        }
    {
        let (is_neg, mag) = x.to_sign_mag();
        if !is_neg && mag <= (u8::MAX as u64) {
            Result::Ok(u8::narrow(mag))
        } else {
            Result::Err(TryFromIntError)
        }
    }

    /// Number of leading zero bits (`0..=8`).
    pub fn leading_zeros(self) -> (n: u32)
        ensures (n as Nat) == leading_zeros_nat(self as Nat, 8) && n <= u8::BITS
    {
        let mut w: u32 = u8::BITS;
        let mut n: u32 = 0u32;
        while w > 0u32 && self < (1u8 << (w - 1u32))
            invariant w <= u8::BITS && n + w == u8::BITS
            invariant (n as Nat) + leading_zeros_nat(self as Nat, w as Nat) == leading_zeros_nat(self as Nat, 8)
            decreases w
        {
            n += 1u32;
            w -= 1u32;
        }
        n
    }

    /// Number of trailing zero bits (`0..=8`).
    pub fn trailing_zeros(self) -> (n: u32)
        ensures (n as Nat) == trailing_zeros_nat(self as Nat, 8) && n <= u8::BITS
    {
        let mut x: u8 = self;
        let mut w: u32 = u8::BITS;
        let mut n: u32 = 0u32;
        while w > 0u32 && ((x & 1u8) == 0u8)
            invariant w <= u8::BITS && n + w == u8::BITS
            invariant (n as Nat) + trailing_zeros_nat(x as Nat, w as Nat) == trailing_zeros_nat(self as Nat, 8)
            decreases w
        {
            x = x >> 1u32;
            n += 1u32;
            w -= 1u32;
        }
        n
    }

    /// Number of leading one bits (`0..=8`).
    pub fn leading_ones(self) -> (n: u32)
        ensures n == (!self).leading_zeros() && n <= u8::BITS
    { (!self).leading_zeros() }

    /// Number of trailing one bits (`0..=8`).
    pub fn trailing_ones(self) -> (n: u32)
        ensures n == (!self).trailing_zeros() && n <= u8::BITS
    { (!self).trailing_zeros() }

    /// Number of set (`1`) bits (`0..=8`).
    pub fn count_ones(self) -> (n: u32)
        ensures (n as Nat) == count_ones_nat(self as Nat, 8) && n <= u8::BITS
    {
        let mut x: u8 = self;
        let mut w: u32 = u8::BITS;
        let mut n: u32 = 0u32;
        while w > 0u32
            invariant w <= u8::BITS && n <= u8::BITS - w
            invariant (n as Nat) + count_ones_nat(x as Nat, w as Nat) == count_ones_nat(self as Nat, 8)
            decreases w
        {
            if (x & 1u8) != 0u8 {
                n += 1u32;
            }
            x = x >> 1u32;
            w -= 1u32;
        }
        n
    }

    /// Number of clear (`0`) bits (`0..=8`).
    pub fn count_zeros(self) -> (n: u32)
        ensures n == u8::BITS - self.count_ones()
    { u8::BITS - self.count_ones() }

    /// Left bit rotation by `n` bits (modulo `8`).
    pub fn rotate_left(self, n: u32) -> (r: u8)
        ensures (r as Nat) == rotl_nat(self as Nat, n as Nat, 8)
    {
        let k: u32 = n & 7u32;
        if k == 0u32 {
            self
        } else {
            (self << k) | (self >> (u8::BITS - k))
        }
    }

    /// Right bit rotation by `n` bits (modulo `8`).
    pub fn rotate_right(self, n: u32) -> (r: u8)
        ensures (r as Nat) == rotr_nat(self as Nat, n as Nat, 8)
    {
        let k: u32 = n & 7u32;
        if k == 0u32 {
            self
        } else {
            (self >> k) | (self << (u8::BITS - k))
        }
    }

    /// Reverses the order of all 8 bits.
    pub fn reverse_bits(self) -> (r: u8)
        ensures (r as Nat) == reverse_bits_nat(self as Nat, 8)
    {
        let mut x: u8 = self;
        let mut w: u32 = u8::BITS;
        let mut acc: u8 = 0u8;
        while w > 0u32
            invariant w <= u8::BITS
            invariant (acc as Nat) < (2 as Nat).pow((u8::BITS - w) as Nat)
            invariant reverse_bits_acc(x as Nat, w as Nat, acc as Nat) == reverse_bits_nat(self as Nat, 8)
            decreases w
        {
            acc = (acc << 1u32) | (x & 1u8);
            x = x >> 1u32;
            w -= 1u32;
        }
        acc
    }

    /// Reverses byte order (identity on `u8`).
    pub open(pub) fn swap_bytes(self) -> (r: u8)
        ensures r == self
    { self }

    /// Returns `true` iff `self` is a power of two (`1, 2, 4, .., 128`).
    pub open(pub) fn is_power_of_two(self) -> (p: bool)
        ensures p <==> (self != 0u8 && ((self & (self - 1u8)) == 0u8))
    { self != 0u8 && ((self & (self - 1u8)) == 0u8) }

    /// Floor base-2 logarithm of `self > 0`.
    pub fn ilog2(self) -> (k: u32)
        requires self > 0u8
        ensures (k as Nat) == ilog2_nat(self as Nat) && k < u8::BITS
    { (u8::BITS - 1u32) - self.leading_zeros() }

    /// Checked floor base-2 logarithm returning `None` for `0`.
    pub fn checked_ilog2(self) -> (r: Option<u32>)
        ensures match r { Option::Some(k) => self > 0u8 && (k as Nat) == ilog2_nat(self as Nat), Option::None => self == 0u8 }
    { if self > 0u8 { Option::Some(self.ilog2()) } else { Option::None } }

    /// Smallest power of two `>= self`, provided it fits in `u8`.
    pub fn next_power_of_two(self) -> (p: u8)
        requires self <= 128u8
        ensures p.is_power_of_two() && self <= p && (p == 1u8 || p / 2u8 < self)
    {
        if self <= 1u8 {
            1u8
        } else {
            let shift: u32 = u8::BITS - (self - 1u8).leading_zeros();
            1u8 << shift
        }
    }

    /// Checked smallest power of two `>= self`.
    pub fn checked_next_power_of_two(self) -> (r: Option<u8>)
        ensures match r {
            Option::Some(p) => self <= 128u8 && p.is_power_of_two() && self <= p && (p == 1u8 || p / 2u8 < self),
            Option::None => self > 128u8,
        }
    { if self <= 128u8 { Option::Some(self.next_power_of_two()) } else { Option::None } }

    /// Rounds `self` up to the nearest multiple of power-of-two `align`.
    pub fn align_up(self, align: u8) -> (a: u8)
        requires align.is_power_of_two() && align_up_nat(self as Nat, align as Nat) <= (u8::MAX as Nat)
        ensures (a as Nat) == align_up_nat(self as Nat, align as Nat) && self <= a && a % align == 0u8
    {
        let mask: u8 = align - 1u8;
        (self + mask) & (!mask)
    }

    /// Checked round-up to a power-of-two `align`.
    pub fn checked_align_up(self, align: u8) -> (r: Option<u8>)
        requires align.is_power_of_two()
        ensures match r {
            Option::Some(a) => (a as Nat) == align_up_nat(self as Nat, align as Nat) && self <= a && a % align == 0u8,
            Option::None => align_up_nat(self as Nat, align as Nat) > (u8::MAX as Nat),
        }
    {
        let mask: u8 = align - 1u8;
        if self <= u8::MAX - mask {
            Option::Some((self + mask) & (!mask))
        } else {
            Option::None
        }
    }

    /// Absolute difference `|self - other|`.
    pub fn abs_diff(self, other: u8) -> (d: u8)
        ensures (d as Int) == (self - other).abs()
    { if self >= other { self - other } else { other - self } }

    /// Overflow-free midpoint `floor((self + rhs) / 2)`.
    pub fn midpoint(self, rhs: u8) -> (m: u8)
        ensures (m as Int) == (self + rhs) / 2
    { (self & rhs) + ((self ^ rhs) >> 1u32) }

    /// Returns `true` iff `self` is an exact multiple of `rhs` (`0` is a multiple of `0`).
    pub fn is_multiple_of(self, rhs: u8) -> (ok: bool)
        ensures ok <==> ((rhs == 0u8 && self == 0u8) || (rhs != 0u8 && self % rhs == 0u8))
    { if rhs == 0u8 { self == 0u8 } else { self % rhs == 0u8 } }
}

// ---- Unsigned 16-bit integer (`u16`) ----------------------------------------------------------------

impl u16 {
    /// Checked addition returning `Some(self + rhs)` iff the exact sum fits in `u16`.
    pub fn checked_add(self, rhs: u16) -> (r: Option<u16>)
        ensures match r { Option::Some(v) => (v as Int) == self + rhs, Option::None => self + rhs > u16::MAX }
    { if self <= u16::MAX - rhs { Option::Some(self + rhs) } else { Option::None } }

    /// Checked subtraction returning `Some(self - rhs)` iff `self >= rhs`.
    pub fn checked_sub(self, rhs: u16) -> (r: Option<u16>)
        ensures match r { Option::Some(v) => (v as Int) == self - rhs, Option::None => self < rhs }
    { if self >= rhs { Option::Some(self - rhs) } else { Option::None } }

    /// Checked multiplication returning `Some(self * rhs)` iff the exact product fits in `u16`.
    pub fn checked_mul(self, rhs: u16) -> (r: Option<u16>)
        ensures match r { Option::Some(v) => (v as Int) == self * rhs, Option::None => self * rhs > u16::MAX }
    { if rhs == 0u16 || self <= u16::MAX / rhs { Option::Some(self * rhs) } else { Option::None } }

    /// Checked division returning `Some(self / rhs)` iff `rhs != 0`.
    pub fn checked_div(self, rhs: u16) -> (r: Option<u16>)
        ensures match r { Option::Some(v) => rhs != 0u16 && (v as Int) == (self as Int) / (rhs as Int), Option::None => rhs == 0u16 }
    { if rhs != 0u16 { Option::Some(self / rhs) } else { Option::None } }

    /// Checked remainder returning `Some(self % rhs)` iff `rhs != 0`.
    pub fn checked_rem(self, rhs: u16) -> (r: Option<u16>)
        ensures match r { Option::Some(v) => rhs != 0u16 && (v as Int) == (self as Int) % (rhs as Int), Option::None => rhs == 0u16 }
    { if rhs != 0u16 { Option::Some(self % rhs) } else { Option::None } }

    /// Checked left shift returning `Some(self << rhs)` iff `rhs < u16::BITS`.
    pub fn checked_shl(self, rhs: u32) -> (r: Option<u16>)
        ensures match r { Option::Some(v) => rhs < u16::BITS && v == self << rhs, Option::None => rhs >= u16::BITS }
    { if rhs < u16::BITS { Option::Some(self << rhs) } else { Option::None } }

    /// Checked logical right shift returning `Some(self >> rhs)` iff `rhs < u16::BITS`.
    pub fn checked_shr(self, rhs: u32) -> (r: Option<u16>)
        ensures match r { Option::Some(v) => rhs < u16::BITS && v == self >> rhs, Option::None => rhs >= u16::BITS }
    { if rhs < u16::BITS { Option::Some(self >> rhs) } else { Option::None } }

    /// Checked negation returning `Some(0)` iff `self == 0`.
    pub fn checked_neg(self) -> (r: Option<u16>)
        ensures match r { Option::Some(v) => self == 0u16 && v == 0u16, Option::None => self != 0u16 }
    { if self == 0u16 { Option::Some(0u16) } else { Option::None } }

    /// Overflowing addition returning `(wrapping_sum, overflowed)`.
    pub fn overflowing_add(self, rhs: u16) -> (res: u16, ovf: bool)
        ensures res == self.wrapping_add(rhs) && ovf == (self + rhs > u16::MAX)
    { (self.wrapping_add(rhs), self > u16::MAX - rhs) }

    /// Overflowing subtraction returning `(wrapping_diff, borrowed)`.
    pub fn overflowing_sub(self, rhs: u16) -> (res: u16, ovf: bool)
        ensures res == self.wrapping_sub(rhs) && ovf == (self < rhs)
    { (self.wrapping_sub(rhs), self < rhs) }

    /// Overflowing multiplication returning `(wrapping_prod, overflowed)`.
    pub fn overflowing_mul(self, rhs: u16) -> (res: u16, ovf: bool)
        ensures res == self.wrapping_mul(rhs) && ovf == (self * rhs > u16::MAX)
    { (self.wrapping_mul(rhs), rhs != 0u16 && self > u16::MAX / rhs) }

    /// Overflowing unsigned division (`ovf` is always `false`).
    pub fn overflowing_div(self, rhs: u16) -> (res: u16, ovf: bool)
        requires rhs != 0u16
        ensures (res as Int) == (self as Int) / (rhs as Int) && !ovf
    { (self / rhs, false) }

    /// Overflowing unsigned remainder (`ovf` is always `false`).
    pub fn overflowing_rem(self, rhs: u16) -> (res: u16, ovf: bool)
        requires rhs != 0u16
        ensures (res as Int) == (self as Int) % (rhs as Int) && !ovf
    { (self % rhs, false) }

    /// Overflowing left shift masking shift amount by `15`.
    pub fn overflowing_shl(self, rhs: u32) -> (res: u16, ovf: bool)
        ensures res == self.wrapping_shl(rhs) && ovf == (rhs >= u16::BITS)
    { (self.wrapping_shl(rhs), rhs >= u16::BITS) }

    /// Overflowing right shift masking shift amount by `15`.
    pub fn overflowing_shr(self, rhs: u32) -> (res: u16, ovf: bool)
        ensures res == self.wrapping_shr(rhs) && ovf == (rhs >= u16::BITS)
    { (self.wrapping_shr(rhs), rhs >= u16::BITS) }

    /// Overflowing negation (`ovf` holds iff `self != 0`).
    pub fn overflowing_neg(self) -> (res: u16, ovf: bool)
        ensures res == self.wrapping_neg() && ovf == (self != 0u16)
    { (self.wrapping_neg(), self != 0u16) }

    /// Saturating addition clamping at `u16::MAX`.
    pub fn saturating_add(self, rhs: u16) -> (r: u16)
        ensures (r as Int) == (self + rhs).min(u16::MAX as Int)
    { if self <= u16::MAX - rhs { self + rhs } else { u16::MAX } }

    /// Saturating subtraction clamping at `0`.
    pub fn saturating_sub(self, rhs: u16) -> (r: u16)
        ensures (r as Int) == (self - rhs).max(0)
    { if self >= rhs { self - rhs } else { 0u16 } }

    /// Saturating multiplication clamping at `u16::MAX`.
    pub fn saturating_mul(self, rhs: u16) -> (r: u16)
        ensures (r as Int) == (self * rhs).min(u16::MAX as Int)
    { if rhs == 0u16 || self <= u16::MAX / rhs { self * rhs } else { u16::MAX } }

    /// Unsigned Euclidean division.
    pub fn div_euclid(self, rhs: u16) -> (q: u16)
        requires rhs != 0u16
        ensures (q as Int) == (self as Int).div_euclid(rhs as Int)
    { self / rhs }

    /// Unsigned Euclidean remainder.
    pub fn rem_euclid(self, rhs: u16) -> (r: u16)
        requires rhs != 0u16
        ensures (r as Int) == (self as Int).rem_euclid(rhs as Int)
    { self % rhs }

    /// Checked unsigned Euclidean division.
    pub fn checked_div_euclid(self, rhs: u16) -> (r: Option<u16>)
        ensures match r { Option::Some(q) => rhs != 0u16 && (q as Int) == (self as Int).div_euclid(rhs as Int), Option::None => rhs == 0u16 }
    { self.checked_div(rhs) }

    /// Checked unsigned Euclidean remainder.
    pub fn checked_rem_euclid(self, rhs: u16) -> (r: Option<u16>)
        ensures match r { Option::Some(m) => rhs != 0u16 && (m as Int) == (self as Int).rem_euclid(rhs as Int), Option::None => rhs == 0u16 }
    { self.checked_rem(rhs) }

    /// Addition with carry-in and carry-out.
    pub fn carrying_add(self, rhs: u16, carry: bool) -> (sum: u16, carry_out: bool)
        ensures (sum as Int) + (carry_out as Int) * (2 as Int).pow(16) == self + rhs + (carry as Int)
    {
        let (s1, c1) = self.overflowing_add(rhs);
        let (s2, c2) = s1.overflowing_add(carry as u16);
        (s2, c1 || c2)
    }

    /// Subtraction with borrow-in and borrow-out.
    pub fn borrowing_sub(self, rhs: u16, borrow: bool) -> (diff: u16, borrow_out: bool)
        ensures (diff as Int) - (borrow_out as Int) * (2 as Int).pow(16) == self - rhs - (borrow as Int)
    {
        let (d1, b1) = self.overflowing_sub(rhs);
        let (d2, b2) = d1.overflowing_sub(borrow as u16);
        (d2, b1 || b2)
    }

    /// Full-width 16x16 -> 32-bit multiplication returning `(lo, hi)`.
    pub fn widening_mul(self, rhs: u16) -> (lo: u16, hi: u16)
        ensures (lo as Int) + (hi as Int) * (2 as Int).pow(16) == self * rhs
    {
        let prod: u32 = (self as u32) * (rhs as u32);
        (u16::truncate(prod), u16::truncate(prod >> 16u32))
    }

    /// Checked fallible conversion from any `S: TryFromIntSrc` into `u16`.
    pub fn try_from<S: TryFromIntSrc>(x: S) -> (r: Result<u16, TryFromIntError>)
        ensures match r {
            Result::Ok(v) => fits::<u16>(x.to_int_spec()) && (v as Int) == x.to_int_spec(),
            Result::Err(_) => !fits::<u16>(x.to_int_spec()),
        }
    {
        let (is_neg, mag) = x.to_sign_mag();
        if !is_neg && mag <= (u16::MAX as u64) {
            Result::Ok(u16::narrow(mag))
        } else {
            Result::Err(TryFromIntError)
        }
    }

    /// Number of leading zero bits (`0..=16`).
    pub fn leading_zeros(self) -> (n: u32)
        ensures (n as Nat) == leading_zeros_nat(self as Nat, 16) && n <= u16::BITS
    {
        let mut w: u32 = u16::BITS;
        let mut n: u32 = 0u32;
        while w > 0u32 && self < (1u16 << (w - 1u32))
            invariant w <= u16::BITS && n + w == u16::BITS
            invariant (n as Nat) + leading_zeros_nat(self as Nat, w as Nat) == leading_zeros_nat(self as Nat, 16)
            decreases w
        {
            n += 1u32;
            w -= 1u32;
        }
        n
    }

    /// Number of trailing zero bits (`0..=16`).
    pub fn trailing_zeros(self) -> (n: u32)
        ensures (n as Nat) == trailing_zeros_nat(self as Nat, 16) && n <= u16::BITS
    {
        let mut x: u16 = self;
        let mut w: u32 = u16::BITS;
        let mut n: u32 = 0u32;
        while w > 0u32 && ((x & 1u16) == 0u16)
            invariant w <= u16::BITS && n + w == u16::BITS
            invariant (n as Nat) + trailing_zeros_nat(x as Nat, w as Nat) == trailing_zeros_nat(self as Nat, 16)
            decreases w
        {
            x = x >> 1u32;
            n += 1u32;
            w -= 1u32;
        }
        n
    }

    /// Number of leading one bits (`0..=16`).
    pub fn leading_ones(self) -> (n: u32)
        ensures n == (!self).leading_zeros() && n <= u16::BITS
    { (!self).leading_zeros() }

    /// Number of trailing one bits (`0..=16`).
    pub fn trailing_ones(self) -> (n: u32)
        ensures n == (!self).trailing_zeros() && n <= u16::BITS
    { (!self).trailing_zeros() }

    /// Number of set (`1`) bits (`0..=16`).
    pub fn count_ones(self) -> (n: u32)
        ensures (n as Nat) == count_ones_nat(self as Nat, 16) && n <= u16::BITS
    {
        let mut x: u16 = self;
        let mut w: u32 = u16::BITS;
        let mut n: u32 = 0u32;
        while w > 0u32
            invariant w <= u16::BITS && n <= u16::BITS - w
            invariant (n as Nat) + count_ones_nat(x as Nat, w as Nat) == count_ones_nat(self as Nat, 16)
            decreases w
        {
            if (x & 1u16) != 0u16 {
                n += 1u32;
            }
            x = x >> 1u32;
            w -= 1u32;
        }
        n
    }

    /// Number of clear (`0`) bits (`0..=16`).
    pub fn count_zeros(self) -> (n: u32)
        ensures n == u16::BITS - self.count_ones()
    { u16::BITS - self.count_ones() }

    /// Left bit rotation by `n` bits (modulo `16`).
    pub fn rotate_left(self, n: u32) -> (r: u16)
        ensures (r as Nat) == rotl_nat(self as Nat, n as Nat, 16)
    {
        let k: u32 = n & 15u32;
        if k == 0u32 {
            self
        } else {
            (self << k) | (self >> (u16::BITS - k))
        }
    }

    /// Right bit rotation by `n` bits (modulo `16`).
    pub fn rotate_right(self, n: u32) -> (r: u16)
        ensures (r as Nat) == rotr_nat(self as Nat, n as Nat, 16)
    {
        let k: u32 = n & 15u32;
        if k == 0u32 {
            self
        } else {
            (self >> k) | (self << (u16::BITS - k))
        }
    }

    /// Reverses the order of all 16 bits.
    pub fn reverse_bits(self) -> (r: u16)
        ensures (r as Nat) == reverse_bits_nat(self as Nat, 16)
    {
        let mut x: u16 = self;
        let mut w: u32 = u16::BITS;
        let mut acc: u16 = 0u16;
        while w > 0u32
            invariant w <= u16::BITS
            invariant (acc as Nat) < (2 as Nat).pow((u16::BITS - w) as Nat)
            invariant reverse_bits_acc(x as Nat, w as Nat, acc as Nat) == reverse_bits_nat(self as Nat, 16)
            decreases w
        {
            acc = (acc << 1u32) | (x & 1u16);
            x = x >> 1u32;
            w -= 1u32;
        }
        acc
    }

    /// Reverses the order of the 2 bytes.
    pub fn swap_bytes(self) -> (r: u16)
        ensures (r as Nat) == swap_bytes_acc(self as Nat, 2, 0)
    {
        (self << 8u32) | (self >> 8u32)
    }

    /// Returns `true` iff `self` is a power of two.
    pub open(pub) fn is_power_of_two(self) -> (p: bool)
        ensures p <==> (self != 0u16 && ((self & (self - 1u16)) == 0u16))
    { self != 0u16 && ((self & (self - 1u16)) == 0u16) }

    /// Floor base-2 logarithm of `self > 0`.
    pub fn ilog2(self) -> (k: u32)
        requires self > 0u16
        ensures (k as Nat) == ilog2_nat(self as Nat) && k < u16::BITS
    { (u16::BITS - 1u32) - self.leading_zeros() }

    /// Checked floor base-2 logarithm returning `None` for `0`.
    pub fn checked_ilog2(self) -> (r: Option<u32>)
        ensures match r { Option::Some(k) => self > 0u16 && (k as Nat) == ilog2_nat(self as Nat), Option::None => self == 0u16 }
    { if self > 0u16 { Option::Some(self.ilog2()) } else { Option::None } }

    /// Smallest power of two `>= self`, provided it fits in `u16`.
    pub fn next_power_of_two(self) -> (p: u16)
        requires self <= 0x8000u16
        ensures p.is_power_of_two() && self <= p && (p == 1u16 || p / 2u16 < self)
    {
        if self <= 1u16 {
            1u16
        } else {
            let shift: u32 = u16::BITS - (self - 1u16).leading_zeros();
            1u16 << shift
        }
    }

    /// Checked smallest power of two `>= self`.
    pub fn checked_next_power_of_two(self) -> (r: Option<u16>)
        ensures match r {
            Option::Some(p) => self <= 0x8000u16 && p.is_power_of_two() && self <= p && (p == 1u16 || p / 2u16 < self),
            Option::None => self > 0x8000u16,
        }
    { if self <= 0x8000u16 { Option::Some(self.next_power_of_two()) } else { Option::None } }

    /// Rounds `self` up to the nearest multiple of power-of-two `align`.
    pub fn align_up(self, align: u16) -> (a: u16)
        requires align.is_power_of_two() && align_up_nat(self as Nat, align as Nat) <= (u16::MAX as Nat)
        ensures (a as Nat) == align_up_nat(self as Nat, align as Nat) && self <= a && a % align == 0u16
    {
        let mask: u16 = align - 1u16;
        (self + mask) & (!mask)
    }

    /// Checked round-up to a power-of-two `align`.
    pub fn checked_align_up(self, align: u16) -> (r: Option<u16>)
        requires align.is_power_of_two()
        ensures match r {
            Option::Some(a) => (a as Nat) == align_up_nat(self as Nat, align as Nat) && self <= a && a % align == 0u16,
            Option::None => align_up_nat(self as Nat, align as Nat) > (u16::MAX as Nat),
        }
    {
        let mask: u16 = align - 1u16;
        if self <= u16::MAX - mask {
            Option::Some((self + mask) & (!mask))
        } else {
            Option::None
        }
    }

    /// Absolute difference `|self - other|`.
    pub fn abs_diff(self, other: u16) -> (d: u16)
        ensures (d as Int) == (self - other).abs()
    { if self >= other { self - other } else { other - self } }

    /// Overflow-free midpoint `floor((self + rhs) / 2)`.
    pub fn midpoint(self, rhs: u16) -> (m: u16)
        ensures (m as Int) == (self + rhs) / 2
    { (self & rhs) + ((self ^ rhs) >> 1u32) }

    /// Returns `true` iff `self` is an exact multiple of `rhs`.
    pub fn is_multiple_of(self, rhs: u16) -> (ok: bool)
        ensures ok <==> ((rhs == 0u16 && self == 0u16) || (rhs != 0u16 && self % rhs == 0u16))
    { if rhs == 0u16 { self == 0u16 } else { self % rhs == 0u16 } }
}

// ---- Unsigned 32-bit integer (`u32`) ----------------------------------------------------------------

impl u32 {
    /// Checked addition returning `Some(self + rhs)` iff the exact sum fits in `u32`.
    pub fn checked_add(self, rhs: u32) -> (r: Option<u32>)
        ensures match r { Option::Some(v) => (v as Int) == self + rhs, Option::None => self + rhs > u32::MAX }
    { if self <= u32::MAX - rhs { Option::Some(self + rhs) } else { Option::None } }

    /// Checked subtraction returning `Some(self - rhs)` iff `self >= rhs`.
    pub fn checked_sub(self, rhs: u32) -> (r: Option<u32>)
        ensures match r { Option::Some(v) => (v as Int) == self - rhs, Option::None => self < rhs }
    { if self >= rhs { Option::Some(self - rhs) } else { Option::None } }

    /// Checked multiplication returning `Some(self * rhs)` iff the exact product fits in `u32`.
    pub fn checked_mul(self, rhs: u32) -> (r: Option<u32>)
        ensures match r { Option::Some(v) => (v as Int) == self * rhs, Option::None => self * rhs > u32::MAX }
    { if rhs == 0u32 || self <= u32::MAX / rhs { Option::Some(self * rhs) } else { Option::None } }

    /// Checked division returning `Some(self / rhs)` iff `rhs != 0`.
    pub fn checked_div(self, rhs: u32) -> (r: Option<u32>)
        ensures match r { Option::Some(v) => rhs != 0u32 && (v as Int) == (self as Int) / (rhs as Int), Option::None => rhs == 0u32 }
    { if rhs != 0u32 { Option::Some(self / rhs) } else { Option::None } }

    /// Checked remainder returning `Some(self % rhs)` iff `rhs != 0`.
    pub fn checked_rem(self, rhs: u32) -> (r: Option<u32>)
        ensures match r { Option::Some(v) => rhs != 0u32 && (v as Int) == (self as Int) % (rhs as Int), Option::None => rhs == 0u32 }
    { if rhs != 0u32 { Option::Some(self % rhs) } else { Option::None } }

    /// Checked left shift returning `Some(self << rhs)` iff `rhs < u32::BITS`.
    pub fn checked_shl(self, rhs: u32) -> (r: Option<u32>)
        ensures match r { Option::Some(v) => rhs < u32::BITS && v == self << rhs, Option::None => rhs >= u32::BITS }
    { if rhs < u32::BITS { Option::Some(self << rhs) } else { Option::None } }

    /// Checked logical right shift returning `Some(self >> rhs)` iff `rhs < u32::BITS`.
    pub fn checked_shr(self, rhs: u32) -> (r: Option<u32>)
        ensures match r { Option::Some(v) => rhs < u32::BITS && v == self >> rhs, Option::None => rhs >= u32::BITS }
    { if rhs < u32::BITS { Option::Some(self >> rhs) } else { Option::None } }

    /// Checked negation returning `Some(0)` iff `self == 0`.
    pub fn checked_neg(self) -> (r: Option<u32>)
        ensures match r { Option::Some(v) => self == 0u32 && v == 0u32, Option::None => self != 0u32 }
    { if self == 0u32 { Option::Some(0u32) } else { Option::None } }

    /// Overflowing addition returning `(wrapping_sum, overflowed)`.
    pub fn overflowing_add(self, rhs: u32) -> (res: u32, ovf: bool)
        ensures res == self.wrapping_add(rhs) && ovf == (self + rhs > u32::MAX)
    { (self.wrapping_add(rhs), self > u32::MAX - rhs) }

    /// Overflowing subtraction returning `(wrapping_diff, borrowed)`.
    pub fn overflowing_sub(self, rhs: u32) -> (res: u32, ovf: bool)
        ensures res == self.wrapping_sub(rhs) && ovf == (self < rhs)
    { (self.wrapping_sub(rhs), self < rhs) }

    /// Overflowing multiplication returning `(wrapping_prod, overflowed)`.
    pub fn overflowing_mul(self, rhs: u32) -> (res: u32, ovf: bool)
        ensures res == self.wrapping_mul(rhs) && ovf == (self * rhs > u32::MAX)
    { (self.wrapping_mul(rhs), rhs != 0u32 && self > u32::MAX / rhs) }

    /// Overflowing unsigned division (`ovf` is always `false`).
    pub fn overflowing_div(self, rhs: u32) -> (res: u32, ovf: bool)
        requires rhs != 0u32
        ensures (res as Int) == (self as Int) / (rhs as Int) && !ovf
    { (self / rhs, false) }

    /// Overflowing unsigned remainder (`ovf` is always `false`).
    pub fn overflowing_rem(self, rhs: u32) -> (res: u32, ovf: bool)
        requires rhs != 0u32
        ensures (res as Int) == (self as Int) % (rhs as Int) && !ovf
    { (self % rhs, false) }

    /// Overflowing left shift masking shift amount by `31`.
    pub fn overflowing_shl(self, rhs: u32) -> (res: u32, ovf: bool)
        ensures res == self.wrapping_shl(rhs) && ovf == (rhs >= u32::BITS)
    { (self.wrapping_shl(rhs), rhs >= u32::BITS) }

    /// Overflowing right shift masking shift amount by `31`.
    pub fn overflowing_shr(self, rhs: u32) -> (res: u32, ovf: bool)
        ensures res == self.wrapping_shr(rhs) && ovf == (rhs >= u32::BITS)
    { (self.wrapping_shr(rhs), rhs >= u32::BITS) }

    /// Overflowing negation (`ovf` holds iff `self != 0`).
    pub fn overflowing_neg(self) -> (res: u32, ovf: bool)
        ensures res == self.wrapping_neg() && ovf == (self != 0u32)
    { (self.wrapping_neg(), self != 0u32) }

    /// Saturating addition clamping at `u32::MAX`.
    pub fn saturating_add(self, rhs: u32) -> (r: u32)
        ensures (r as Int) == (self + rhs).min(u32::MAX as Int)
    { if self <= u32::MAX - rhs { self + rhs } else { u32::MAX } }

    /// Saturating subtraction clamping at `0`.
    pub fn saturating_sub(self, rhs: u32) -> (r: u32)
        ensures (r as Int) == (self - rhs).max(0)
    { if self >= rhs { self - rhs } else { 0u32 } }

    /// Saturating multiplication clamping at `u32::MAX`.
    pub fn saturating_mul(self, rhs: u32) -> (r: u32)
        ensures (r as Int) == (self * rhs).min(u32::MAX as Int)
    { if rhs == 0u32 || self <= u32::MAX / rhs { self * rhs } else { u32::MAX } }

    /// Unsigned Euclidean division.
    pub fn div_euclid(self, rhs: u32) -> (q: u32)
        requires rhs != 0u32
        ensures (q as Int) == (self as Int).div_euclid(rhs as Int)
    { self / rhs }

    /// Unsigned Euclidean remainder.
    pub fn rem_euclid(self, rhs: u32) -> (r: u32)
        requires rhs != 0u32
        ensures (r as Int) == (self as Int).rem_euclid(rhs as Int)
    { self % rhs }

    /// Checked unsigned Euclidean division.
    pub fn checked_div_euclid(self, rhs: u32) -> (r: Option<u32>)
        ensures match r { Option::Some(q) => rhs != 0u32 && (q as Int) == (self as Int).div_euclid(rhs as Int), Option::None => rhs == 0u32 }
    { self.checked_div(rhs) }

    /// Checked unsigned Euclidean remainder.
    pub fn checked_rem_euclid(self, rhs: u32) -> (r: Option<u32>)
        ensures match r { Option::Some(m) => rhs != 0u32 && (m as Int) == (self as Int).rem_euclid(rhs as Int), Option::None => rhs == 0u32 }
    { self.checked_rem(rhs) }

    /// Addition with carry-in and carry-out.
    pub fn carrying_add(self, rhs: u32, carry: bool) -> (sum: u32, carry_out: bool)
        ensures (sum as Int) + (carry_out as Int) * (2 as Int).pow(32) == self + rhs + (carry as Int)
    {
        let (s1, c1) = self.overflowing_add(rhs);
        let (s2, c2) = s1.overflowing_add(carry as u32);
        (s2, c1 || c2)
    }

    /// Subtraction with borrow-in and borrow-out.
    pub fn borrowing_sub(self, rhs: u32, borrow: bool) -> (diff: u32, borrow_out: bool)
        ensures (diff as Int) - (borrow_out as Int) * (2 as Int).pow(32) == self - rhs - (borrow as Int)
    {
        let (d1, b1) = self.overflowing_sub(rhs);
        let (d2, b2) = d1.overflowing_sub(borrow as u32);
        (d2, b1 || b2)
    }

    /// Full-width 32x32 -> 64-bit multiplication returning `(lo, hi)`.
    pub fn widening_mul(self, rhs: u32) -> (lo: u32, hi: u32)
        ensures (lo as Int) + (hi as Int) * (2 as Int).pow(32) == self * rhs
    {
        let prod: u64 = (self as u64) * (rhs as u64);
        (u32::truncate(prod), u32::truncate(prod >> 32u32))
    }

    /// Checked fallible conversion from any `S: TryFromIntSrc` into `u32`.
    pub fn try_from<S: TryFromIntSrc>(x: S) -> (r: Result<u32, TryFromIntError>)
        ensures match r {
            Result::Ok(v) => fits::<u32>(x.to_int_spec()) && (v as Int) == x.to_int_spec(),
            Result::Err(_) => !fits::<u32>(x.to_int_spec()),
        }
    {
        let (is_neg, mag) = x.to_sign_mag();
        if !is_neg && mag <= (u32::MAX as u64) {
            Result::Ok(u32::narrow(mag))
        } else {
            Result::Err(TryFromIntError)
        }
    }

    /// Number of leading zero bits (`0..=32`).
    pub fn leading_zeros(self) -> (n: u32)
        ensures (n as Nat) == leading_zeros_nat(self as Nat, 32) && n <= u32::BITS
    {
        let mut w: u32 = u32::BITS;
        let mut n: u32 = 0u32;
        while w > 0u32 && self < (1u32 << (w - 1u32))
            invariant w <= u32::BITS && n + w == u32::BITS
            invariant (n as Nat) + leading_zeros_nat(self as Nat, w as Nat) == leading_zeros_nat(self as Nat, 32)
            decreases w
        {
            n += 1u32;
            w -= 1u32;
        }
        n
    }

    /// Number of trailing zero bits (`0..=32`).
    pub fn trailing_zeros(self) -> (n: u32)
        ensures (n as Nat) == trailing_zeros_nat(self as Nat, 32) && n <= u32::BITS
    {
        let mut x: u32 = self;
        let mut w: u32 = u32::BITS;
        let mut n: u32 = 0u32;
        while w > 0u32 && ((x & 1u32) == 0u32)
            invariant w <= u32::BITS && n + w == u32::BITS
            invariant (n as Nat) + trailing_zeros_nat(x as Nat, w as Nat) == trailing_zeros_nat(self as Nat, 32)
            decreases w
        {
            x = x >> 1u32;
            n += 1u32;
            w -= 1u32;
        }
        n
    }

    /// Number of leading one bits (`0..=32`).
    pub fn leading_ones(self) -> (n: u32)
        ensures n == (!self).leading_zeros() && n <= u32::BITS
    { (!self).leading_zeros() }

    /// Number of trailing one bits (`0..=32`).
    pub fn trailing_ones(self) -> (n: u32)
        ensures n == (!self).trailing_zeros() && n <= u32::BITS
    { (!self).trailing_zeros() }

    /// Number of set (`1`) bits (`0..=32`).
    pub fn count_ones(self) -> (n: u32)
        ensures (n as Nat) == count_ones_nat(self as Nat, 32) && n <= u32::BITS
    {
        let mut x: u32 = self;
        let mut w: u32 = u32::BITS;
        let mut n: u32 = 0u32;
        while w > 0u32
            invariant w <= u32::BITS && n <= u32::BITS - w
            invariant (n as Nat) + count_ones_nat(x as Nat, w as Nat) == count_ones_nat(self as Nat, 32)
            decreases w
        {
            if (x & 1u32) != 0u32 {
                n += 1u32;
            }
            x = x >> 1u32;
            w -= 1u32;
        }
        n
    }

    /// Number of clear (`0`) bits (`0..=32`).
    pub fn count_zeros(self) -> (n: u32)
        ensures n == u32::BITS - self.count_ones()
    { u32::BITS - self.count_ones() }

    /// Left bit rotation by `n` bits (modulo `32`).
    pub fn rotate_left(self, n: u32) -> (r: u32)
        ensures (r as Nat) == rotl_nat(self as Nat, n as Nat, 32)
    {
        let k: u32 = n & 31u32;
        if k == 0u32 {
            self
        } else {
            (self << k) | (self >> (u32::BITS - k))
        }
    }

    /// Right bit rotation by `n` bits (modulo `32`).
    pub fn rotate_right(self, n: u32) -> (r: u32)
        ensures (r as Nat) == rotr_nat(self as Nat, n as Nat, 32)
    {
        let k: u32 = n & 31u32;
        if k == 0u32 {
            self
        } else {
            (self >> k) | (self << (u32::BITS - k))
        }
    }

    /// Reverses the order of all 32 bits.
    pub fn reverse_bits(self) -> (r: u32)
        ensures (r as Nat) == reverse_bits_nat(self as Nat, 32)
    {
        let mut x: u32 = self;
        let mut w: u32 = u32::BITS;
        let mut acc: u32 = 0u32;
        while w > 0u32
            invariant w <= u32::BITS
            invariant (acc as Nat) < (2 as Nat).pow((u32::BITS - w) as Nat)
            invariant reverse_bits_acc(x as Nat, w as Nat, acc as Nat) == reverse_bits_nat(self as Nat, 32)
            decreases w
        {
            acc = (acc << 1u32) | (x & 1u32);
            x = x >> 1u32;
            w -= 1u32;
        }
        acc
    }

    /// Reverses the order of the 4 bytes.
    pub fn swap_bytes(self) -> (r: u32)
        ensures (r as Nat) == swap_bytes_acc(self as Nat, 4, 0)
    {
        let b0: u32 = (self & 0x0000_00ffu32) << 24u32;
        let b1: u32 = (self & 0x0000_ff00u32) << 8u32;
        let b2: u32 = (self & 0x00ff_0000u32) >> 8u32;
        let b3: u32 = (self & 0xff00_0000u32) >> 24u32;
        b0 | b1 | b2 | b3
    }

    /// Returns `true` iff `self` is a power of two.
    pub open(pub) fn is_power_of_two(self) -> (p: bool)
        ensures p <==> (self != 0u32 && ((self & (self - 1u32)) == 0u32))
    { self != 0u32 && ((self & (self - 1u32)) == 0u32) }

    /// Floor base-2 logarithm of `self > 0`.
    pub fn ilog2(self) -> (k: u32)
        requires self > 0u32
        ensures (k as Nat) == ilog2_nat(self as Nat) && k < u32::BITS
    { (u32::BITS - 1u32) - self.leading_zeros() }

    /// Checked floor base-2 logarithm returning `None` for `0`.
    pub fn checked_ilog2(self) -> (r: Option<u32>)
        ensures match r { Option::Some(k) => self > 0u32 && (k as Nat) == ilog2_nat(self as Nat), Option::None => self == 0u32 }
    { if self > 0u32 { Option::Some(self.ilog2()) } else { Option::None } }

    /// Smallest power of two `>= self`, provided it fits in `u32`.
    pub fn next_power_of_two(self) -> (p: u32)
        requires self <= 0x8000_0000u32
        ensures p.is_power_of_two() && self <= p && (p == 1u32 || p / 2u32 < self)
    {
        if self <= 1u32 {
            1u32
        } else {
            let shift: u32 = u32::BITS - (self - 1u32).leading_zeros();
            1u32 << shift
        }
    }

    /// Checked smallest power of two `>= self`.
    pub fn checked_next_power_of_two(self) -> (r: Option<u32>)
        ensures match r {
            Option::Some(p) => self <= 0x8000_0000u32 && p.is_power_of_two() && self <= p && (p == 1u32 || p / 2u32 < self),
            Option::None => self > 0x8000_0000u32,
        }
    { if self <= 0x8000_0000u32 { Option::Some(self.next_power_of_two()) } else { Option::None } }

    /// Rounds `self` up to the nearest multiple of power-of-two `align`.
    pub fn align_up(self, align: u32) -> (a: u32)
        requires align.is_power_of_two() && align_up_nat(self as Nat, align as Nat) <= (u32::MAX as Nat)
        ensures (a as Nat) == align_up_nat(self as Nat, align as Nat) && self <= a && a % align == 0u32
    {
        let mask: u32 = align - 1u32;
        (self + mask) & (!mask)
    }

    /// Checked round-up to a power-of-two `align`.
    pub fn checked_align_up(self, align: u32) -> (r: Option<u32>)
        requires align.is_power_of_two()
        ensures match r {
            Option::Some(a) => (a as Nat) == align_up_nat(self as Nat, align as Nat) && self <= a && a % align == 0u32,
            Option::None => align_up_nat(self as Nat, align as Nat) > (u32::MAX as Nat),
        }
    {
        let mask: u32 = align - 1u32;
        if self <= u32::MAX - mask {
            Option::Some((self + mask) & (!mask))
        } else {
            Option::None
        }
    }

    /// Absolute difference `|self - other|`.
    pub fn abs_diff(self, other: u32) -> (d: u32)
        ensures (d as Int) == (self - other).abs()
    { if self >= other { self - other } else { other - self } }

    /// Overflow-free midpoint `floor((self + rhs) / 2)`.
    pub fn midpoint(self, rhs: u32) -> (m: u32)
        ensures (m as Int) == (self + rhs) / 2
    { (self & rhs) + ((self ^ rhs) >> 1u32) }

    /// Returns `true` iff `self` is an exact multiple of `rhs`.
    pub fn is_multiple_of(self, rhs: u32) -> (ok: bool)
        ensures ok <==> ((rhs == 0u32 && self == 0u32) || (rhs != 0u32 && self % rhs == 0u32))
    { if rhs == 0u32 { self == 0u32 } else { self % rhs == 0u32 } }
}

// ---- Unsigned 64-bit integer (`u64`) ----------------------------------------------------------------

impl u64 {
    /// Checked addition returning `Some(self + rhs)` iff the exact sum fits in `u64`.
    pub fn checked_add(self, rhs: u64) -> (r: Option<u64>)
        ensures match r { Option::Some(v) => (v as Int) == self + rhs, Option::None => self + rhs > u64::MAX }
    { if self <= u64::MAX - rhs { Option::Some(self + rhs) } else { Option::None } }

    /// Checked subtraction returning `Some(self - rhs)` iff `self >= rhs`.
    pub fn checked_sub(self, rhs: u64) -> (r: Option<u64>)
        ensures match r { Option::Some(v) => (v as Int) == self - rhs, Option::None => self < rhs }
    { if self >= rhs { Option::Some(self - rhs) } else { Option::None } }

    /// Checked multiplication returning `Some(self * rhs)` iff the exact product fits in `u64`.
    pub fn checked_mul(self, rhs: u64) -> (r: Option<u64>)
        ensures match r { Option::Some(v) => (v as Int) == self * rhs, Option::None => self * rhs > u64::MAX }
    { if rhs == 0u64 || self <= u64::MAX / rhs { Option::Some(self * rhs) } else { Option::None } }

    /// Checked division returning `Some(self / rhs)` iff `rhs != 0`.
    pub fn checked_div(self, rhs: u64) -> (r: Option<u64>)
        ensures match r { Option::Some(v) => rhs != 0u64 && (v as Int) == (self as Int) / (rhs as Int), Option::None => rhs == 0u64 }
    { if rhs != 0u64 { Option::Some(self / rhs) } else { Option::None } }

    /// Checked remainder returning `Some(self % rhs)` iff `rhs != 0`.
    pub fn checked_rem(self, rhs: u64) -> (r: Option<u64>)
        ensures match r { Option::Some(v) => rhs != 0u64 && (v as Int) == (self as Int) % (rhs as Int), Option::None => rhs == 0u64 }
    { if rhs != 0u64 { Option::Some(self % rhs) } else { Option::None } }

    /// Checked left shift returning `Some(self << rhs)` iff `rhs < u64::BITS`.
    pub fn checked_shl(self, rhs: u32) -> (r: Option<u64>)
        ensures match r { Option::Some(v) => rhs < u64::BITS && v == self << rhs, Option::None => rhs >= u64::BITS }
    { if rhs < u64::BITS { Option::Some(self << rhs) } else { Option::None } }

    /// Checked logical right shift returning `Some(self >> rhs)` iff `rhs < u64::BITS`.
    pub fn checked_shr(self, rhs: u32) -> (r: Option<u64>)
        ensures match r { Option::Some(v) => rhs < u64::BITS && v == self >> rhs, Option::None => rhs >= u64::BITS }
    { if rhs < u64::BITS { Option::Some(self >> rhs) } else { Option::None } }

    /// Checked negation returning `Some(0)` iff `self == 0`.
    pub fn checked_neg(self) -> (r: Option<u64>)
        ensures match r { Option::Some(v) => self == 0u64 && v == 0u64, Option::None => self != 0u64 }
    { if self == 0u64 { Option::Some(0u64) } else { Option::None } }

    /// Overflowing addition returning `(wrapping_sum, overflowed)`.
    pub fn overflowing_add(self, rhs: u64) -> (res: u64, ovf: bool)
        ensures res == self.wrapping_add(rhs) && ovf == (self + rhs > u64::MAX)
    { (self.wrapping_add(rhs), self > u64::MAX - rhs) }

    /// Overflowing subtraction returning `(wrapping_diff, borrowed)`.
    pub fn overflowing_sub(self, rhs: u64) -> (res: u64, ovf: bool)
        ensures res == self.wrapping_sub(rhs) && ovf == (self < rhs)
    { (self.wrapping_sub(rhs), self < rhs) }

    /// Overflowing multiplication returning `(wrapping_prod, overflowed)`.
    pub fn overflowing_mul(self, rhs: u64) -> (res: u64, ovf: bool)
        ensures res == self.wrapping_mul(rhs) && ovf == (self * rhs > u64::MAX)
    { (self.wrapping_mul(rhs), rhs != 0u64 && self > u64::MAX / rhs) }

    /// Overflowing unsigned division (`ovf` is always `false`).
    pub fn overflowing_div(self, rhs: u64) -> (res: u64, ovf: bool)
        requires rhs != 0u64
        ensures (res as Int) == (self as Int) / (rhs as Int) && !ovf
    { (self / rhs, false) }

    /// Overflowing unsigned remainder (`ovf` is always `false`).
    pub fn overflowing_rem(self, rhs: u64) -> (res: u64, ovf: bool)
        requires rhs != 0u64
        ensures (res as Int) == (self as Int) % (rhs as Int) && !ovf
    { (self % rhs, false) }

    /// Overflowing left shift masking shift amount by `63`.
    pub fn overflowing_shl(self, rhs: u32) -> (res: u64, ovf: bool)
        ensures res == self.wrapping_shl(rhs) && ovf == (rhs >= u64::BITS)
    { (self.wrapping_shl(rhs), rhs >= u64::BITS) }

    /// Overflowing right shift masking shift amount by `63`.
    pub fn overflowing_shr(self, rhs: u32) -> (res: u64, ovf: bool)
        ensures res == self.wrapping_shr(rhs) && ovf == (rhs >= u64::BITS)
    { (self.wrapping_shr(rhs), rhs >= u64::BITS) }

    /// Overflowing negation (`ovf` holds iff `self != 0`).
    pub fn overflowing_neg(self) -> (res: u64, ovf: bool)
        ensures res == self.wrapping_neg() && ovf == (self != 0u64)
    { (self.wrapping_neg(), self != 0u64) }

    /// Saturating addition clamping at `u64::MAX`.
    pub fn saturating_add(self, rhs: u64) -> (r: u64)
        ensures (r as Int) == (self + rhs).min(u64::MAX as Int)
    { if self <= u64::MAX - rhs { self + rhs } else { u64::MAX } }

    /// Saturating subtraction clamping at `0`.
    pub fn saturating_sub(self, rhs: u64) -> (r: u64)
        ensures (r as Int) == (self - rhs).max(0)
    { if self >= rhs { self - rhs } else { 0u64 } }

    /// Saturating multiplication clamping at `u64::MAX`.
    pub fn saturating_mul(self, rhs: u64) -> (r: u64)
        ensures (r as Int) == (self * rhs).min(u64::MAX as Int)
    { if rhs == 0u64 || self <= u64::MAX / rhs { self * rhs } else { u64::MAX } }

    /// Unsigned Euclidean division.
    pub fn div_euclid(self, rhs: u64) -> (q: u64)
        requires rhs != 0u64
        ensures (q as Int) == (self as Int).div_euclid(rhs as Int)
    { self / rhs }

    /// Unsigned Euclidean remainder.
    pub fn rem_euclid(self, rhs: u64) -> (r: u64)
        requires rhs != 0u64
        ensures (r as Int) == (self as Int).rem_euclid(rhs as Int)
    { self % rhs }

    /// Checked unsigned Euclidean division.
    pub fn checked_div_euclid(self, rhs: u64) -> (r: Option<u64>)
        ensures match r { Option::Some(q) => rhs != 0u64 && (q as Int) == (self as Int).div_euclid(rhs as Int), Option::None => rhs == 0u64 }
    { self.checked_div(rhs) }

    /// Checked unsigned Euclidean remainder.
    pub fn checked_rem_euclid(self, rhs: u64) -> (r: Option<u64>)
        ensures match r { Option::Some(m) => rhs != 0u64 && (m as Int) == (self as Int).rem_euclid(rhs as Int), Option::None => rhs == 0u64 }
    { self.checked_rem(rhs) }

    /// Addition with carry-in and carry-out (`sum + 2^64 * carry_out == self + rhs + carry`).
    pub fn carrying_add(self, rhs: u64, carry: bool) -> (sum: u64, carry_out: bool)
        ensures (sum as Int) + (carry_out as Int) * (2 as Int).pow(64) == self + rhs + (carry as Int)
    {
        let (s1, c1) = self.overflowing_add(rhs);
        let (s2, c2) = s1.overflowing_add(carry as u64);
        (s2, c1 || c2)
    }

    /// Subtraction with borrow-in and borrow-out (`diff - 2^64 * borrow_out == self - rhs - borrow`).
    pub fn borrowing_sub(self, rhs: u64, borrow: bool) -> (diff: u64, borrow_out: bool)
        ensures (diff as Int) - (borrow_out as Int) * (2 as Int).pow(64) == self - rhs - (borrow as Int)
    {
        let (d1, b1) = self.overflowing_sub(rhs);
        let (d2, b2) = d1.overflowing_sub(borrow as u64);
        (d2, b1 || b2)
    }

    /// Full-width 64x64 -> 128-bit multiplication returning `(lo, hi)`.
    pub fn widening_mul(self, rhs: u64) -> (lo: u64, hi: u64)
        ensures (lo as Int) + (hi as Int) * (2 as Int).pow(64) == self * rhs
    {
        let a0: u64 = self & 0xffff_ffffu64;
        let a1: u64 = self >> 32u32;
        let b0: u64 = rhs & 0xffff_ffffu64;
        let b1: u64 = rhs >> 32u32;
        let p00: u64 = a0 * b0;
        let p01: u64 = a0 * b1;
        let p10: u64 = a1 * b0;
        let p11: u64 = a1 * b1;
        let mid: u64 = (p00 >> 32u32) + (p01 & 0xffff_ffffu64) + (p10 & 0xffff_ffffu64);
        let lo: u64 = (p00 & 0xffff_ffffu64) | (mid << 32u32);
        let hi: u64 = p11 + (p01 >> 32u32) + (p10 >> 32u32) + (mid >> 32u32);
        (lo, hi)
    }

    /// Checked fallible conversion from any `S: TryFromIntSrc` into `u64`.
    pub fn try_from<S: TryFromIntSrc>(x: S) -> (r: Result<u64, TryFromIntError>)
        ensures match r {
            Result::Ok(v) => fits::<u64>(x.to_int_spec()) && (v as Int) == x.to_int_spec(),
            Result::Err(_) => !fits::<u64>(x.to_int_spec()),
        }
    {
        let (is_neg, mag) = x.to_sign_mag();
        if !is_neg {
            Result::Ok(mag)
        } else {
            Result::Err(TryFromIntError)
        }
    }

    /// Number of leading zero bits (`0..=64`).
    pub fn leading_zeros(self) -> (n: u32)
        ensures (n as Nat) == leading_zeros_nat(self as Nat, 64) && n <= u64::BITS
    {
        let mut w: u32 = u64::BITS;
        let mut n: u32 = 0u32;
        while w > 0u32 && self < (1u64 << (w - 1u32))
            invariant w <= u64::BITS && n + w == u64::BITS
            invariant (n as Nat) + leading_zeros_nat(self as Nat, w as Nat) == leading_zeros_nat(self as Nat, 64)
            decreases w
        {
            n += 1u32;
            w -= 1u32;
        }
        n
    }

    /// Number of trailing zero bits (`0..=64`).
    pub fn trailing_zeros(self) -> (n: u32)
        ensures (n as Nat) == trailing_zeros_nat(self as Nat, 64) && n <= u64::BITS
    {
        let mut x: u64 = self;
        let mut w: u32 = u64::BITS;
        let mut n: u32 = 0u32;
        while w > 0u32 && ((x & 1u64) == 0u64)
            invariant w <= u64::BITS && n + w == u64::BITS
            invariant (n as Nat) + trailing_zeros_nat(x as Nat, w as Nat) == trailing_zeros_nat(self as Nat, 64)
            decreases w
        {
            x = x >> 1u32;
            n += 1u32;
            w -= 1u32;
        }
        n
    }

    /// Number of leading one bits (`0..=64`).
    pub fn leading_ones(self) -> (n: u32)
        ensures n == (!self).leading_zeros() && n <= u64::BITS
    { (!self).leading_zeros() }

    /// Number of trailing one bits (`0..=64`).
    pub fn trailing_ones(self) -> (n: u32)
        ensures n == (!self).trailing_zeros() && n <= u64::BITS
    { (!self).trailing_zeros() }

    /// Number of set (`1`) bits (`0..=64`).
    pub fn count_ones(self) -> (n: u32)
        ensures (n as Nat) == count_ones_nat(self as Nat, 64) && n <= u64::BITS
    {
        let mut x: u64 = self;
        let mut w: u32 = u64::BITS;
        let mut n: u32 = 0u32;
        while w > 0u32
            invariant w <= u64::BITS && n <= u64::BITS - w
            invariant (n as Nat) + count_ones_nat(x as Nat, w as Nat) == count_ones_nat(self as Nat, 64)
            decreases w
        {
            if (x & 1u64) != 0u64 {
                n += 1u32;
            }
            x = x >> 1u32;
            w -= 1u32;
        }
        n
    }

    /// Number of clear (`0`) bits (`0..=64`).
    pub fn count_zeros(self) -> (n: u32)
        ensures n == u64::BITS - self.count_ones()
    { u64::BITS - self.count_ones() }

    /// Left bit rotation by `n` bits (modulo `64`).
    pub fn rotate_left(self, n: u32) -> (r: u64)
        ensures (r as Nat) == rotl_nat(self as Nat, n as Nat, 64)
    {
        let k: u32 = n & 63u32;
        if k == 0u32 {
            self
        } else {
            (self << k) | (self >> (u64::BITS - k))
        }
    }

    /// Right bit rotation by `n` bits (modulo `64`).
    pub fn rotate_right(self, n: u32) -> (r: u64)
        ensures (r as Nat) == rotr_nat(self as Nat, n as Nat, 64)
    {
        let k: u32 = n & 63u32;
        if k == 0u32 {
            self
        } else {
            (self >> k) | (self << (u64::BITS - k))
        }
    }

    /// Reverses the order of all 64 bits.
    pub fn reverse_bits(self) -> (r: u64)
        ensures (r as Nat) == reverse_bits_nat(self as Nat, 64)
    {
        let mut x: u64 = self;
        let mut w: u32 = u64::BITS;
        let mut acc: u64 = 0u64;
        while w > 0u32
            invariant w <= u64::BITS
            invariant (acc as Nat) < (2 as Nat).pow((u64::BITS - w) as Nat)
            invariant reverse_bits_acc(x as Nat, w as Nat, acc as Nat) == reverse_bits_nat(self as Nat, 64)
            decreases w
        {
            acc = (acc << 1u32) | (x & 1u64);
            x = x >> 1u32;
            w -= 1u32;
        }
        acc
    }

    /// Reverses the order of the 8 bytes.
    pub fn swap_bytes(self) -> (r: u64)
        ensures (r as Nat) == swap_bytes_acc(self as Nat, 8, 0)
    {
        let b0: u64 = (self & 0x0000_0000_0000_00ffu64) << 56u32;
        let b1: u64 = (self & 0x0000_0000_0000_ff00u64) << 40u32;
        let b2: u64 = (self & 0x0000_0000_00ff_0000u64) << 24u32;
        let b3: u64 = (self & 0x0000_0000_ff00_0000u64) << 8u32;
        let b4: u64 = (self & 0x0000_00ff_0000_0000u64) >> 8u32;
        let b5: u64 = (self & 0x0000_ff00_0000_0000u64) >> 24u32;
        let b6: u64 = (self & 0x00ff_0000_0000_0000u64) >> 40u32;
        let b7: u64 = (self & 0xff00_0000_0000_0000u64) >> 56u32;
        b0 | b1 | b2 | b3 | b4 | b5 | b6 | b7
    }

    /// Returns `true` iff `self` is a power of two.
    pub open(pub) fn is_power_of_two(self) -> (p: bool)
        ensures p <==> (self != 0u64 && ((self & (self - 1u64)) == 0u64))
    { self != 0u64 && ((self & (self - 1u64)) == 0u64) }

    /// Floor base-2 logarithm of `self > 0`.
    pub fn ilog2(self) -> (k: u32)
        requires self > 0u64
        ensures (k as Nat) == ilog2_nat(self as Nat) && k < u64::BITS
    { (u64::BITS - 1u32) - self.leading_zeros() }

    /// Checked floor base-2 logarithm returning `None` for `0`.
    pub fn checked_ilog2(self) -> (r: Option<u32>)
        ensures match r { Option::Some(k) => self > 0u64 && (k as Nat) == ilog2_nat(self as Nat), Option::None => self == 0u64 }
    { if self > 0u64 { Option::Some(self.ilog2()) } else { Option::None } }

    /// Smallest power of two `>= self`, provided it fits in `u64`.
    pub fn next_power_of_two(self) -> (p: u64)
        requires self <= 0x8000_0000_0000_0000u64
        ensures p.is_power_of_two() && self <= p && (p == 1u64 || p / 2u64 < self)
    {
        if self <= 1u64 {
            1u64
        } else {
            let shift: u32 = u64::BITS - (self - 1u64).leading_zeros();
            1u64 << shift
        }
    }

    /// Checked smallest power of two `>= self`.
    pub fn checked_next_power_of_two(self) -> (r: Option<u64>)
        ensures match r {
            Option::Some(p) => self <= 0x8000_0000_0000_0000u64 && p.is_power_of_two() && self <= p && (p == 1u64 || p / 2u64 < self),
            Option::None => self > 0x8000_0000_0000_0000u64,
        }
    { if self <= 0x8000_0000_0000_0000u64 { Option::Some(self.next_power_of_two()) } else { Option::None } }

    /// Rounds `self` up to the nearest multiple of power-of-two `align`.
    pub fn align_up(self, align: u64) -> (a: u64)
        requires align.is_power_of_two() && align_up_nat(self as Nat, align as Nat) <= (u64::MAX as Nat)
        ensures (a as Nat) == align_up_nat(self as Nat, align as Nat) && self <= a && a % align == 0u64
    {
        let mask: u64 = align - 1u64;
        (self + mask) & (!mask)
    }

    /// Checked round-up to a power-of-two `align`.
    pub fn checked_align_up(self, align: u64) -> (r: Option<u64>)
        requires align.is_power_of_two()
        ensures match r {
            Option::Some(a) => (a as Nat) == align_up_nat(self as Nat, align as Nat) && self <= a && a % align == 0u64,
            Option::None => align_up_nat(self as Nat, align as Nat) > (u64::MAX as Nat),
        }
    {
        let mask: u64 = align - 1u64;
        if self <= u64::MAX - mask {
            Option::Some((self + mask) & (!mask))
        } else {
            Option::None
        }
    }

    /// Absolute difference `|self - other|`.
    pub fn abs_diff(self, other: u64) -> (d: u64)
        ensures (d as Int) == (self - other).abs()
    { if self >= other { self - other } else { other - self } }

    /// Overflow-free midpoint `floor((self + rhs) / 2)`.
    pub fn midpoint(self, rhs: u64) -> (m: u64)
        ensures (m as Int) == (self + rhs) / 2
    { (self & rhs) + ((self ^ rhs) >> 1u32) }

    /// Returns `true` iff `self` is an exact multiple of `rhs`.
    pub fn is_multiple_of(self, rhs: u64) -> (ok: bool)
        ensures ok <==> ((rhs == 0u64 && self == 0u64) || (rhs != 0u64 && self % rhs == 0u64))
    { if rhs == 0u64 { self == 0u64 } else { self % rhs == 0u64 } }
}

// ---- Pointer-sized unsigned integer (`usize`) -------------------------------------------------------

impl usize {
    /// Checked addition returning `Some(self + rhs)` iff the exact sum fits in `usize`.
    pub fn checked_add(self, rhs: usize) -> (r: Option<usize>)
        ensures match r { Option::Some(v) => (v as Int) == self + rhs, Option::None => self + rhs > usize::MAX }
    { if self <= usize::MAX - rhs { Option::Some(self + rhs) } else { Option::None } }

    /// Checked subtraction returning `Some(self - rhs)` iff `self >= rhs`.
    pub fn checked_sub(self, rhs: usize) -> (r: Option<usize>)
        ensures match r { Option::Some(v) => (v as Int) == self - rhs, Option::None => self < rhs }
    { if self >= rhs { Option::Some(self - rhs) } else { Option::None } }

    /// Checked multiplication returning `Some(self * rhs)` iff the exact product fits in `usize`.
    pub fn checked_mul(self, rhs: usize) -> (r: Option<usize>)
        ensures match r { Option::Some(v) => (v as Int) == self * rhs, Option::None => self * rhs > usize::MAX }
    { if rhs == 0usize || self <= usize::MAX / rhs { Option::Some(self * rhs) } else { Option::None } }

    /// Checked division returning `Some(self / rhs)` iff `rhs != 0`.
    pub fn checked_div(self, rhs: usize) -> (r: Option<usize>)
        ensures match r { Option::Some(v) => rhs != 0usize && (v as Int) == (self as Int) / (rhs as Int), Option::None => rhs == 0usize }
    { if rhs != 0usize { Option::Some(self / rhs) } else { Option::None } }

    /// Checked remainder returning `Some(self % rhs)` iff `rhs != 0`.
    pub fn checked_rem(self, rhs: usize) -> (r: Option<usize>)
        ensures match r { Option::Some(v) => rhs != 0usize && (v as Int) == (self as Int) % (rhs as Int), Option::None => rhs == 0usize }
    { if rhs != 0usize { Option::Some(self % rhs) } else { Option::None } }

    /// Checked left shift returning `Some(self << rhs)` iff `rhs < usize::BITS`.
    pub fn checked_shl(self, rhs: u32) -> (r: Option<usize>)
        ensures match r { Option::Some(v) => rhs < usize::BITS && v == self << rhs, Option::None => rhs >= usize::BITS }
    { if rhs < usize::BITS { Option::Some(self << rhs) } else { Option::None } }

    /// Checked logical right shift returning `Some(self >> rhs)` iff `rhs < usize::BITS`.
    pub fn checked_shr(self, rhs: u32) -> (r: Option<usize>)
        ensures match r { Option::Some(v) => rhs < usize::BITS && v == self >> rhs, Option::None => rhs >= usize::BITS }
    { if rhs < usize::BITS { Option::Some(self >> rhs) } else { Option::None } }

    /// Checked negation returning `Some(0)` iff `self == 0`.
    pub fn checked_neg(self) -> (r: Option<usize>)
        ensures match r { Option::Some(v) => self == 0usize && v == 0usize, Option::None => self != 0usize }
    { if self == 0usize { Option::Some(0usize) } else { Option::None } }

    /// Overflowing addition returning `(wrapping_sum, overflowed)`.
    pub fn overflowing_add(self, rhs: usize) -> (res: usize, ovf: bool)
        ensures res == self.wrapping_add(rhs) && ovf == (self + rhs > usize::MAX)
    { (self.wrapping_add(rhs), self > usize::MAX - rhs) }

    /// Overflowing subtraction returning `(wrapping_diff, borrowed)`.
    pub fn overflowing_sub(self, rhs: usize) -> (res: usize, ovf: bool)
        ensures res == self.wrapping_sub(rhs) && ovf == (self < rhs)
    { (self.wrapping_sub(rhs), self < rhs) }

    /// Overflowing multiplication returning `(wrapping_prod, overflowed)`.
    pub fn overflowing_mul(self, rhs: usize) -> (res: usize, ovf: bool)
        ensures res == self.wrapping_mul(rhs) && ovf == (self * rhs > usize::MAX)
    { (self.wrapping_mul(rhs), rhs != 0usize && self > usize::MAX / rhs) }

    /// Overflowing unsigned division (`ovf` is always `false`).
    pub fn overflowing_div(self, rhs: usize) -> (res: usize, ovf: bool)
        requires rhs != 0usize
        ensures (res as Int) == (self as Int) / (rhs as Int) && !ovf
    { (self / rhs, false) }

    /// Overflowing unsigned remainder (`ovf` is always `false`).
    pub fn overflowing_rem(self, rhs: usize) -> (res: usize, ovf: bool)
        requires rhs != 0usize
        ensures (res as Int) == (self as Int) % (rhs as Int) && !ovf
    { (self % rhs, false) }

    /// Overflowing left shift masking shift amount by `63`.
    pub fn overflowing_shl(self, rhs: u32) -> (res: usize, ovf: bool)
        ensures res == self.wrapping_shl(rhs) && ovf == (rhs >= usize::BITS)
    { (self.wrapping_shl(rhs), rhs >= usize::BITS) }

    /// Overflowing right shift masking shift amount by `63`.
    pub fn overflowing_shr(self, rhs: u32) -> (res: usize, ovf: bool)
        ensures res == self.wrapping_shr(rhs) && ovf == (rhs >= usize::BITS)
    { (self.wrapping_shr(rhs), rhs >= usize::BITS) }

    /// Overflowing negation (`ovf` holds iff `self != 0`).
    pub fn overflowing_neg(self) -> (res: usize, ovf: bool)
        ensures res == self.wrapping_neg() && ovf == (self != 0usize)
    { (self.wrapping_neg(), self != 0usize) }

    /// Saturating addition clamping at `usize::MAX`.
    pub fn saturating_add(self, rhs: usize) -> (r: usize)
        ensures (r as Int) == (self + rhs).min(usize::MAX as Int)
    { if self <= usize::MAX - rhs { self + rhs } else { usize::MAX } }

    /// Saturating subtraction clamping at `0`.
    pub fn saturating_sub(self, rhs: usize) -> (r: usize)
        ensures (r as Int) == (self - rhs).max(0)
    { if self >= rhs { self - rhs } else { 0usize } }

    /// Saturating multiplication clamping at `usize::MAX`.
    pub fn saturating_mul(self, rhs: usize) -> (r: usize)
        ensures (r as Int) == (self * rhs).min(usize::MAX as Int)
    { if rhs == 0usize || self <= usize::MAX / rhs { self * rhs } else { usize::MAX } }

    /// Unsigned Euclidean division.
    pub fn div_euclid(self, rhs: usize) -> (q: usize)
        requires rhs != 0usize
        ensures (q as Int) == (self as Int).div_euclid(rhs as Int)
    { self / rhs }

    /// Unsigned Euclidean remainder.
    pub fn rem_euclid(self, rhs: usize) -> (r: usize)
        requires rhs != 0usize
        ensures (r as Int) == (self as Int).rem_euclid(rhs as Int)
    { self % rhs }

    /// Checked unsigned Euclidean division.
    pub fn checked_div_euclid(self, rhs: usize) -> (r: Option<usize>)
        ensures match r { Option::Some(q) => rhs != 0usize && (q as Int) == (self as Int).div_euclid(rhs as Int), Option::None => rhs == 0usize }
    { self.checked_div(rhs) }

    /// Checked unsigned Euclidean remainder.
    pub fn checked_rem_euclid(self, rhs: usize) -> (r: Option<usize>)
        ensures match r { Option::Some(m) => rhs != 0usize && (m as Int) == (self as Int).rem_euclid(rhs as Int), Option::None => rhs == 0usize }
    { self.checked_rem(rhs) }

    /// Addition with carry-in and carry-out.
    pub fn carrying_add(self, rhs: usize, carry: bool) -> (sum: usize, carry_out: bool)
        ensures (sum as Int) + (carry_out as Int) * (2 as Int).pow(64) == self + rhs + (carry as Int)
    {
        let (s, c) = (self as u64).carrying_add(rhs as u64, carry);
        (s as usize, c)
    }

    /// Subtraction with borrow-in and borrow-out.
    pub fn borrowing_sub(self, rhs: usize, borrow: bool) -> (diff: usize, borrow_out: bool)
        ensures (diff as Int) - (borrow_out as Int) * (2 as Int).pow(64) == self - rhs - (borrow as Int)
    {
        let (d, b) = (self as u64).borrowing_sub(rhs as u64, borrow);
        (d as usize, b)
    }

    /// Full-width 64x64 -> 128-bit multiplication returning `(lo, hi)`.
    pub fn widening_mul(self, rhs: usize) -> (lo: usize, hi: usize)
        ensures (lo as Int) + (hi as Int) * (2 as Int).pow(64) == self * rhs
    {
        let (lo, hi) = (self as u64).widening_mul(rhs as u64);
        (lo as usize, hi as usize)
    }

    /// Checked fallible conversion from any `S: TryFromIntSrc` into `usize`.
    pub fn try_from<S: TryFromIntSrc>(x: S) -> (r: Result<usize, TryFromIntError>)
        ensures match r {
            Result::Ok(v) => fits::<usize>(x.to_int_spec()) && (v as Int) == x.to_int_spec(),
            Result::Err(_) => !fits::<usize>(x.to_int_spec()),
        }
    {
        let (is_neg, mag) = x.to_sign_mag();
        if !is_neg {
            Result::Ok(mag as usize)
        } else {
            Result::Err(TryFromIntError)
        }
    }

    /// Number of leading zero bits (`0..=64`).
    pub fn leading_zeros(self) -> (n: u32)
        ensures (n as Nat) == leading_zeros_nat(self as Nat, 64) && n <= usize::BITS
    { (self as u64).leading_zeros() }

    /// Number of trailing zero bits (`0..=64`).
    pub fn trailing_zeros(self) -> (n: u32)
        ensures (n as Nat) == trailing_zeros_nat(self as Nat, 64) && n <= usize::BITS
    { (self as u64).trailing_zeros() }

    /// Number of leading one bits (`0..=64`).
    pub fn leading_ones(self) -> (n: u32)
        ensures n == (!self).leading_zeros() && n <= usize::BITS
    { (!self).leading_zeros() }

    /// Number of trailing one bits (`0..=64`).
    pub fn trailing_ones(self) -> (n: u32)
        ensures n == (!self).trailing_zeros() && n <= usize::BITS
    { (!self).trailing_zeros() }

    /// Number of set (`1`) bits (`0..=64`).
    pub fn count_ones(self) -> (n: u32)
        ensures (n as Nat) == count_ones_nat(self as Nat, 64) && n <= usize::BITS
    { (self as u64).count_ones() }

    /// Number of clear (`0`) bits (`0..=64`).
    pub fn count_zeros(self) -> (n: u32)
        ensures n == usize::BITS - self.count_ones()
    { usize::BITS - self.count_ones() }

    /// Left bit rotation by `n` bits (modulo `64`).
    pub fn rotate_left(self, n: u32) -> (r: usize)
        ensures (r as Nat) == rotl_nat(self as Nat, n as Nat, 64)
    { (self as u64).rotate_left(n) as usize }

    /// Right bit rotation by `n` bits (modulo `64`).
    pub fn rotate_right(self, n: u32) -> (r: usize)
        ensures (r as Nat) == rotr_nat(self as Nat, n as Nat, 64)
    { (self as u64).rotate_right(n) as usize }

    /// Reverses the order of all 64 bits.
    pub fn reverse_bits(self) -> (r: usize)
        ensures (r as Nat) == reverse_bits_nat(self as Nat, 64)
    { (self as u64).reverse_bits() as usize }

    /// Reverses the order of the 8 bytes.
    pub fn swap_bytes(self) -> (r: usize)
        ensures (r as Nat) == swap_bytes_acc(self as Nat, 8, 0)
    { (self as u64).swap_bytes() as usize }

    /// Returns `true` iff `self` is a power of two.
    pub open(pub) fn is_power_of_two(self) -> (p: bool)
        ensures p <==> (self != 0usize && ((self & (self - 1usize)) == 0usize))
    { self != 0usize && ((self & (self - 1usize)) == 0usize) }

    /// Floor base-2 logarithm of `self > 0`.
    pub fn ilog2(self) -> (k: u32)
        requires self > 0usize
        ensures (k as Nat) == ilog2_nat(self as Nat) && k < usize::BITS
    { (usize::BITS - 1u32) - self.leading_zeros() }

    /// Checked floor base-2 logarithm returning `None` for `0`.
    pub fn checked_ilog2(self) -> (r: Option<u32>)
        ensures match r { Option::Some(k) => self > 0usize && (k as Nat) == ilog2_nat(self as Nat), Option::None => self == 0usize }
    { if self > 0usize { Option::Some(self.ilog2()) } else { Option::None } }

    /// Smallest power of two `>= self`, provided it fits in `usize`.
    pub fn next_power_of_two(self) -> (p: usize)
        requires self <= 0x8000_0000_0000_0000usize
        ensures p.is_power_of_two() && self <= p && (p == 1usize || p / 2usize < self)
    { (self as u64).next_power_of_two() as usize }

    /// Checked smallest power of two `>= self`.
    pub fn checked_next_power_of_two(self) -> (r: Option<usize>)
        ensures match r {
            Option::Some(p) => self <= 0x8000_0000_0000_0000usize && p.is_power_of_two() && self <= p && (p == 1usize || p / 2usize < self),
            Option::None => self > 0x8000_0000_0000_0000usize,
        }
    { if self <= 0x8000_0000_0000_0000usize { Option::Some(self.next_power_of_two()) } else { Option::None } }

    /// Rounds `self` up to the nearest multiple of power-of-two `align`.
    pub fn align_up(self, align: usize) -> (a: usize)
        requires align.is_power_of_two() && align_up_nat(self as Nat, align as Nat) <= (usize::MAX as Nat)
        ensures (a as Nat) == align_up_nat(self as Nat, align as Nat) && self <= a && a % align == 0usize
    { (self as u64).align_up(align as u64) as usize }

    /// Checked round-up to a power-of-two `align`.
    pub fn checked_align_up(self, align: usize) -> (r: Option<usize>)
        requires align.is_power_of_two()
        ensures match r {
            Option::Some(a) => (a as Nat) == align_up_nat(self as Nat, align as Nat) && self <= a && a % align == 0usize,
            Option::None => align_up_nat(self as Nat, align as Nat) > (usize::MAX as Nat),
        }
    {
        let mask: usize = align - 1usize;
        if self <= usize::MAX - mask {
            Option::Some((self + mask) & (!mask))
        } else {
            Option::None
        }
    }

    /// Absolute difference `|self - other|`.
    pub fn abs_diff(self, other: usize) -> (d: usize)
        ensures (d as Int) == (self - other).abs()
    { if self >= other { self - other } else { other - self } }

    /// Overflow-free midpoint `floor((self + rhs) / 2)`.
    pub fn midpoint(self, rhs: usize) -> (m: usize)
        ensures (m as Int) == (self + rhs) / 2
    { (self & rhs) + ((self ^ rhs) >> 1u32) }

    /// Returns `true` iff `self` is an exact multiple of `rhs`.
    pub fn is_multiple_of(self, rhs: usize) -> (ok: bool)
        ensures ok <==> ((rhs == 0usize && self == 0usize) || (rhs != 0usize && self % rhs == 0usize))
    { if rhs == 0usize { self == 0usize } else { self % rhs == 0usize } }
}

// ---- Signed 8-bit integer (`i8`) --------------------------------------------------------------------

impl i8 {
    /// Checked addition returning `Some(self + rhs)` iff the exact sum fits in `i8`.
    pub fn checked_add(self, rhs: i8) -> (r: Option<i8>)
        ensures match r { Option::Some(v) => (v as Int) == self + rhs, Option::None => !fits::<i8>(self + rhs) }
    { if self.add_ok(rhs) { Option::Some(self + rhs) } else { Option::None } }

    /// Checked subtraction returning `Some(self - rhs)` iff the exact difference fits in `i8`.
    pub fn checked_sub(self, rhs: i8) -> (r: Option<i8>)
        ensures match r { Option::Some(v) => (v as Int) == self - rhs, Option::None => !fits::<i8>(self - rhs) }
    { if self.sub_ok(rhs) { Option::Some(self - rhs) } else { Option::None } }

    /// Checked multiplication returning `Some(self * rhs)` iff the exact product fits in `i8`.
    pub fn checked_mul(self, rhs: i8) -> (r: Option<i8>)
        ensures match r { Option::Some(v) => (v as Int) == self * rhs, Option::None => !fits::<i8>(self * rhs) }
    { if self.mul_ok(rhs) { Option::Some(self * rhs) } else { Option::None } }

    /// Checked truncating division returning `None` on division by zero or `MIN / -1`.
    pub fn checked_div(self, rhs: i8) -> (r: Option<i8>)
        ensures match r {
            Option::Some(v) => rhs != 0i8 && !(self == i8::MIN && rhs == -1i8) && (v as Int) == (self as Int) / (rhs as Int),
            Option::None => rhs == 0i8 || (self == i8::MIN && rhs == -1i8),
        }
    { if self.div_ok(rhs) { Option::Some(self / rhs) } else { Option::None } }

    /// Checked truncating remainder returning `None` on division by zero or `MIN % -1`.
    pub fn checked_rem(self, rhs: i8) -> (r: Option<i8>)
        ensures match r {
            Option::Some(v) => rhs != 0i8 && !(self == i8::MIN && rhs == -1i8) && (v as Int) == (self as Int) % (rhs as Int),
            Option::None => rhs == 0i8 || (self == i8::MIN && rhs == -1i8),
        }
    { if self.rem_ok(rhs) { Option::Some(self % rhs) } else { Option::None } }

    /// Checked left shift returning `Some(self << rhs)` iff `rhs < i8::BITS`.
    pub fn checked_shl(self, rhs: u32) -> (r: Option<i8>)
        ensures match r { Option::Some(v) => rhs < i8::BITS && v == self << rhs, Option::None => rhs >= i8::BITS }
    { if rhs < i8::BITS { Option::Some(self << rhs) } else { Option::None } }

    /// Checked arithmetic right shift returning `Some(self >> rhs)` iff `rhs < i8::BITS`.
    pub fn checked_shr(self, rhs: u32) -> (r: Option<i8>)
        ensures match r { Option::Some(v) => rhs < i8::BITS && v == self >> rhs, Option::None => rhs >= i8::BITS }
    { if rhs < i8::BITS { Option::Some(self >> rhs) } else { Option::None } }

    /// Checked negation returning `None` for `i8::MIN`.
    pub fn checked_neg(self) -> (r: Option<i8>)
        ensures match r { Option::Some(v) => self != i8::MIN && (v as Int) == -(self as Int), Option::None => self == i8::MIN }
    { if self != i8::MIN { Option::Some(-self) } else { Option::None } }

    /// Checked absolute value returning `None` for `i8::MIN`.
    pub fn checked_abs(self) -> (r: Option<i8>)
        ensures match r { Option::Some(v) => self != i8::MIN && (v as Int) == (self as Int).abs(), Option::None => self == i8::MIN }
    { if self == i8::MIN { Option::None } else if self < 0i8 { Option::Some(-self) } else { Option::Some(self) } }

    /// Overflowing addition returning `(wrapping_sum, overflowed)`.
    pub fn overflowing_add(self, rhs: i8) -> (res: i8, ovf: bool)
        ensures res == self.wrapping_add(rhs) && ovf == !fits::<i8>(self + rhs)
    { (self.wrapping_add(rhs), !self.add_ok(rhs)) }

    /// Overflowing subtraction returning `(wrapping_diff, overflowed)`.
    pub fn overflowing_sub(self, rhs: i8) -> (res: i8, ovf: bool)
        ensures res == self.wrapping_sub(rhs) && ovf == !fits::<i8>(self - rhs)
    { (self.wrapping_sub(rhs), !self.sub_ok(rhs)) }

    /// Overflowing multiplication returning `(wrapping_prod, overflowed)`.
    pub fn overflowing_mul(self, rhs: i8) -> (res: i8, ovf: bool)
        ensures res == self.wrapping_mul(rhs) && ovf == !fits::<i8>(self * rhs)
    { (self.wrapping_mul(rhs), !self.mul_ok(rhs)) }

    /// Overflowing truncating division (`ovf` iff `self == MIN && rhs == -1`).
    pub fn overflowing_div(self, rhs: i8) -> (res: i8, ovf: bool)
        requires rhs != 0i8
        ensures res == self.wrapping_div(rhs) && ovf == (self == i8::MIN && rhs == -1i8)
    { (self.wrapping_div(rhs), self == i8::MIN && rhs == -1i8) }

    /// Overflowing truncating remainder (`ovf` iff `self == MIN && rhs == -1`).
    pub fn overflowing_rem(self, rhs: i8) -> (res: i8, ovf: bool)
        requires rhs != 0i8
        ensures res == self.wrapping_rem(rhs) && ovf == (self == i8::MIN && rhs == -1i8)
    { (self.wrapping_rem(rhs), self == i8::MIN && rhs == -1i8) }

    /// Overflowing left shift masking shift amount by `7`.
    pub fn overflowing_shl(self, rhs: u32) -> (res: i8, ovf: bool)
        ensures res == self.wrapping_shl(rhs) && ovf == (rhs >= i8::BITS)
    { (self.wrapping_shl(rhs), rhs >= i8::BITS) }

    /// Overflowing arithmetic right shift masking shift amount by `7`.
    pub fn overflowing_shr(self, rhs: u32) -> (res: i8, ovf: bool)
        ensures res == self.wrapping_shr(rhs) && ovf == (rhs >= i8::BITS)
    { (self.wrapping_shr(rhs), rhs >= i8::BITS) }

    /// Overflowing negation (`MIN.overflowing_neg() == (MIN, true)`).
    pub fn overflowing_neg(self) -> (res: i8, ovf: bool)
        ensures res == self.wrapping_neg() && ovf == (self == i8::MIN)
    { (self.wrapping_neg(), self == i8::MIN) }

    /// Overflowing absolute value (`MIN.overflowing_abs() == (MIN, true)`).
    pub fn overflowing_abs(self) -> (res: i8, ovf: bool)
        ensures ovf == (self == i8::MIN) && (ovf ==> res == i8::MIN) && (!ovf ==> (res as Int) == (self as Int).abs())
    { if self < 0i8 { self.overflowing_neg() } else { (self, false) } }

    /// Saturating addition clamping to `[i8::MIN, i8::MAX]`.
    pub fn saturating_add(self, rhs: i8) -> (r: i8)
        ensures (r as Int) == (self + rhs).max(i8::MIN as Int).min(i8::MAX as Int)
    {
        if self.add_ok(rhs) {
            self + rhs
        } else if rhs >= 0i8 {
            i8::MAX
        } else {
            i8::MIN
        }
    }

    /// Saturating subtraction clamping to `[i8::MIN, i8::MAX]`.
    pub fn saturating_sub(self, rhs: i8) -> (r: i8)
        ensures (r as Int) == (self - rhs).max(i8::MIN as Int).min(i8::MAX as Int)
    {
        if self.sub_ok(rhs) {
            self - rhs
        } else if rhs >= 0i8 {
            i8::MIN
        } else {
            i8::MAX
        }
    }

    /// Saturating multiplication clamping to `[i8::MIN, i8::MAX]`.
    pub fn saturating_mul(self, rhs: i8) -> (r: i8)
        ensures (r as Int) == (self * rhs).max(i8::MIN as Int).min(i8::MAX as Int)
    {
        if self.mul_ok(rhs) {
            self * rhs
        } else if (self > 0i8 && rhs > 0i8) || (self < 0i8 && rhs < 0i8) {
            i8::MAX
        } else {
            i8::MIN
        }
    }

    /// Saturating negation (`MIN.saturating_neg() == MAX`).
    pub fn saturating_neg(self) -> (r: i8)
        ensures (r as Int) == (-(self as Int)).min(i8::MAX as Int)
    { if self == i8::MIN { i8::MAX } else { -self } }

    /// Saturating absolute value (`MIN.saturating_abs() == MAX`).
    pub fn saturating_abs(self) -> (r: i8)
        ensures (r as Int) == (self as Int).abs().min(i8::MAX as Int)
    { if self == i8::MIN { i8::MAX } else if self < 0i8 { -self } else { self } }

    /// Signed Euclidean division (`rem_euclid >= 0`).
    pub fn div_euclid(self, rhs: i8) -> (q: i8)
        requires rhs != 0i8 && !(self == i8::MIN && rhs == -1i8)
        ensures (q as Int) == (self as Int).div_euclid(rhs as Int)
    {
        let q: i8 = self / rhs;
        if self % rhs < 0i8 {
            if rhs > 0i8 { q - 1i8 } else { q + 1i8 }
        } else {
            q
        }
    }

    /// Non-negative signed Euclidean remainder (`0 <= r < |rhs|`).
    pub fn rem_euclid(self, rhs: i8) -> (r: i8)
        requires rhs != 0i8 && !(self == i8::MIN && rhs == -1i8)
        ensures (r as Int) == (self as Int).rem_euclid(rhs as Int) && r >= 0i8
    {
        let r: i8 = self % rhs;
        if r < 0i8 {
            if rhs > 0i8 { r + rhs } else { r - rhs }
        } else {
            r
        }
    }

    /// Checked signed Euclidean division.
    pub fn checked_div_euclid(self, rhs: i8) -> (r: Option<i8>)
        ensures match r {
            Option::Some(q) => rhs != 0i8 && !(self == i8::MIN && rhs == -1i8) && (q as Int) == (self as Int).div_euclid(rhs as Int),
            Option::None => rhs == 0i8 || (self == i8::MIN && rhs == -1i8),
        }
    { if self.div_ok(rhs) { Option::Some(self.div_euclid(rhs)) } else { Option::None } }

    /// Checked signed Euclidean remainder.
    pub fn checked_rem_euclid(self, rhs: i8) -> (r: Option<i8>)
        ensures match r {
            Option::Some(m) => rhs != 0i8 && !(self == i8::MIN && rhs == -1i8) && (m as Int) == (self as Int).rem_euclid(rhs as Int),
            Option::None => rhs == 0i8 || (self == i8::MIN && rhs == -1i8),
        }
    { if self.rem_ok(rhs) { Option::Some(self.rem_euclid(rhs)) } else { Option::None } }

    /// Checked fallible conversion from any `S: TryFromIntSrc` into `i8`.
    pub fn try_from<S: TryFromIntSrc>(x: S) -> (r: Result<i8, TryFromIntError>)
        ensures match r {
            Result::Ok(v) => fits::<i8>(x.to_int_spec()) && (v as Int) == x.to_int_spec(),
            Result::Err(_) => !fits::<i8>(x.to_int_spec()),
        }
    {
        let (is_neg, mag) = x.to_sign_mag();
        if is_neg {
            if mag == 128u64 {
                Result::Ok(i8::MIN)
            } else if mag <= 127u64 {
                Result::Ok(-i8::narrow(mag))
            } else {
                Result::Err(TryFromIntError)
            }
        } else if mag <= 127u64 {
            Result::Ok(i8::narrow(mag))
        } else {
            Result::Err(TryFromIntError)
        }
    }

    /// Checked absolute value (`requires self != i8::MIN`).
    pub fn abs(self) -> (a: i8)
        requires self != i8::MIN
        ensures (a as Int) == (self as Int).abs() && a >= 0i8
    { if self < 0i8 { -self } else { self } }

    /// Total unsigned absolute value (`i8::MIN.unsigned_abs() == 128u8`).
    pub fn unsigned_abs(self) -> (a: u8)
        ensures (a as Int) == (self as Int).abs()
    { if self < 0i8 { self.cast_unsigned().wrapping_neg() } else { self.cast_unsigned() } }

    /// Total unsigned absolute difference `|self - other|`.
    pub fn abs_diff(self, other: i8) -> (d: u8)
        ensures (d as Int) == (self - other).abs()
    { if self >= other { self.wrapping_sub(other).cast_unsigned() } else { other.wrapping_sub(self).cast_unsigned() } }

    /// Sign of `self` in `{-1, 0, 1}`.
    pub open(pub) fn signum(self) -> (s: i8)
        ensures (s as Int) == (self as Int).signum()
    { if self < 0i8 { -1i8 } else if self > 0i8 { 1i8 } else { 0i8 } }

    /// Returns `true` iff `self < 0`.
    pub open(pub) fn is_negative(self) -> (neg: bool) ensures neg <==> (self < 0i8) { self < 0i8 }

    /// Returns `true` iff `self > 0`.
    pub open(pub) fn is_positive(self) -> (pos: bool) ensures pos <==> (self > 0i8) { self > 0i8 }

    /// Overflow-free midpoint rounding toward zero.
    pub fn midpoint(self, rhs: i8) -> (m: i8)
        ensures (m as Int) == (self + rhs) / 2
    {
        i8::narrow(((self as i16) + (rhs as i16)) / 2i16)
    }

    /// Number of leading zero bits of `self`'s two's-complement representation.
    pub fn leading_zeros(self) -> (n: u32) ensures n == self.cast_unsigned().leading_zeros() { self.cast_unsigned().leading_zeros() }
    /// Number of trailing zero bits of `self`'s two's-complement representation.
    pub fn trailing_zeros(self) -> (n: u32) ensures n == self.cast_unsigned().trailing_zeros() { self.cast_unsigned().trailing_zeros() }
    /// Number of leading one bits.
    pub fn leading_ones(self) -> (n: u32) ensures n == self.cast_unsigned().leading_ones() { self.cast_unsigned().leading_ones() }
    /// Number of trailing one bits.
    pub fn trailing_ones(self) -> (n: u32) ensures n == self.cast_unsigned().trailing_ones() { self.cast_unsigned().trailing_ones() }
    /// Number of set (`1`) bits.
    pub fn count_ones(self) -> (n: u32) ensures n == self.cast_unsigned().count_ones() { self.cast_unsigned().count_ones() }
    /// Number of clear (`0`) bits.
    pub fn count_zeros(self) -> (n: u32) ensures n == self.cast_unsigned().count_zeros() { self.cast_unsigned().count_zeros() }
    /// Left bit rotation by `n` bits.
    pub fn rotate_left(self, n: u32) -> (r: i8) ensures r == self.cast_unsigned().rotate_left(n).cast_signed() { self.cast_unsigned().rotate_left(n).cast_signed() }
    /// Right bit rotation by `n` bits.
    pub fn rotate_right(self, n: u32) -> (r: i8) ensures r == self.cast_unsigned().rotate_right(n).cast_signed() { self.cast_unsigned().rotate_right(n).cast_signed() }
    /// Reverses the order of all 8 bits.
    pub fn reverse_bits(self) -> (r: i8) ensures r == self.cast_unsigned().reverse_bits().cast_signed() { self.cast_unsigned().reverse_bits().cast_signed() }
    /// Reverses byte order (identity on `i8`).
    pub open(pub) fn swap_bytes(self) -> (r: i8) ensures r == self { self }
}

// ---- Signed 16-bit integer (`i16`) ------------------------------------------------------------------

impl i16 {
    /// Checked addition returning `Some(self + rhs)` iff the exact sum fits in `i16`.
    pub fn checked_add(self, rhs: i16) -> (r: Option<i16>)
        ensures match r { Option::Some(v) => (v as Int) == self + rhs, Option::None => !fits::<i16>(self + rhs) }
    { if self.add_ok(rhs) { Option::Some(self + rhs) } else { Option::None } }

    /// Checked subtraction returning `Some(self - rhs)` iff the exact difference fits in `i16`.
    pub fn checked_sub(self, rhs: i16) -> (r: Option<i16>)
        ensures match r { Option::Some(v) => (v as Int) == self - rhs, Option::None => !fits::<i16>(self - rhs) }
    { if self.sub_ok(rhs) { Option::Some(self - rhs) } else { Option::None } }

    /// Checked multiplication returning `Some(self * rhs)` iff the exact product fits in `i16`.
    pub fn checked_mul(self, rhs: i16) -> (r: Option<i16>)
        ensures match r { Option::Some(v) => (v as Int) == self * rhs, Option::None => !fits::<i16>(self * rhs) }
    { if self.mul_ok(rhs) { Option::Some(self * rhs) } else { Option::None } }

    /// Checked truncating division returning `None` on division by zero or `MIN / -1`.
    pub fn checked_div(self, rhs: i16) -> (r: Option<i16>)
        ensures match r {
            Option::Some(v) => rhs != 0i16 && !(self == i16::MIN && rhs == -1i16) && (v as Int) == (self as Int) / (rhs as Int),
            Option::None => rhs == 0i16 || (self == i16::MIN && rhs == -1i16),
        }
    { if self.div_ok(rhs) { Option::Some(self / rhs) } else { Option::None } }

    /// Checked truncating remainder returning `None` on division by zero or `MIN % -1`.
    pub fn checked_rem(self, rhs: i16) -> (r: Option<i16>)
        ensures match r {
            Option::Some(v) => rhs != 0i16 && !(self == i16::MIN && rhs == -1i16) && (v as Int) == (self as Int) % (rhs as Int),
            Option::None => rhs == 0i16 || (self == i16::MIN && rhs == -1i16),
        }
    { if self.rem_ok(rhs) { Option::Some(self % rhs) } else { Option::None } }

    /// Checked left shift returning `Some(self << rhs)` iff `rhs < i16::BITS`.
    pub fn checked_shl(self, rhs: u32) -> (r: Option<i16>)
        ensures match r { Option::Some(v) => rhs < i16::BITS && v == self << rhs, Option::None => rhs >= i16::BITS }
    { if rhs < i16::BITS { Option::Some(self << rhs) } else { Option::None } }

    /// Checked arithmetic right shift returning `Some(self >> rhs)` iff `rhs < i16::BITS`.
    pub fn checked_shr(self, rhs: u32) -> (r: Option<i16>)
        ensures match r { Option::Some(v) => rhs < i16::BITS && v == self >> rhs, Option::None => rhs >= i16::BITS }
    { if rhs < i16::BITS { Option::Some(self >> rhs) } else { Option::None } }

    /// Checked negation returning `None` for `i16::MIN`.
    pub fn checked_neg(self) -> (r: Option<i16>)
        ensures match r { Option::Some(v) => self != i16::MIN && (v as Int) == -(self as Int), Option::None => self == i16::MIN }
    { if self != i16::MIN { Option::Some(-self) } else { Option::None } }

    /// Checked absolute value returning `None` for `i16::MIN`.
    pub fn checked_abs(self) -> (r: Option<i16>)
        ensures match r { Option::Some(v) => self != i16::MIN && (v as Int) == (self as Int).abs(), Option::None => self == i16::MIN }
    { if self == i16::MIN { Option::None } else if self < 0i16 { Option::Some(-self) } else { Option::Some(self) } }

    /// Overflowing addition returning `(wrapping_sum, overflowed)`.
    pub fn overflowing_add(self, rhs: i16) -> (res: i16, ovf: bool)
        ensures res == self.wrapping_add(rhs) && ovf == !fits::<i16>(self + rhs)
    { (self.wrapping_add(rhs), !self.add_ok(rhs)) }

    /// Overflowing subtraction returning `(wrapping_diff, overflowed)`.
    pub fn overflowing_sub(self, rhs: i16) -> (res: i16, ovf: bool)
        ensures res == self.wrapping_sub(rhs) && ovf == !fits::<i16>(self - rhs)
    { (self.wrapping_sub(rhs), !self.sub_ok(rhs)) }

    /// Overflowing multiplication returning `(wrapping_prod, overflowed)`.
    pub fn overflowing_mul(self, rhs: i16) -> (res: i16, ovf: bool)
        ensures res == self.wrapping_mul(rhs) && ovf == !fits::<i16>(self * rhs)
    { (self.wrapping_mul(rhs), !self.mul_ok(rhs)) }

    /// Overflowing truncating division (`ovf` iff `self == MIN && rhs == -1`).
    pub fn overflowing_div(self, rhs: i16) -> (res: i16, ovf: bool)
        requires rhs != 0i16
        ensures res == self.wrapping_div(rhs) && ovf == (self == i16::MIN && rhs == -1i16)
    { (self.wrapping_div(rhs), self == i16::MIN && rhs == -1i16) }

    /// Overflowing truncating remainder (`ovf` iff `self == MIN && rhs == -1`).
    pub fn overflowing_rem(self, rhs: i16) -> (res: i16, ovf: bool)
        requires rhs != 0i16
        ensures res == self.wrapping_rem(rhs) && ovf == (self == i16::MIN && rhs == -1i16)
    { (self.wrapping_rem(rhs), self == i16::MIN && rhs == -1i16) }

    /// Overflowing left shift masking shift amount by `15`.
    pub fn overflowing_shl(self, rhs: u32) -> (res: i16, ovf: bool)
        ensures res == self.wrapping_shl(rhs) && ovf == (rhs >= i16::BITS)
    { (self.wrapping_shl(rhs), rhs >= i16::BITS) }

    /// Overflowing arithmetic right shift masking shift amount by `15`.
    pub fn overflowing_shr(self, rhs: u32) -> (res: i16, ovf: bool)
        ensures res == self.wrapping_shr(rhs) && ovf == (rhs >= i16::BITS)
    { (self.wrapping_shr(rhs), rhs >= i16::BITS) }

    /// Overflowing negation.
    pub fn overflowing_neg(self) -> (res: i16, ovf: bool)
        ensures res == self.wrapping_neg() && ovf == (self == i16::MIN)
    { (self.wrapping_neg(), self == i16::MIN) }

    /// Overflowing absolute value.
    pub fn overflowing_abs(self) -> (res: i16, ovf: bool)
        ensures ovf == (self == i16::MIN) && (ovf ==> res == i16::MIN) && (!ovf ==> (res as Int) == (self as Int).abs())
    { if self < 0i16 { self.overflowing_neg() } else { (self, false) } }

    /// Saturating addition clamping to `[i16::MIN, i16::MAX]`.
    pub fn saturating_add(self, rhs: i16) -> (r: i16)
        ensures (r as Int) == (self + rhs).max(i16::MIN as Int).min(i16::MAX as Int)
    {
        if self.add_ok(rhs) {
            self + rhs
        } else if rhs >= 0i16 {
            i16::MAX
        } else {
            i16::MIN
        }
    }

    /// Saturating subtraction clamping to `[i16::MIN, i16::MAX]`.
    pub fn saturating_sub(self, rhs: i16) -> (r: i16)
        ensures (r as Int) == (self - rhs).max(i16::MIN as Int).min(i16::MAX as Int)
    {
        if self.sub_ok(rhs) {
            self - rhs
        } else if rhs >= 0i16 {
            i16::MIN
        } else {
            i16::MAX
        }
    }

    /// Saturating multiplication clamping to `[i16::MIN, i16::MAX]`.
    pub fn saturating_mul(self, rhs: i16) -> (r: i16)
        ensures (r as Int) == (self * rhs).max(i16::MIN as Int).min(i16::MAX as Int)
    {
        if self.mul_ok(rhs) {
            self * rhs
        } else if (self > 0i16 && rhs > 0i16) || (self < 0i16 && rhs < 0i16) {
            i16::MAX
        } else {
            i16::MIN
        }
    }

    /// Saturating negation (`MIN.saturating_neg() == MAX`).
    pub fn saturating_neg(self) -> (r: i16)
        ensures (r as Int) == (-(self as Int)).min(i16::MAX as Int)
    { if self == i16::MIN { i16::MAX } else { -self } }

    /// Saturating absolute value (`MIN.saturating_abs() == MAX`).
    pub fn saturating_abs(self) -> (r: i16)
        ensures (r as Int) == (self as Int).abs().min(i16::MAX as Int)
    { if self == i16::MIN { i16::MAX } else if self < 0i16 { -self } else { self } }

    /// Signed Euclidean division.
    pub fn div_euclid(self, rhs: i16) -> (q: i16)
        requires rhs != 0i16 && !(self == i16::MIN && rhs == -1i16)
        ensures (q as Int) == (self as Int).div_euclid(rhs as Int)
    {
        let q: i16 = self / rhs;
        if self % rhs < 0i16 {
            if rhs > 0i16 { q - 1i16 } else { q + 1i16 }
        } else {
            q
        }
    }

    /// Non-negative signed Euclidean remainder.
    pub fn rem_euclid(self, rhs: i16) -> (r: i16)
        requires rhs != 0i16 && !(self == i16::MIN && rhs == -1i16)
        ensures (r as Int) == (self as Int).rem_euclid(rhs as Int) && r >= 0i16
    {
        let r: i16 = self % rhs;
        if r < 0i16 {
            if rhs > 0i16 { r + rhs } else { r - rhs }
        } else {
            r
        }
    }

    /// Checked signed Euclidean division.
    pub fn checked_div_euclid(self, rhs: i16) -> (r: Option<i16>)
        ensures match r {
            Option::Some(q) => rhs != 0i16 && !(self == i16::MIN && rhs == -1i16) && (q as Int) == (self as Int).div_euclid(rhs as Int),
            Option::None => rhs == 0i16 || (self == i16::MIN && rhs == -1i16),
        }
    { if self.div_ok(rhs) { Option::Some(self.div_euclid(rhs)) } else { Option::None } }

    /// Checked signed Euclidean remainder.
    pub fn checked_rem_euclid(self, rhs: i16) -> (r: Option<i16>)
        ensures match r {
            Option::Some(m) => rhs != 0i16 && !(self == i16::MIN && rhs == -1i16) && (m as Int) == (self as Int).rem_euclid(rhs as Int),
            Option::None => rhs == 0i16 || (self == i16::MIN && rhs == -1i16),
        }
    { if self.rem_ok(rhs) { Option::Some(self.rem_euclid(rhs)) } else { Option::None } }

    /// Checked fallible conversion from any `S: TryFromIntSrc` into `i16`.
    pub fn try_from<S: TryFromIntSrc>(x: S) -> (r: Result<i16, TryFromIntError>)
        ensures match r {
            Result::Ok(v) => fits::<i16>(x.to_int_spec()) && (v as Int) == x.to_int_spec(),
            Result::Err(_) => !fits::<i16>(x.to_int_spec()),
        }
    {
        let (is_neg, mag) = x.to_sign_mag();
        if is_neg {
            if mag == 32_768u64 {
                Result::Ok(i16::MIN)
            } else if mag <= 32_767u64 {
                Result::Ok(-i16::narrow(mag))
            } else {
                Result::Err(TryFromIntError)
            }
        } else if mag <= 32_767u64 {
            Result::Ok(i16::narrow(mag))
        } else {
            Result::Err(TryFromIntError)
        }
    }

    /// Checked absolute value (`requires self != i16::MIN`).
    pub fn abs(self) -> (a: i16)
        requires self != i16::MIN
        ensures (a as Int) == (self as Int).abs() && a >= 0i16
    { if self < 0i16 { -self } else { self } }

    /// Total unsigned absolute value.
    pub fn unsigned_abs(self) -> (a: u16)
        ensures (a as Int) == (self as Int).abs()
    { if self < 0i16 { self.cast_unsigned().wrapping_neg() } else { self.cast_unsigned() } }

    /// Total unsigned absolute difference `|self - other|`.
    pub fn abs_diff(self, other: i16) -> (d: u16)
        ensures (d as Int) == (self - other).abs()
    { if self >= other { self.wrapping_sub(other).cast_unsigned() } else { other.wrapping_sub(self).cast_unsigned() } }

    /// Sign of `self` in `{-1, 0, 1}`.
    pub open(pub) fn signum(self) -> (s: i16)
        ensures (s as Int) == (self as Int).signum()
    { if self < 0i16 { -1i16 } else if self > 0i16 { 1i16 } else { 0i16 } }

    /// Returns `true` iff `self < 0`.
    pub open(pub) fn is_negative(self) -> (neg: bool) ensures neg <==> (self < 0i16) { self < 0i16 }

    /// Returns `true` iff `self > 0`.
    pub open(pub) fn is_positive(self) -> (pos: bool) ensures pos <==> (self > 0i16) { self > 0i16 }

    /// Overflow-free midpoint rounding toward zero.
    pub fn midpoint(self, rhs: i16) -> (m: i16)
        ensures (m as Int) == (self + rhs) / 2
    {
        i16::narrow(((self as i32) + (rhs as i32)) / 2i32)
    }

    /// Number of leading zero bits.
    pub fn leading_zeros(self) -> (n: u32) ensures n == self.cast_unsigned().leading_zeros() { self.cast_unsigned().leading_zeros() }
    /// Number of trailing zero bits.
    pub fn trailing_zeros(self) -> (n: u32) ensures n == self.cast_unsigned().trailing_zeros() { self.cast_unsigned().trailing_zeros() }
    /// Number of leading one bits.
    pub fn leading_ones(self) -> (n: u32) ensures n == self.cast_unsigned().leading_ones() { self.cast_unsigned().leading_ones() }
    /// Number of trailing one bits.
    pub fn trailing_ones(self) -> (n: u32) ensures n == self.cast_unsigned().trailing_ones() { self.cast_unsigned().trailing_ones() }
    /// Number of set (`1`) bits.
    pub fn count_ones(self) -> (n: u32) ensures n == self.cast_unsigned().count_ones() { self.cast_unsigned().count_ones() }
    /// Number of clear (`0`) bits.
    pub fn count_zeros(self) -> (n: u32) ensures n == self.cast_unsigned().count_zeros() { self.cast_unsigned().count_zeros() }
    /// Left bit rotation by `n` bits.
    pub fn rotate_left(self, n: u32) -> (r: i16) ensures r == self.cast_unsigned().rotate_left(n).cast_signed() { self.cast_unsigned().rotate_left(n).cast_signed() }
    /// Right bit rotation by `n` bits.
    pub fn rotate_right(self, n: u32) -> (r: i16) ensures r == self.cast_unsigned().rotate_right(n).cast_signed() { self.cast_unsigned().rotate_right(n).cast_signed() }
    /// Reverses the order of all 16 bits.
    pub fn reverse_bits(self) -> (r: i16) ensures r == self.cast_unsigned().reverse_bits().cast_signed() { self.cast_unsigned().reverse_bits().cast_signed() }
    /// Reverses the order of the 2 bytes.
    pub fn swap_bytes(self) -> (r: i16) ensures r == self.cast_unsigned().swap_bytes().cast_signed() { self.cast_unsigned().swap_bytes().cast_signed() }
}

// ---- Signed 32-bit integer (`i32`) ------------------------------------------------------------------

impl i32 {
    /// Checked addition returning `Some(self + rhs)` iff the exact sum fits in `i32`.
    pub fn checked_add(self, rhs: i32) -> (r: Option<i32>)
        ensures match r { Option::Some(v) => (v as Int) == self + rhs, Option::None => !fits::<i32>(self + rhs) }
    { if self.add_ok(rhs) { Option::Some(self + rhs) } else { Option::None } }

    /// Checked subtraction returning `Some(self - rhs)` iff the exact difference fits in `i32`.
    pub fn checked_sub(self, rhs: i32) -> (r: Option<i32>)
        ensures match r { Option::Some(v) => (v as Int) == self - rhs, Option::None => !fits::<i32>(self - rhs) }
    { if self.sub_ok(rhs) { Option::Some(self - rhs) } else { Option::None } }

    /// Checked multiplication returning `Some(self * rhs)` iff the exact product fits in `i32`.
    pub fn checked_mul(self, rhs: i32) -> (r: Option<i32>)
        ensures match r { Option::Some(v) => (v as Int) == self * rhs, Option::None => !fits::<i32>(self * rhs) }
    { if self.mul_ok(rhs) { Option::Some(self * rhs) } else { Option::None } }

    /// Checked truncating division returning `None` on division by zero or `MIN / -1`.
    pub fn checked_div(self, rhs: i32) -> (r: Option<i32>)
        ensures match r {
            Option::Some(v) => rhs != 0i32 && !(self == i32::MIN && rhs == -1i32) && (v as Int) == (self as Int) / (rhs as Int),
            Option::None => rhs == 0i32 || (self == i32::MIN && rhs == -1i32),
        }
    { if self.div_ok(rhs) { Option::Some(self / rhs) } else { Option::None } }

    /// Checked truncating remainder returning `None` on division by zero or `MIN % -1`.
    pub fn checked_rem(self, rhs: i32) -> (r: Option<i32>)
        ensures match r {
            Option::Some(v) => rhs != 0i32 && !(self == i32::MIN && rhs == -1i32) && (v as Int) == (self as Int) % (rhs as Int),
            Option::None => rhs == 0i32 || (self == i32::MIN && rhs == -1i32),
        }
    { if self.rem_ok(rhs) { Option::Some(self % rhs) } else { Option::None } }

    /// Checked left shift returning `Some(self << rhs)` iff `rhs < i32::BITS`.
    pub fn checked_shl(self, rhs: u32) -> (r: Option<i32>)
        ensures match r { Option::Some(v) => rhs < i32::BITS && v == self << rhs, Option::None => rhs >= i32::BITS }
    { if rhs < i32::BITS { Option::Some(self << rhs) } else { Option::None } }

    /// Checked arithmetic right shift returning `Some(self >> rhs)` iff `rhs < i32::BITS`.
    pub fn checked_shr(self, rhs: u32) -> (r: Option<i32>)
        ensures match r { Option::Some(v) => rhs < i32::BITS && v == self >> rhs, Option::None => rhs >= i32::BITS }
    { if rhs < i32::BITS { Option::Some(self >> rhs) } else { Option::None } }

    /// Checked negation returning `None` for `i32::MIN`.
    pub fn checked_neg(self) -> (r: Option<i32>)
        ensures match r { Option::Some(v) => self != i32::MIN && (v as Int) == -(self as Int), Option::None => self == i32::MIN }
    { if self != i32::MIN { Option::Some(-self) } else { Option::None } }

    /// Checked absolute value returning `None` for `i32::MIN`.
    pub fn checked_abs(self) -> (r: Option<i32>)
        ensures match r { Option::Some(v) => self != i32::MIN && (v as Int) == (self as Int).abs(), Option::None => self == i32::MIN }
    { if self == i32::MIN { Option::None } else if self < 0i32 { Option::Some(-self) } else { Option::Some(self) } }

    /// Overflowing addition returning `(wrapping_sum, overflowed)`.
    pub fn overflowing_add(self, rhs: i32) -> (res: i32, ovf: bool)
        ensures res == self.wrapping_add(rhs) && ovf == !fits::<i32>(self + rhs)
    { (self.wrapping_add(rhs), !self.add_ok(rhs)) }

    /// Overflowing subtraction returning `(wrapping_diff, overflowed)`.
    pub fn overflowing_sub(self, rhs: i32) -> (res: i32, ovf: bool)
        ensures res == self.wrapping_sub(rhs) && ovf == !fits::<i32>(self - rhs)
    { (self.wrapping_sub(rhs), !self.sub_ok(rhs)) }

    /// Overflowing multiplication returning `(wrapping_prod, overflowed)`.
    pub fn overflowing_mul(self, rhs: i32) -> (res: i32, ovf: bool)
        ensures res == self.wrapping_mul(rhs) && ovf == !fits::<i32>(self * rhs)
    { (self.wrapping_mul(rhs), !self.mul_ok(rhs)) }

    /// Overflowing truncating division (`ovf` iff `self == MIN && rhs == -1`).
    pub fn overflowing_div(self, rhs: i32) -> (res: i32, ovf: bool)
        requires rhs != 0i32
        ensures res == self.wrapping_div(rhs) && ovf == (self == i32::MIN && rhs == -1i32)
    { (self.wrapping_div(rhs), self == i32::MIN && rhs == -1i32) }

    /// Overflowing truncating remainder (`ovf` iff `self == MIN && rhs == -1`).
    pub fn overflowing_rem(self, rhs: i32) -> (res: i32, ovf: bool)
        requires rhs != 0i32
        ensures res == self.wrapping_rem(rhs) && ovf == (self == i32::MIN && rhs == -1i32)
    { (self.wrapping_rem(rhs), self == i32::MIN && rhs == -1i32) }

    /// Overflowing left shift masking shift amount by `31`.
    pub fn overflowing_shl(self, rhs: u32) -> (res: i32, ovf: bool)
        ensures res == self.wrapping_shl(rhs) && ovf == (rhs >= i32::BITS)
    { (self.wrapping_shl(rhs), rhs >= i32::BITS) }

    /// Overflowing arithmetic right shift masking shift amount by `31`.
    pub fn overflowing_shr(self, rhs: u32) -> (res: i32, ovf: bool)
        ensures res == self.wrapping_shr(rhs) && ovf == (rhs >= i32::BITS)
    { (self.wrapping_shr(rhs), rhs >= i32::BITS) }

    /// Overflowing negation.
    pub fn overflowing_neg(self) -> (res: i32, ovf: bool)
        ensures res == self.wrapping_neg() && ovf == (self == i32::MIN)
    { (self.wrapping_neg(), self == i32::MIN) }

    /// Overflowing absolute value.
    pub fn overflowing_abs(self) -> (res: i32, ovf: bool)
        ensures ovf == (self == i32::MIN) && (ovf ==> res == i32::MIN) && (!ovf ==> (res as Int) == (self as Int).abs())
    { if self < 0i32 { self.overflowing_neg() } else { (self, false) } }

    /// Saturating addition clamping to `[i32::MIN, i32::MAX]`.
    pub fn saturating_add(self, rhs: i32) -> (r: i32)
        ensures (r as Int) == (self + rhs).max(i32::MIN as Int).min(i32::MAX as Int)
    {
        if self.add_ok(rhs) {
            self + rhs
        } else if rhs >= 0i32 {
            i32::MAX
        } else {
            i32::MIN
        }
    }

    /// Saturating subtraction clamping to `[i32::MIN, i32::MAX]`.
    pub fn saturating_sub(self, rhs: i32) -> (r: i32)
        ensures (r as Int) == (self - rhs).max(i32::MIN as Int).min(i32::MAX as Int)
    {
        if self.sub_ok(rhs) {
            self - rhs
        } else if rhs >= 0i32 {
            i32::MIN
        } else {
            i32::MAX
        }
    }

    /// Saturating multiplication clamping to `[i32::MIN, i32::MAX]`.
    pub fn saturating_mul(self, rhs: i32) -> (r: i32)
        ensures (r as Int) == (self * rhs).max(i32::MIN as Int).min(i32::MAX as Int)
    {
        if self.mul_ok(rhs) {
            self * rhs
        } else if (self > 0i32 && rhs > 0i32) || (self < 0i32 && rhs < 0i32) {
            i32::MAX
        } else {
            i32::MIN
        }
    }

    /// Saturating negation (`MIN.saturating_neg() == MAX`).
    pub fn saturating_neg(self) -> (r: i32)
        ensures (r as Int) == (-(self as Int)).min(i32::MAX as Int)
    { if self == i32::MIN { i32::MAX } else { -self } }

    /// Saturating absolute value (`MIN.saturating_abs() == MAX`).
    pub fn saturating_abs(self) -> (r: i32)
        ensures (r as Int) == (self as Int).abs().min(i32::MAX as Int)
    { if self == i32::MIN { i32::MAX } else if self < 0i32 { -self } else { self } }

    /// Signed Euclidean division.
    pub fn div_euclid(self, rhs: i32) -> (q: i32)
        requires rhs != 0i32 && !(self == i32::MIN && rhs == -1i32)
        ensures (q as Int) == (self as Int).div_euclid(rhs as Int)
    {
        let q: i32 = self / rhs;
        if self % rhs < 0i32 {
            if rhs > 0i32 { q - 1i32 } else { q + 1i32 }
        } else {
            q
        }
    }

    /// Non-negative signed Euclidean remainder.
    pub fn rem_euclid(self, rhs: i32) -> (r: i32)
        requires rhs != 0i32 && !(self == i32::MIN && rhs == -1i32)
        ensures (r as Int) == (self as Int).rem_euclid(rhs as Int) && r >= 0i32
    {
        let r: i32 = self % rhs;
        if r < 0i32 {
            if rhs > 0i32 { r + rhs } else { r - rhs }
        } else {
            r
        }
    }

    /// Checked signed Euclidean division.
    pub fn checked_div_euclid(self, rhs: i32) -> (r: Option<i32>)
        ensures match r {
            Option::Some(q) => rhs != 0i32 && !(self == i32::MIN && rhs == -1i32) && (q as Int) == (self as Int).div_euclid(rhs as Int),
            Option::None => rhs == 0i32 || (self == i32::MIN && rhs == -1i32),
        }
    { if self.div_ok(rhs) { Option::Some(self.div_euclid(rhs)) } else { Option::None } }

    /// Checked signed Euclidean remainder.
    pub fn checked_rem_euclid(self, rhs: i32) -> (r: Option<i32>)
        ensures match r {
            Option::Some(m) => rhs != 0i32 && !(self == i32::MIN && rhs == -1i32) && (m as Int) == (self as Int).rem_euclid(rhs as Int),
            Option::None => rhs == 0i32 || (self == i32::MIN && rhs == -1i32),
        }
    { if self.rem_ok(rhs) { Option::Some(self.rem_euclid(rhs)) } else { Option::None } }

    /// Checked fallible conversion from any `S: TryFromIntSrc` into `i32`.
    pub fn try_from<S: TryFromIntSrc>(x: S) -> (r: Result<i32, TryFromIntError>)
        ensures match r {
            Result::Ok(v) => fits::<i32>(x.to_int_spec()) && (v as Int) == x.to_int_spec(),
            Result::Err(_) => !fits::<i32>(x.to_int_spec()),
        }
    {
        let (is_neg, mag) = x.to_sign_mag();
        if is_neg {
            if mag == 2_147_483_648u64 {
                Result::Ok(i32::MIN)
            } else if mag <= 2_147_483_647u64 {
                Result::Ok(-i32::narrow(mag))
            } else {
                Result::Err(TryFromIntError)
            }
        } else if mag <= 2_147_483_647u64 {
            Result::Ok(i32::narrow(mag))
        } else {
            Result::Err(TryFromIntError)
        }
    }

    /// Checked absolute value (`requires self != i32::MIN`).
    pub fn abs(self) -> (a: i32)
        requires self != i32::MIN
        ensures (a as Int) == (self as Int).abs() && a >= 0i32
    { if self < 0i32 { -self } else { self } }

    /// Total unsigned absolute value.
    pub fn unsigned_abs(self) -> (a: u32)
        ensures (a as Int) == (self as Int).abs()
    { if self < 0i32 { self.cast_unsigned().wrapping_neg() } else { self.cast_unsigned() } }

    /// Total unsigned absolute difference `|self - other|`.
    pub fn abs_diff(self, other: i32) -> (d: u32)
        ensures (d as Int) == (self - other).abs()
    { if self >= other { self.wrapping_sub(other).cast_unsigned() } else { other.wrapping_sub(self).cast_unsigned() } }

    /// Sign of `self` in `{-1, 0, 1}`.
    pub open(pub) fn signum(self) -> (s: i32)
        ensures (s as Int) == (self as Int).signum()
    { if self < 0i32 { -1i32 } else if self > 0i32 { 1i32 } else { 0i32 } }

    /// Returns `true` iff `self < 0`.
    pub open(pub) fn is_negative(self) -> (neg: bool) ensures neg <==> (self < 0i32) { self < 0i32 }

    /// Returns `true` iff `self > 0`.
    pub open(pub) fn is_positive(self) -> (pos: bool) ensures pos <==> (self > 0i32) { self > 0i32 }

    /// Overflow-free midpoint rounding toward zero.
    pub fn midpoint(self, rhs: i32) -> (m: i32)
        ensures (m as Int) == (self + rhs) / 2
    {
        i32::narrow(((self as i64) + (rhs as i64)) / 2i64)
    }

    /// Number of leading zero bits.
    pub fn leading_zeros(self) -> (n: u32) ensures n == self.cast_unsigned().leading_zeros() { self.cast_unsigned().leading_zeros() }
    /// Number of trailing zero bits.
    pub fn trailing_zeros(self) -> (n: u32) ensures n == self.cast_unsigned().trailing_zeros() { self.cast_unsigned().trailing_zeros() }
    /// Number of leading one bits.
    pub fn leading_ones(self) -> (n: u32) ensures n == self.cast_unsigned().leading_ones() { self.cast_unsigned().leading_ones() }
    /// Number of trailing one bits.
    pub fn trailing_ones(self) -> (n: u32) ensures n == self.cast_unsigned().trailing_ones() { self.cast_unsigned().trailing_ones() }
    /// Number of set (`1`) bits.
    pub fn count_ones(self) -> (n: u32) ensures n == self.cast_unsigned().count_ones() { self.cast_unsigned().count_ones() }
    /// Number of clear (`0`) bits.
    pub fn count_zeros(self) -> (n: u32) ensures n == self.cast_unsigned().count_zeros() { self.cast_unsigned().count_zeros() }
    /// Left bit rotation by `n` bits.
    pub fn rotate_left(self, n: u32) -> (r: i32) ensures r == self.cast_unsigned().rotate_left(n).cast_signed() { self.cast_unsigned().rotate_left(n).cast_signed() }
    /// Right bit rotation by `n` bits.
    pub fn rotate_right(self, n: u32) -> (r: i32) ensures r == self.cast_unsigned().rotate_right(n).cast_signed() { self.cast_unsigned().rotate_right(n).cast_signed() }
    /// Reverses the order of all 32 bits.
    pub fn reverse_bits(self) -> (r: i32) ensures r == self.cast_unsigned().reverse_bits().cast_signed() { self.cast_unsigned().reverse_bits().cast_signed() }
    /// Reverses the order of the 4 bytes.
    pub fn swap_bytes(self) -> (r: i32) ensures r == self.cast_unsigned().swap_bytes().cast_signed() { self.cast_unsigned().swap_bytes().cast_signed() }
}

// ---- Signed 64-bit integer (`i64`) ------------------------------------------------------------------

impl i64 {
    /// Checked addition returning `Some(self + rhs)` iff the exact sum fits in `i64`.
    pub fn checked_add(self, rhs: i64) -> (r: Option<i64>)
        ensures match r { Option::Some(v) => (v as Int) == self + rhs, Option::None => !fits::<i64>(self + rhs) }
    { if self.add_ok(rhs) { Option::Some(self + rhs) } else { Option::None } }

    /// Checked subtraction returning `Some(self - rhs)` iff the exact difference fits in `i64`.
    pub fn checked_sub(self, rhs: i64) -> (r: Option<i64>)
        ensures match r { Option::Some(v) => (v as Int) == self - rhs, Option::None => !fits::<i64>(self - rhs) }
    { if self.sub_ok(rhs) { Option::Some(self - rhs) } else { Option::None } }

    /// Checked multiplication returning `Some(self * rhs)` iff the exact product fits in `i64`.
    pub fn checked_mul(self, rhs: i64) -> (r: Option<i64>)
        ensures match r { Option::Some(v) => (v as Int) == self * rhs, Option::None => !fits::<i64>(self * rhs) }
    { if self.mul_ok(rhs) { Option::Some(self * rhs) } else { Option::None } }

    /// Checked truncating division returning `None` on division by zero or `MIN / -1`.
    pub fn checked_div(self, rhs: i64) -> (r: Option<i64>)
        ensures match r {
            Option::Some(v) => rhs != 0i64 && !(self == i64::MIN && rhs == -1i64) && (v as Int) == (self as Int) / (rhs as Int),
            Option::None => rhs == 0i64 || (self == i64::MIN && rhs == -1i64),
        }
    { if self.div_ok(rhs) { Option::Some(self / rhs) } else { Option::None } }

    /// Checked truncating remainder returning `None` on division by zero or `MIN % -1`.
    pub fn checked_rem(self, rhs: i64) -> (r: Option<i64>)
        ensures match r {
            Option::Some(v) => rhs != 0i64 && !(self == i64::MIN && rhs == -1i64) && (v as Int) == (self as Int) % (rhs as Int),
            Option::None => rhs == 0i64 || (self == i64::MIN && rhs == -1i64),
        }
    { if self.rem_ok(rhs) { Option::Some(self % rhs) } else { Option::None } }

    /// Checked left shift returning `Some(self << rhs)` iff `rhs < i64::BITS`.
    pub fn checked_shl(self, rhs: u32) -> (r: Option<i64>)
        ensures match r { Option::Some(v) => rhs < i64::BITS && v == self << rhs, Option::None => rhs >= i64::BITS }
    { if rhs < i64::BITS { Option::Some(self << rhs) } else { Option::None } }

    /// Checked arithmetic right shift returning `Some(self >> rhs)` iff `rhs < i64::BITS`.
    pub fn checked_shr(self, rhs: u32) -> (r: Option<i64>)
        ensures match r { Option::Some(v) => rhs < i64::BITS && v == self >> rhs, Option::None => rhs >= i64::BITS }
    { if rhs < i64::BITS { Option::Some(self >> rhs) } else { Option::None } }

    /// Checked negation returning `None` for `i64::MIN`.
    pub fn checked_neg(self) -> (r: Option<i64>)
        ensures match r { Option::Some(v) => self != i64::MIN && (v as Int) == -(self as Int), Option::None => self == i64::MIN }
    { if self != i64::MIN { Option::Some(-self) } else { Option::None } }

    /// Checked absolute value returning `None` for `i64::MIN`.
    pub fn checked_abs(self) -> (r: Option<i64>)
        ensures match r { Option::Some(v) => self != i64::MIN && (v as Int) == (self as Int).abs(), Option::None => self == i64::MIN }
    { if self == i64::MIN { Option::None } else if self < 0i64 { Option::Some(-self) } else { Option::Some(self) } }

    /// Overflowing addition returning `(wrapping_sum, overflowed)`.
    pub fn overflowing_add(self, rhs: i64) -> (res: i64, ovf: bool)
        ensures res == self.wrapping_add(rhs) && ovf == !fits::<i64>(self + rhs)
    { (self.wrapping_add(rhs), !self.add_ok(rhs)) }

    /// Overflowing subtraction returning `(wrapping_diff, overflowed)`.
    pub fn overflowing_sub(self, rhs: i64) -> (res: i64, ovf: bool)
        ensures res == self.wrapping_sub(rhs) && ovf == !fits::<i64>(self - rhs)
    { (self.wrapping_sub(rhs), !self.sub_ok(rhs)) }

    /// Overflowing multiplication returning `(wrapping_prod, overflowed)`.
    pub fn overflowing_mul(self, rhs: i64) -> (res: i64, ovf: bool)
        ensures res == self.wrapping_mul(rhs) && ovf == !fits::<i64>(self * rhs)
    { (self.wrapping_mul(rhs), !self.mul_ok(rhs)) }

    /// Overflowing truncating division (`ovf` iff `self == MIN && rhs == -1`).
    pub fn overflowing_div(self, rhs: i64) -> (res: i64, ovf: bool)
        requires rhs != 0i64
        ensures res == self.wrapping_div(rhs) && ovf == (self == i64::MIN && rhs == -1i64)
    { (self.wrapping_div(rhs), self == i64::MIN && rhs == -1i64) }

    /// Overflowing truncating remainder (`ovf` iff `self == MIN && rhs == -1`).
    pub fn overflowing_rem(self, rhs: i64) -> (res: i64, ovf: bool)
        requires rhs != 0i64
        ensures res == self.wrapping_rem(rhs) && ovf == (self == i64::MIN && rhs == -1i64)
    { (self.wrapping_rem(rhs), self == i64::MIN && rhs == -1i64) }

    /// Overflowing left shift masking shift amount by `63`.
    pub fn overflowing_shl(self, rhs: u32) -> (res: i64, ovf: bool)
        ensures res == self.wrapping_shl(rhs) && ovf == (rhs >= i64::BITS)
    { (self.wrapping_shl(rhs), rhs >= i64::BITS) }

    /// Overflowing arithmetic right shift masking shift amount by `63`.
    pub fn overflowing_shr(self, rhs: u32) -> (res: i64, ovf: bool)
        ensures res == self.wrapping_shr(rhs) && ovf == (rhs >= i64::BITS)
    { (self.wrapping_shr(rhs), rhs >= i64::BITS) }

    /// Overflowing negation.
    pub fn overflowing_neg(self) -> (res: i64, ovf: bool)
        ensures res == self.wrapping_neg() && ovf == (self == i64::MIN)
    { (self.wrapping_neg(), self == i64::MIN) }

    /// Overflowing absolute value.
    pub fn overflowing_abs(self) -> (res: i64, ovf: bool)
        ensures ovf == (self == i64::MIN) && (ovf ==> res == i64::MIN) && (!ovf ==> (res as Int) == (self as Int).abs())
    { if self < 0i64 { self.overflowing_neg() } else { (self, false) } }

    /// Saturating addition clamping to `[i64::MIN, i64::MAX]`.
    pub fn saturating_add(self, rhs: i64) -> (r: i64)
        ensures (r as Int) == (self + rhs).max(i64::MIN as Int).min(i64::MAX as Int)
    {
        if self.add_ok(rhs) {
            self + rhs
        } else if rhs >= 0i64 {
            i64::MAX
        } else {
            i64::MIN
        }
    }

    /// Saturating subtraction clamping to `[i64::MIN, i64::MAX]`.
    pub fn saturating_sub(self, rhs: i64) -> (r: i64)
        ensures (r as Int) == (self - rhs).max(i64::MIN as Int).min(i64::MAX as Int)
    {
        if self.sub_ok(rhs) {
            self - rhs
        } else if rhs >= 0i64 {
            i64::MIN
        } else {
            i64::MAX
        }
    }

    /// Saturating multiplication clamping to `[i64::MIN, i64::MAX]`.
    pub fn saturating_mul(self, rhs: i64) -> (r: i64)
        ensures (r as Int) == (self * rhs).max(i64::MIN as Int).min(i64::MAX as Int)
    {
        if self.mul_ok(rhs) {
            self * rhs
        } else if (self > 0i64 && rhs > 0i64) || (self < 0i64 && rhs < 0i64) {
            i64::MAX
        } else {
            i64::MIN
        }
    }

    /// Saturating negation (`MIN.saturating_neg() == MAX`).
    pub fn saturating_neg(self) -> (r: i64)
        ensures (r as Int) == (-(self as Int)).min(i64::MAX as Int)
    { if self == i64::MIN { i64::MAX } else { -self } }

    /// Saturating absolute value (`MIN.saturating_abs() == MAX`).
    pub fn saturating_abs(self) -> (r: i64)
        ensures (r as Int) == (self as Int).abs().min(i64::MAX as Int)
    { if self == i64::MIN { i64::MAX } else if self < 0i64 { -self } else { self } }

    /// Signed Euclidean division.
    pub fn div_euclid(self, rhs: i64) -> (q: i64)
        requires rhs != 0i64 && !(self == i64::MIN && rhs == -1i64)
        ensures (q as Int) == (self as Int).div_euclid(rhs as Int)
    {
        let q: i64 = self / rhs;
        if self % rhs < 0i64 {
            if rhs > 0i64 { q - 1i64 } else { q + 1i64 }
        } else {
            q
        }
    }

    /// Non-negative signed Euclidean remainder.
    pub fn rem_euclid(self, rhs: i64) -> (r: i64)
        requires rhs != 0i64 && !(self == i64::MIN && rhs == -1i64)
        ensures (r as Int) == (self as Int).rem_euclid(rhs as Int) && r >= 0i64
    {
        let r: i64 = self % rhs;
        if r < 0i64 {
            if rhs > 0i64 { r + rhs } else { r - rhs }
        } else {
            r
        }
    }

    /// Checked signed Euclidean division.
    pub fn checked_div_euclid(self, rhs: i64) -> (r: Option<i64>)
        ensures match r {
            Option::Some(q) => rhs != 0i64 && !(self == i64::MIN && rhs == -1i64) && (q as Int) == (self as Int).div_euclid(rhs as Int),
            Option::None => rhs == 0i64 || (self == i64::MIN && rhs == -1i64),
        }
    { if self.div_ok(rhs) { Option::Some(self.div_euclid(rhs)) } else { Option::None } }

    /// Checked signed Euclidean remainder.
    pub fn checked_rem_euclid(self, rhs: i64) -> (r: Option<i64>)
        ensures match r {
            Option::Some(m) => rhs != 0i64 && !(self == i64::MIN && rhs == -1i64) && (m as Int) == (self as Int).rem_euclid(rhs as Int),
            Option::None => rhs == 0i64 || (self == i64::MIN && rhs == -1i64),
        }
    { if self.rem_ok(rhs) { Option::Some(self.rem_euclid(rhs)) } else { Option::None } }

    /// Checked fallible conversion from any `S: TryFromIntSrc` into `i64`.
    pub fn try_from<S: TryFromIntSrc>(x: S) -> (r: Result<i64, TryFromIntError>)
        ensures match r {
            Result::Ok(v) => fits::<i64>(x.to_int_spec()) && (v as Int) == x.to_int_spec(),
            Result::Err(_) => !fits::<i64>(x.to_int_spec()),
        }
    {
        let (is_neg, mag) = x.to_sign_mag();
        if is_neg {
            if mag == 0x8000_0000_0000_0000u64 {
                Result::Ok(i64::MIN)
            } else if mag <= 0x7fff_ffff_ffff_ffffu64 {
                Result::Ok(-i64::narrow(mag))
            } else {
                Result::Err(TryFromIntError)
            }
        } else if mag <= 0x7fff_ffff_ffff_ffffu64 {
            Result::Ok(i64::narrow(mag))
        } else {
            Result::Err(TryFromIntError)
        }
    }

    /// Checked absolute value (`requires self != i64::MIN`).
    pub fn abs(self) -> (a: i64)
        requires self != i64::MIN
        ensures (a as Int) == (self as Int).abs() && a >= 0i64
    { if self < 0i64 { -self } else { self } }

    /// Total unsigned absolute value.
    pub fn unsigned_abs(self) -> (a: u64)
        ensures (a as Int) == (self as Int).abs()
    { if self < 0i64 { self.cast_unsigned().wrapping_neg() } else { self.cast_unsigned() } }

    /// Total unsigned absolute difference `|self - other|`.
    pub fn abs_diff(self, other: i64) -> (d: u64)
        ensures (d as Int) == (self - other).abs()
    { if self >= other { self.wrapping_sub(other).cast_unsigned() } else { other.wrapping_sub(self).cast_unsigned() } }

    /// Sign of `self` in `{-1, 0, 1}`.
    pub open(pub) fn signum(self) -> (s: i64)
        ensures (s as Int) == (self as Int).signum()
    { if self < 0i64 { -1i64 } else if self > 0i64 { 1i64 } else { 0i64 } }

    /// Returns `true` iff `self < 0`.
    pub open(pub) fn is_negative(self) -> (neg: bool) ensures neg <==> (self < 0i64) { self < 0i64 }

    /// Returns `true` iff `self > 0`.
    pub open(pub) fn is_positive(self) -> (pos: bool) ensures pos <==> (self > 0i64) { self > 0i64 }

    /// Overflow-free midpoint rounding toward zero.
    pub fn midpoint(self, rhs: i64) -> (m: i64)
        ensures (m as Int) == (self + rhs) / 2
    {
        let floor_mid: i64 = (self & rhs) + ((self ^ rhs) >> 1u32);
        if floor_mid < 0i64 && (((self ^ rhs) & 1i64) != 0i64) {
            floor_mid + 1i64
        } else {
            floor_mid
        }
    }

    /// Number of leading zero bits.
    pub fn leading_zeros(self) -> (n: u32) ensures n == self.cast_unsigned().leading_zeros() { self.cast_unsigned().leading_zeros() }
    /// Number of trailing zero bits.
    pub fn trailing_zeros(self) -> (n: u32) ensures n == self.cast_unsigned().trailing_zeros() { self.cast_unsigned().trailing_zeros() }
    /// Number of leading one bits.
    pub fn leading_ones(self) -> (n: u32) ensures n == self.cast_unsigned().leading_ones() { self.cast_unsigned().leading_ones() }
    /// Number of trailing one bits.
    pub fn trailing_ones(self) -> (n: u32) ensures n == self.cast_unsigned().trailing_ones() { self.cast_unsigned().trailing_ones() }
    /// Number of set (`1`) bits.
    pub fn count_ones(self) -> (n: u32) ensures n == self.cast_unsigned().count_ones() { self.cast_unsigned().count_ones() }
    /// Number of clear (`0`) bits.
    pub fn count_zeros(self) -> (n: u32) ensures n == self.cast_unsigned().count_zeros() { self.cast_unsigned().count_zeros() }
    /// Left bit rotation by `n` bits.
    pub fn rotate_left(self, n: u32) -> (r: i64) ensures r == self.cast_unsigned().rotate_left(n).cast_signed() { self.cast_unsigned().rotate_left(n).cast_signed() }
    /// Right bit rotation by `n` bits.
    pub fn rotate_right(self, n: u32) -> (r: i64) ensures r == self.cast_unsigned().rotate_right(n).cast_signed() { self.cast_unsigned().rotate_right(n).cast_signed() }
    /// Reverses the order of all 64 bits.
    pub fn reverse_bits(self) -> (r: i64) ensures r == self.cast_unsigned().reverse_bits().cast_signed() { self.cast_unsigned().reverse_bits().cast_signed() }
    /// Reverses the order of the 8 bytes.
    pub fn swap_bytes(self) -> (r: i64) ensures r == self.cast_unsigned().swap_bytes().cast_signed() { self.cast_unsigned().swap_bytes().cast_signed() }
}

// ---- Pointer-sized signed integer (`isize`) ---------------------------------------------------------

impl isize {
    /// Checked addition returning `Some(self + rhs)` iff the exact sum fits in `isize`.
    pub fn checked_add(self, rhs: isize) -> (r: Option<isize>)
        ensures match r { Option::Some(v) => (v as Int) == self + rhs, Option::None => !fits::<isize>(self + rhs) }
    { if self.add_ok(rhs) { Option::Some(self + rhs) } else { Option::None } }

    /// Checked subtraction returning `Some(self - rhs)` iff the exact difference fits in `isize`.
    pub fn checked_sub(self, rhs: isize) -> (r: Option<isize>)
        ensures match r { Option::Some(v) => (v as Int) == self - rhs, Option::None => !fits::<isize>(self - rhs) }
    { if self.sub_ok(rhs) { Option::Some(self - rhs) } else { Option::None } }

    /// Checked multiplication returning `Some(self * rhs)` iff the exact product fits in `isize`.
    pub fn checked_mul(self, rhs: isize) -> (r: Option<isize>)
        ensures match r { Option::Some(v) => (v as Int) == self * rhs, Option::None => !fits::<isize>(self * rhs) }
    { if self.mul_ok(rhs) { Option::Some(self * rhs) } else { Option::None } }

    /// Checked truncating division returning `None` on division by zero or `MIN / -1`.
    pub fn checked_div(self, rhs: isize) -> (r: Option<isize>)
        ensures match r {
            Option::Some(v) => rhs != 0isize && !(self == isize::MIN && rhs == -1isize) && (v as Int) == (self as Int) / (rhs as Int),
            Option::None => rhs == 0isize || (self == isize::MIN && rhs == -1isize),
        }
    { if self.div_ok(rhs) { Option::Some(self / rhs) } else { Option::None } }

    /// Checked truncating remainder returning `None` on division by zero or `MIN % -1`.
    pub fn checked_rem(self, rhs: isize) -> (r: Option<isize>)
        ensures match r {
            Option::Some(v) => rhs != 0isize && !(self == isize::MIN && rhs == -1isize) && (v as Int) == (self as Int) % (rhs as Int),
            Option::None => rhs == 0isize || (self == isize::MIN && rhs == -1isize),
        }
    { if self.rem_ok(rhs) { Option::Some(self % rhs) } else { Option::None } }

    /// Checked left shift returning `Some(self << rhs)` iff `rhs < isize::BITS`.
    pub fn checked_shl(self, rhs: u32) -> (r: Option<isize>)
        ensures match r { Option::Some(v) => rhs < isize::BITS && v == self << rhs, Option::None => rhs >= isize::BITS }
    { if rhs < isize::BITS { Option::Some(self << rhs) } else { Option::None } }

    /// Checked arithmetic right shift returning `Some(self >> rhs)` iff `rhs < isize::BITS`.
    pub fn checked_shr(self, rhs: u32) -> (r: Option<isize>)
        ensures match r { Option::Some(v) => rhs < isize::BITS && v == self >> rhs, Option::None => rhs >= isize::BITS }
    { if rhs < isize::BITS { Option::Some(self >> rhs) } else { Option::None } }

    /// Checked negation returning `None` for `isize::MIN`.
    pub fn checked_neg(self) -> (r: Option<isize>)
        ensures match r { Option::Some(v) => self != isize::MIN && (v as Int) == -(self as Int), Option::None => self == isize::MIN }
    { if self != isize::MIN { Option::Some(-self) } else { Option::None } }

    /// Checked absolute value returning `None` for `isize::MIN`.
    pub fn checked_abs(self) -> (r: Option<isize>)
        ensures match r { Option::Some(v) => self != isize::MIN && (v as Int) == (self as Int).abs(), Option::None => self == isize::MIN }
    { if self == isize::MIN { Option::None } else if self < 0isize { Option::Some(-self) } else { Option::Some(self) } }

    /// Overflowing addition returning `(wrapping_sum, overflowed)`.
    pub fn overflowing_add(self, rhs: isize) -> (res: isize, ovf: bool)
        ensures res == self.wrapping_add(rhs) && ovf == !fits::<isize>(self + rhs)
    { (self.wrapping_add(rhs), !self.add_ok(rhs)) }

    /// Overflowing subtraction returning `(wrapping_diff, overflowed)`.
    pub fn overflowing_sub(self, rhs: isize) -> (res: isize, ovf: bool)
        ensures res == self.wrapping_sub(rhs) && ovf == !fits::<isize>(self - rhs)
    { (self.wrapping_sub(rhs), !self.sub_ok(rhs)) }

    /// Overflowing multiplication returning `(wrapping_prod, overflowed)`.
    pub fn overflowing_mul(self, rhs: isize) -> (res: isize, ovf: bool)
        ensures res == self.wrapping_mul(rhs) && ovf == !fits::<isize>(self * rhs)
    { (self.wrapping_mul(rhs), !self.mul_ok(rhs)) }

    /// Overflowing truncating division (`ovf` iff `self == MIN && rhs == -1`).
    pub fn overflowing_div(self, rhs: isize) -> (res: isize, ovf: bool)
        requires rhs != 0isize
        ensures res == self.wrapping_div(rhs) && ovf == (self == isize::MIN && rhs == -1isize)
    { (self.wrapping_div(rhs), self == isize::MIN && rhs == -1isize) }

    /// Overflowing truncating remainder (`ovf` iff `self == MIN && rhs == -1`).
    pub fn overflowing_rem(self, rhs: isize) -> (res: isize, ovf: bool)
        requires rhs != 0isize
        ensures res == self.wrapping_rem(rhs) && ovf == (self == isize::MIN && rhs == -1isize)
    { (self.wrapping_rem(rhs), self == isize::MIN && rhs == -1isize) }

    /// Overflowing left shift masking shift amount by `63`.
    pub fn overflowing_shl(self, rhs: u32) -> (res: isize, ovf: bool)
        ensures res == self.wrapping_shl(rhs) && ovf == (rhs >= isize::BITS)
    { (self.wrapping_shl(rhs), rhs >= isize::BITS) }

    /// Overflowing arithmetic right shift masking shift amount by `63`.
    pub fn overflowing_shr(self, rhs: u32) -> (res: isize, ovf: bool)
        ensures res == self.wrapping_shr(rhs) && ovf == (rhs >= isize::BITS)
    { (self.wrapping_shr(rhs), rhs >= isize::BITS) }

    /// Overflowing negation.
    pub fn overflowing_neg(self) -> (res: isize, ovf: bool)
        ensures res == self.wrapping_neg() && ovf == (self == isize::MIN)
    { (self.wrapping_neg(), self == isize::MIN) }

    /// Overflowing absolute value.
    pub fn overflowing_abs(self) -> (res: isize, ovf: bool)
        ensures ovf == (self == isize::MIN) && (ovf ==> res == isize::MIN) && (!ovf ==> (res as Int) == (self as Int).abs())
    { if self < 0isize { self.overflowing_neg() } else { (self, false) } }

    /// Saturating addition clamping to `[isize::MIN, isize::MAX]`.
    pub fn saturating_add(self, rhs: isize) -> (r: isize)
        ensures (r as Int) == (self + rhs).max(isize::MIN as Int).min(isize::MAX as Int)
    { (self as i64).saturating_add(rhs as i64) as isize }

    /// Saturating subtraction clamping to `[isize::MIN, isize::MAX]`.
    pub fn saturating_sub(self, rhs: isize) -> (r: isize)
        ensures (r as Int) == (self - rhs).max(isize::MIN as Int).min(isize::MAX as Int)
    { (self as i64).saturating_sub(rhs as i64) as isize }

    /// Saturating multiplication clamping to `[isize::MIN, isize::MAX]`.
    pub fn saturating_mul(self, rhs: isize) -> (r: isize)
        ensures (r as Int) == (self * rhs).max(isize::MIN as Int).min(isize::MAX as Int)
    { (self as i64).saturating_mul(rhs as i64) as isize }

    /// Saturating negation (`MIN.saturating_neg() == MAX`).
    pub fn saturating_neg(self) -> (r: isize)
        ensures (r as Int) == (-(self as Int)).min(isize::MAX as Int)
    { if self == isize::MIN { isize::MAX } else { -self } }

    /// Saturating absolute value (`MIN.saturating_abs() == MAX`).
    pub fn saturating_abs(self) -> (r: isize)
        ensures (r as Int) == (self as Int).abs().min(isize::MAX as Int)
    { if self == isize::MIN { isize::MAX } else if self < 0isize { -self } else { self } }

    /// Signed Euclidean division.
    pub fn div_euclid(self, rhs: isize) -> (q: isize)
        requires rhs != 0isize && !(self == isize::MIN && rhs == -1isize)
        ensures (q as Int) == (self as Int).div_euclid(rhs as Int)
    { (self as i64).div_euclid(rhs as i64) as isize }

    /// Non-negative signed Euclidean remainder.
    pub fn rem_euclid(self, rhs: isize) -> (r: isize)
        requires rhs != 0isize && !(self == isize::MIN && rhs == -1isize)
        ensures (r as Int) == (self as Int).rem_euclid(rhs as Int) && r >= 0isize
    { (self as i64).rem_euclid(rhs as i64) as isize }

    /// Checked signed Euclidean division.
    pub fn checked_div_euclid(self, rhs: isize) -> (r: Option<isize>)
        ensures match r {
            Option::Some(q) => rhs != 0isize && !(self == isize::MIN && rhs == -1isize) && (q as Int) == (self as Int).div_euclid(rhs as Int),
            Option::None => rhs == 0isize || (self == isize::MIN && rhs == -1isize),
        }
    { if self.div_ok(rhs) { Option::Some(self.div_euclid(rhs)) } else { Option::None } }

    /// Checked signed Euclidean remainder.
    pub fn checked_rem_euclid(self, rhs: isize) -> (r: Option<isize>)
        ensures match r {
            Option::Some(m) => rhs != 0isize && !(self == isize::MIN && rhs == -1isize) && (m as Int) == (self as Int).rem_euclid(rhs as Int),
            Option::None => rhs == 0isize || (self == isize::MIN && rhs == -1isize),
        }
    { if self.rem_ok(rhs) { Option::Some(self.rem_euclid(rhs)) } else { Option::None } }

    /// Checked fallible conversion from any `S: TryFromIntSrc` into `isize`.
    pub fn try_from<S: TryFromIntSrc>(x: S) -> (r: Result<isize, TryFromIntError>)
        ensures match r {
            Result::Ok(v) => fits::<isize>(x.to_int_spec()) && (v as Int) == x.to_int_spec(),
            Result::Err(_) => !fits::<isize>(x.to_int_spec()),
        }
    {
        match i64::try_from(x) {
            Result::Ok(v) => Result::Ok(v as isize),
            Result::Err(e) => Result::Err(e),
        }
    }

    /// Checked absolute value (`requires self != isize::MIN`).
    pub fn abs(self) -> (a: isize)
        requires self != isize::MIN
        ensures (a as Int) == (self as Int).abs() && a >= 0isize
    { if self < 0isize { -self } else { self } }

    /// Total unsigned absolute value.
    pub fn unsigned_abs(self) -> (a: usize)
        ensures (a as Int) == (self as Int).abs()
    { if self < 0isize { self.cast_unsigned().wrapping_neg() } else { self.cast_unsigned() } }

    /// Total unsigned absolute difference `|self - other|`.
    pub fn abs_diff(self, other: isize) -> (d: usize)
        ensures (d as Int) == (self - other).abs()
    { if self >= other { self.wrapping_sub(other).cast_unsigned() } else { other.wrapping_sub(self).cast_unsigned() } }

    /// Sign of `self` in `{-1, 0, 1}`.
    pub open(pub) fn signum(self) -> (s: isize)
        ensures (s as Int) == (self as Int).signum()
    { if self < 0isize { -1isize } else if self > 0isize { 1isize } else { 0isize } }

    /// Returns `true` iff `self < 0`.
    pub open(pub) fn is_negative(self) -> (neg: bool) ensures neg <==> (self < 0isize) { self < 0isize }

    /// Returns `true` iff `self > 0`.
    pub open(pub) fn is_positive(self) -> (pos: bool) ensures pos <==> (self > 0isize) { self > 0isize }

    /// Overflow-free midpoint rounding toward zero.
    pub fn midpoint(self, rhs: isize) -> (m: isize)
        ensures (m as Int) == (self + rhs) / 2
    { (self as i64).midpoint(rhs as i64) as isize }

    /// Number of leading zero bits.
    pub fn leading_zeros(self) -> (n: u32) ensures n == self.cast_unsigned().leading_zeros() { self.cast_unsigned().leading_zeros() }
    /// Number of trailing zero bits.
    pub fn trailing_zeros(self) -> (n: u32) ensures n == self.cast_unsigned().trailing_zeros() { self.cast_unsigned().trailing_zeros() }
    /// Number of leading one bits.
    pub fn leading_ones(self) -> (n: u32) ensures n == self.cast_unsigned().leading_ones() { self.cast_unsigned().leading_ones() }
    /// Number of trailing one bits.
    pub fn trailing_ones(self) -> (n: u32) ensures n == self.cast_unsigned().trailing_ones() { self.cast_unsigned().trailing_ones() }
    /// Number of set (`1`) bits.
    pub fn count_ones(self) -> (n: u32) ensures n == self.cast_unsigned().count_ones() { self.cast_unsigned().count_ones() }
    /// Number of clear (`0`) bits.
    pub fn count_zeros(self) -> (n: u32) ensures n == self.cast_unsigned().count_zeros() { self.cast_unsigned().count_zeros() }
    /// Left bit rotation by `n` bits.
    pub fn rotate_left(self, n: u32) -> (r: isize) ensures r == self.cast_unsigned().rotate_left(n).cast_signed() { self.cast_unsigned().rotate_left(n).cast_signed() }
    /// Right bit rotation by `n` bits.
    pub fn rotate_right(self, n: u32) -> (r: isize) ensures r == self.cast_unsigned().rotate_right(n).cast_signed() { self.cast_unsigned().rotate_right(n).cast_signed() }
    /// Reverses the order of all 64 bits.
    pub fn reverse_bits(self) -> (r: isize) ensures r == self.cast_unsigned().reverse_bits().cast_signed() { self.cast_unsigned().reverse_bits().cast_signed() }
    /// Reverses the order of the 8 bytes.
    pub fn swap_bytes(self) -> (r: isize) ensures r == self.cast_unsigned().swap_bytes().cast_signed() { self.cast_unsigned().swap_bytes().cast_signed() }
}

// ---- Target extension operations (`#[ext_op(def)]`) -------------------------------------------------

/// Cross-crate transparent specification of 64-bit count-leading-zeros.
pub open(pub) ghost fn clz64_def(x: u64) -> u64 {
    x.leading_zeros() as u64
}

/// Target-selectable 64-bit count-leading-zeros extension operation (`CoreOp::Ext`).
#[ext_op(clz64_def)]
pub fn clz64(x: u64) -> (n: u64)
    ensures n == clz64_def(x);

/// Cross-crate transparent specification of 64-bit bit-reversal.
pub open(pub) ghost fn rbit64_def(x: u64) -> u64 {
    x.reverse_bits()
}

/// Target-selectable 64-bit bit-reversal extension operation (`CoreOp::Ext`).
#[ext_op(rbit64_def)]
pub fn rbit64(x: u64) -> (r: u64)
    ensures r == rbit64_def(x);

/// Cross-crate transparent specification of 64-bit population count.
pub open(pub) ghost fn popcnt64_def(x: u64) -> u64 {
    x.count_ones() as u64
}

/// Target-selectable 64-bit population count extension operation (`CoreOp::Ext`).
#[ext_op(popcnt64_def)]
pub fn popcnt64(x: u64) -> (n: u64)
    ensures n == popcnt64_def(x);

/// Cross-crate transparent specification of 64-bit Castagnoli CRC-32C update.
pub open(pub) ghost fn crc32c_u64_def(crc: u32, data: u64) -> u32 {
    crc32c_u64_step(crc, data, 64u32)
}

/// Target-selectable 64-bit Castagnoli CRC-32C extension operation (`CoreOp::Ext`).
#[ext_op(crc32c_u64_def)]
pub fn crc32c_u64(crc: u32, data: u64) -> (out: u32)
    ensures out == crc32c_u64_def(crc, data);

// ---- Compiler rewrite rules (`#[rule]`) -------------------------------------------------------------

/// Strength-reduction rewrite: wrapping multiplication by `2^k` equals left shift by `k`.
#[rule]
pub law mul_pow2_is_shl(x: u64, k: u32)
    requires k < 64u32
    ensures x.wrapping_mul(1u64 << k) == x << k
    by bv;

/// Strength-reduction rewrite on `u32`: wrapping multiplication by `2^k` equals left shift by `k`.
#[rule]
pub law mul_pow2_is_shl_u32(x: u32, k: u32)
    requires k < 32u32
    ensures x.wrapping_mul(1u32 << k) == x << k
    by bv;

/// Strength-reduction rewrite on `usize`: wrapping multiplication by `2^k` equals left shift by `k`.
#[rule]
pub law mul_pow2_is_shl_usize(x: usize, k: u32)
    requires k < 64u32
    ensures x.wrapping_mul(1usize << k) == x << k
    by bv;

/// Strength-reduction rewrite: unsigned division by `2^k` equals logical right shift by `k`.
#[rule]
pub law div_pow2_is_shr(x: u64, k: u32)
    requires k < 64u32
    ensures x / (1u64 << k) == x >> k
    by bv;

/// Strength-reduction rewrite: unsigned remainder modulo `2^k` equals bitwise AND with `(1 << k) - 1`.
#[rule]
pub law rem_pow2_is_and(x: u64, k: u32)
    requires k < 64u32
    ensures x % (1u64 << k) == (x & (1u64 << k).wrapping_sub(1u64))
    by bv;

/// Algebraic simplification rule: `x.wrapping_add(0) == x`.
#[rule]
#[simp]
pub law wrapping_add_zero_u64(x: u64)
    ensures x.wrapping_add(0u64) == x
    by bv;

/// Algebraic simplification rule: `x.wrapping_sub(0) == x`.
#[rule]
#[simp]
pub law wrapping_sub_zero_u64(x: u64)
    ensures x.wrapping_sub(0u64) == x
    by bv;

/// Algebraic simplification rule: `x.wrapping_sub(x) == 0`.
#[rule]
#[simp]
pub law wrapping_sub_self_u64(x: u64)
    ensures x.wrapping_sub(x) == 0u64
    by bv;

/// Algebraic simplification rule: `x.wrapping_mul(1) == x`.
#[rule]
#[simp]
pub law wrapping_mul_one_u64(x: u64)
    ensures x.wrapping_mul(1u64) == x
    by bv;

/// Algebraic simplification rule: `x.wrapping_mul(0) == 0`.
#[rule]
#[simp]
pub law wrapping_mul_zero_u64(x: u64)
    ensures x.wrapping_mul(0u64) == 0u64
    by bv;

/// Algebraic simplification rule: shifting left by `0` is the identity.
#[rule]
#[simp]
pub law shl_zero_u64(x: u64)
    ensures (x << 0u32) == x
    by bv;

/// Algebraic simplification rule: shifting right by `0` is the identity.
#[rule]
#[simp]
pub law shr_zero_u64(x: u64)
    ensures (x >> 0u32) == x
    by bv;

// ---- Int-bridge and bit-operation laws --------------------------------------------------------------

/// When `a + b <= u64::MAX`, wrapping addition agrees with exact `Int` addition.
pub law u64_wrapping_add_exact(a: u64, b: u64)
    requires a + b <= u64::MAX
    ensures (a.wrapping_add(b) as Int) == a + b
    by bv;

/// When `a >= b`, wrapping subtraction agrees with exact `Int` subtraction.
pub law u64_wrapping_sub_exact(a: u64, b: u64)
    requires a >= b
    ensures (a.wrapping_sub(b) as Int) == a - b
    by bv;

/// When `a * b <= u64::MAX`, wrapping multiplication agrees with exact `Int` multiplication.
pub law u64_wrapping_mul_exact(a: u64, b: u64)
    requires a * b <= u64::MAX
    ensures (a.wrapping_mul(b) as Int) == a * b
    by bv;

/// `u64` wrapping addition is commutative.
pub law u64_wrapping_add_comm(a: u64, b: u64)
    ensures a.wrapping_add(b) == b.wrapping_add(a)
    by bv;

/// `u64` wrapping addition is associative.
pub law u64_wrapping_add_assoc(a: u64, b: u64, c: u64)
    ensures a.wrapping_add(b).wrapping_add(c) == a.wrapping_add(b.wrapping_add(c))
    by bv;

/// `u64` wrapping multiplication is commutative.
pub law u64_wrapping_mul_comm(a: u64, b: u64)
    ensures a.wrapping_mul(b) == b.wrapping_mul(a)
    by bv;

/// `u64` wrapping multiplication is associative.
pub law u64_wrapping_mul_assoc(a: u64, b: u64, c: u64)
    ensures a.wrapping_mul(b).wrapping_mul(c) == a.wrapping_mul(b.wrapping_mul(c))
    by bv;

/// Same-width sign cast roundtrip `u64 -> i64 -> u64`.
#[simp]
pub law u64_cast_signed_roundtrip(x: u64)
    ensures x.cast_signed().cast_unsigned() == x
    by bv;

/// Same-width sign cast roundtrip `i64 -> u64 -> i64`.
#[simp]
pub law i64_cast_unsigned_roundtrip(x: i64)
    ensures x.cast_unsigned().cast_signed() == x
    by bv;

/// Same-width sign cast roundtrip `u32 -> i32 -> u32`.
#[simp]
pub law u32_cast_signed_roundtrip(x: u32)
    ensures x.cast_signed().cast_unsigned() == x
    by bv;

/// Same-width sign cast roundtrip `i32 -> u32 -> i32`.
#[simp]
pub law i32_cast_unsigned_roundtrip(x: i32)
    ensures x.cast_unsigned().cast_signed() == x
    by bv;

/// Same-width sign cast roundtrip `usize -> isize -> usize`.
#[simp]
pub law usize_cast_signed_roundtrip(x: usize)
    ensures x.cast_signed().cast_unsigned() == x
    by bv;

/// Same-width sign cast roundtrip `isize -> usize -> isize`.
#[simp]
pub law isize_cast_unsigned_roundtrip(x: isize)
    ensures x.cast_unsigned().cast_signed() == x
    by bv;

/// Narrowing a widened `u8` back into `u8` is the identity.
#[simp]
pub law u8_widen_narrow_roundtrip(x: u8)
    ensures u8::narrow(x as u64) == x
    by bv;

/// Narrowing a widened `u32` back into `u32` is the identity.
#[simp]
pub law u32_widen_narrow_roundtrip(x: u32)
    ensures u32::narrow(x as u64) == x
    by bv;

/// `is_power_of_two` on `u64` characterizes exact powers `1u64 << k` (`k < 64`).
pub law u64_is_power_of_two_iff_shl(x: u64)
    ensures x.is_power_of_two() <==> exists k: u32 { k < 64u32 && x == 1u64 << k }
    by bv([u64::is_power_of_two]);

/// Exact `Int` range characterized by `x.ilog2()` on positive `u64`.
pub law u64_ilog2_bounds(x: u64)
    requires x > 0u64
    ensures (2 as Int).pow(x.ilog2() as Nat) <= (x as Int)
        && (x as Int) < (2 as Int).pow((x.ilog2() as Nat) + 1)
    by crush([u64::ilog2::ensures(x), ilog2_nat]);

/// `0u64` has `64` leading zeros.
#[simp]
pub law u64_leading_zeros_zero()
    ensures 0u64.leading_zeros() == 64u32
    by crush([u64::leading_zeros::ensures(0u64), leading_zeros_nat]);

/// Rotating a `u64` left by `n` and then right by `n` recovers the original value.
#[simp]
pub law u64_rotate_roundtrip(x: u64, n: u32)
    ensures x.rotate_left(n).rotate_right(n) == x
    by crush([u64::rotate_left::ensures, u64::rotate_right::ensures, rotl_nat, rotr_nat]);

/// Bit-reversal on `u64` is an involution (`rbit64(rbit64(x)) == x`).
#[simp]
pub law u64_reverse_bits_involutive(x: u64)
    ensures x.reverse_bits().reverse_bits() == x
    by crush([u64::reverse_bits::ensures, reverse_bits_nat]);

/// `clz64(x)` agrees with `x.leading_zeros() as u64`.
#[simp]
pub law clz64_eq_leading_zeros(x: u64)
    ensures clz64(x) == (x.leading_zeros() as u64)
    by simp([clz64::ensures(x), clz64_def]);

/// `rbit64` is an involution.
#[simp]
pub law rbit64_involutive(x: u64)
    ensures rbit64(rbit64(x)) == x
    by crush([rbit64::ensures, rbit64_def, u64_reverse_bits_involutive]);

/// Signed Euclidean division and remainder reconstruct the dividend on `i64`.
pub law i64_div_euclid_add_rem_euclid(a: i64, b: i64)
    requires b != 0i64 && !(a == i64::MIN && b == -1i64)
    ensures (a.div_euclid(b) as Int) * (b as Int) + (a.rem_euclid(b) as Int) == (a as Int)
    by crush([i64::div_euclid::ensures(a, b), i64::rem_euclid::ensures(a, b), Int::ediv_add_emod(a as Int, b as Int)]);

/// Alignment round-up on `usize` is idempotent on already-aligned inputs.
#[simp]
pub law usize_align_up_aligned(x: usize, align: usize)
    requires align.is_power_of_two() && x % align == 0usize
    ensures x.align_up(align) == x
    by crush([usize::align_up::ensures(x, align), align_up_nat]);
