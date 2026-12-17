//! Exact `Int`/`Nat` arithmetic, `fits::<T>`, bit-shift bounds, and word-to-`Int` order bridges (`std/spec/arith.tl`).
//!
//! Provides:
//! - `IntBounds` and `fits::<T>(x: Int) -> bool` for all ten machine integer types (`u8..isize`);
//! - truncating (`/` `%`, `Int.tdiv`/`Int.tmod`) vs Euclidean (`div_euclid`/`rem_euclid`,
//!   `Int.ediv`/`Int.emod`) division and remainder laws;
//! - `Nat::pow` and `Int::pow` exponentiation laws and `Int` ring/sign lemmas;
//! - machine bit-shift and bitwise-mask exact bounds;
//! - machine-word `< <= > >=` and `==` to `Int` order bridge laws for all ten fixed-width integer
//!   types.

use lang::ghost_num::{Int, Nat};
use lang::int::{i8, i16, i32, i64, isize, u8, u16, u32, u64, usize};
use tactics_api::attrs::{elim, simp};

// ---- IntBounds and fits::<T>(x: Int) ----------------------------------------------------------------

/// Ghost range metadata for a fixed-width machine integer type (`u8..u64`, `usize`, `i8..i64`, `isize`).
pub ghost trait IntBounds {
    /// Inclusive lower bound of `Self` as an exact `Int`.
    open(pub) fn min_int() -> Int;
    /// Inclusive upper bound of `Self` as an exact `Int`.
    open(pub) fn max_int() -> Int;
    /// Bit width of `Self` (`8`, `16`, `32`, or `64`).
    open(pub) fn bit_width() -> Nat;
    /// Whether `Self` is signed two's-complement (`true`) or unsigned (`false`).
    open(pub) fn is_signed() -> bool;
    /// Exact mathematical integer value of `self`.
    open(pub) fn as_int(self) -> Int;
    /// Every value of `Self` lies within `[Self::min_int(), Self::max_int()]`.
    law bounds_valid(x: Self)
        ensures Self::min_int() <= x.as_int() && x.as_int() <= Self::max_int();
}

impl IntBounds for u8 {
    open(pub) fn min_int() -> Int { 0 }
    open(pub) fn max_int() -> Int { u8::MAX as Int }
    open(pub) fn bit_width() -> Nat { 8 }
    open(pub) fn is_signed() -> bool { false }
    open(pub) fn as_int(self) -> Int { self as Int }
    law bounds_valid(x) by crush([Self::min_int, Self::max_int, Self::as_int]);
}

impl IntBounds for u16 {
    open(pub) fn min_int() -> Int { 0 }
    open(pub) fn max_int() -> Int { u16::MAX as Int }
    open(pub) fn bit_width() -> Nat { 16 }
    open(pub) fn is_signed() -> bool { false }
    open(pub) fn as_int(self) -> Int { self as Int }
    law bounds_valid(x) by crush([Self::min_int, Self::max_int, Self::as_int]);
}

impl IntBounds for u32 {
    open(pub) fn min_int() -> Int { 0 }
    open(pub) fn max_int() -> Int { u32::MAX as Int }
    open(pub) fn bit_width() -> Nat { 32 }
    open(pub) fn is_signed() -> bool { false }
    open(pub) fn as_int(self) -> Int { self as Int }
    law bounds_valid(x) by crush([Self::min_int, Self::max_int, Self::as_int]);
}

impl IntBounds for u64 {
    open(pub) fn min_int() -> Int { 0 }
    open(pub) fn max_int() -> Int { u64::MAX as Int }
    open(pub) fn bit_width() -> Nat { 64 }
    open(pub) fn is_signed() -> bool { false }
    open(pub) fn as_int(self) -> Int { self as Int }
    law bounds_valid(x) by crush([Self::min_int, Self::max_int, Self::as_int]);
}

impl IntBounds for usize {
    open(pub) fn min_int() -> Int { 0 }
    open(pub) fn max_int() -> Int { usize::MAX as Int }
    open(pub) fn bit_width() -> Nat { 64 }
    open(pub) fn is_signed() -> bool { false }
    open(pub) fn as_int(self) -> Int { self as Int }
    law bounds_valid(x) by crush([Self::min_int, Self::max_int, Self::as_int]);
}

impl IntBounds for i8 {
    open(pub) fn min_int() -> Int { i8::MIN as Int }
    open(pub) fn max_int() -> Int { i8::MAX as Int }
    open(pub) fn bit_width() -> Nat { 8 }
    open(pub) fn is_signed() -> bool { true }
    open(pub) fn as_int(self) -> Int { self as Int }
    law bounds_valid(x) by crush([Self::min_int, Self::max_int, Self::as_int]);
}

impl IntBounds for i16 {
    open(pub) fn min_int() -> Int { i16::MIN as Int }
    open(pub) fn max_int() -> Int { i16::MAX as Int }
    open(pub) fn bit_width() -> Nat { 16 }
    open(pub) fn is_signed() -> bool { true }
    open(pub) fn as_int(self) -> Int { self as Int }
    law bounds_valid(x) by crush([Self::min_int, Self::max_int, Self::as_int]);
}

impl IntBounds for i32 {
    open(pub) fn min_int() -> Int { i32::MIN as Int }
    open(pub) fn max_int() -> Int { i32::MAX as Int }
    open(pub) fn bit_width() -> Nat { 32 }
    open(pub) fn is_signed() -> bool { true }
    open(pub) fn as_int(self) -> Int { self as Int }
    law bounds_valid(x) by crush([Self::min_int, Self::max_int, Self::as_int]);
}

impl IntBounds for i64 {
    open(pub) fn min_int() -> Int { i64::MIN as Int }
    open(pub) fn max_int() -> Int { i64::MAX as Int }
    open(pub) fn bit_width() -> Nat { 64 }
    open(pub) fn is_signed() -> bool { true }
    open(pub) fn as_int(self) -> Int { self as Int }
    law bounds_valid(x) by crush([Self::min_int, Self::max_int, Self::as_int]);
}

impl IntBounds for isize {
    open(pub) fn min_int() -> Int { isize::MIN as Int }
    open(pub) fn max_int() -> Int { isize::MAX as Int }
    open(pub) fn bit_width() -> Nat { 64 }
    open(pub) fn is_signed() -> bool { true }
    open(pub) fn as_int(self) -> Int { self as Int }
    law bounds_valid(x) by crush([Self::min_int, Self::max_int, Self::as_int]);
}

/// Decidable range predicate: exact integer `x` fits inside machine integer type `T`.
pub open(pub) ghost fn fits<T: IntBounds>(x: Int) -> bool {
    T::min_int() <= x && x <= T::max_int()
}

/// Every value of machine type `T` fits in `T`.
#[simp]
pub law fits_self<T: IntBounds>(x: T)
    ensures fits::<T>(x.as_int())
    by crush([fits, T::bounds_valid(x)]);

/// `0` fits in every machine integer type `T`.
#[simp]
pub law fits_zero<T: IntBounds>()
    requires T::min_int() <= 0 && 0 <= T::max_int()
    ensures fits::<T>(0)
    by simp([fits]);

/// Eliminates `fits::<T>(x)` into its lower and upper `Int` bounds.
#[elim]
pub law fits_elim<T: IntBounds>(x: Int)
    requires fits::<T>(x)
    ensures T::min_int() <= x && x <= T::max_int()
    by simp([fits]);

/// Widening fit preservation from `u8` to `u16`.
pub law fits_u8_to_u16(x: Int) requires fits::<u8>(x) ensures fits::<u16>(x) by crush([fits, u8::min_int, u8::max_int, u16::min_int, u16::max_int]);
/// Widening fit preservation from `u16` to `u32`.
pub law fits_u16_to_u32(x: Int) requires fits::<u16>(x) ensures fits::<u32>(x) by crush([fits, u16::min_int, u16::max_int, u32::min_int, u32::max_int]);
/// Widening fit preservation from `u32` to `u64`.
pub law fits_u32_to_u64(x: Int) requires fits::<u32>(x) ensures fits::<u64>(x) by crush([fits, u32::min_int, u32::max_int, u64::min_int, u64::max_int]);
/// Widening fit preservation from `u32` to `usize`.
pub law fits_u32_to_usize(x: Int) requires fits::<u32>(x) ensures fits::<usize>(x) by crush([fits, u32::min_int, u32::max_int, usize::min_int, usize::max_int]);
/// Widening fit preservation from `u8` to `i16`.
pub law fits_u8_to_i16(x: Int) requires fits::<u8>(x) ensures fits::<i16>(x) by crush([fits, u8::min_int, u8::max_int, i16::min_int, i16::max_int]);
/// Widening fit preservation from `i8` to `i16`.
pub law fits_i8_to_i16(x: Int) requires fits::<i8>(x) ensures fits::<i16>(x) by crush([fits, i8::min_int, i8::max_int, i16::min_int, i16::max_int]);
/// Widening fit preservation from `i16` to `i32`.
pub law fits_i16_to_i32(x: Int) requires fits::<i16>(x) ensures fits::<i32>(x) by crush([fits, i16::min_int, i16::max_int, i32::min_int, i32::max_int]);
/// Widening fit preservation from `i32` to `i64`.
pub law fits_i32_to_i64(x: Int) requires fits::<i32>(x) ensures fits::<i64>(x) by crush([fits, i32::min_int, i32::max_int, i64::min_int, i64::max_int]);
/// Widening fit preservation from `i32` to `isize`.
pub law fits_i32_to_isize(x: Int) requires fits::<i32>(x) ensures fits::<isize>(x) by crush([fits, i32::min_int, i32::max_int, isize::min_int, isize::max_int]);

// ---- Truncating (`/` `%`) vs Euclidean (`div_euclid`/`rem_euclid`) over Int and Nat ----------------

/// Truncating division-remainder identity: `(a / b) * b + (a % b) == a`.
pub law tdiv_mul_add_tmod(a: Int, b: Int)
    requires b != 0
    ensures (a / b) * b + (a % b) == a
    by Int::tdiv_add_tmod(a, b);

/// Magnitude bound on truncating remainder: `|a % b| < |b|`.
pub law tmod_abs_lt(a: Int, b: Int)
    requires b != 0
    ensures (a % b).abs() < b.abs()
    by crush([Int::abs, Int::tmod]);

/// Non-negative dividend yields non-negative truncating remainder.
pub law tmod_sign_nonneg(a: Int, b: Int)
    requires a >= 0 && b != 0
    ensures a % b >= 0
    by crush([Int::tmod]);

/// Non-positive dividend yields non-positive truncating remainder.
pub law tmod_sign_nonpos(a: Int, b: Int)
    requires a <= 0 && b != 0
    ensures a % b <= 0
    by crush([Int::tmod]);

/// Negating the dividend negates truncating quotient: `(-a) / b == -(a / b)`.
pub law tdiv_neg_left(a: Int, b: Int)
    requires b != 0
    ensures (-a) / b == -(a / b)
    by crush([Int::tdiv]);

/// Negating the divisor negates truncating quotient: `a / (-b) == -(a / b)`.
pub law tdiv_neg_right(a: Int, b: Int)
    requires b != 0
    ensures a / (-b) == -(a / b)
    by crush([Int::tdiv]);

/// Negating the dividend negates truncating remainder: `(-a) % b == -(a % b)`.
pub law tmod_neg_left(a: Int, b: Int)
    requires b != 0
    ensures (-a) % b == -(a % b)
    by crush([Int::tmod]);

/// Negating the divisor leaves truncating remainder unchanged: `a % (-b) == a % b`.
pub law tmod_neg_right(a: Int, b: Int)
    requires b != 0
    ensures a % (-b) == a % b
    by crush([Int::tmod]);

/// Dividing by `1` is the identity for truncating division.
#[simp]
pub law tdiv_one(a: Int)
    ensures a / 1 == a
    by crush([Int::tdiv]);

/// Truncating remainder modulo `1` is `0`.
#[simp]
pub law tmod_one(a: Int)
    ensures a % 1 == 0
    by crush([Int::tmod]);

/// Zero divided by any non-zero integer is `0`.
#[simp]
pub law zero_tdiv(b: Int)
    requires b != 0
    ensures 0 / b == 0
    by crush([Int::tdiv]);

/// Zero modulo any non-zero integer is `0`.
#[simp]
pub law zero_tmod(b: Int)
    requires b != 0
    ensures 0 % b == 0
    by crush([Int::tmod]);

/// Dividing any non-zero integer by itself yields `1`.
#[simp]
pub law tdiv_self(a: Int)
    requires a != 0
    ensures a / a == 1
    by crush([Int::tdiv]);

/// Any non-zero integer modulo itself is `0`.
#[simp]
pub law tmod_self(a: Int)
    requires a != 0
    ensures a % a == 0
    by crush([Int::tmod]);

/// Euclidean division-remainder identity: `a.div_euclid(b) * b + a.rem_euclid(b) == a`.
pub law ediv_mul_add_emod(a: Int, b: Int)
    requires b != 0
    ensures a.div_euclid(b) * b + a.rem_euclid(b) == a
    by Int::ediv_add_emod(a, b);

/// Euclidean remainder is always non-negative and strictly less than `|b|`.
pub law emod_bounds(a: Int, b: Int)
    requires b != 0
    ensures 0 <= a.rem_euclid(b) && a.rem_euclid(b) < b.abs()
    by crush([Int::rem_euclid]);

/// Dividing by `1` is the identity for Euclidean division.
#[simp]
pub law ediv_one(a: Int)
    ensures a.div_euclid(1) == a
    by crush([Int::div_euclid]);

/// Euclidean remainder modulo `1` is `0`.
#[simp]
pub law emod_one(a: Int)
    ensures a.rem_euclid(1) == 0
    by crush([Int::rem_euclid]);

/// Zero divided (Euclidean) by any non-zero `b` is `0`.
#[simp]
pub law zero_ediv(b: Int)
    requires b != 0
    ensures (0 as Int).div_euclid(b) == 0
    by crush([Int::div_euclid]);

/// Zero Euclidean-modulo any non-zero `b` is `0`.
#[simp]
pub law zero_emod(b: Int)
    requires b != 0
    ensures (0 as Int).rem_euclid(b) == 0
    by crush([Int::rem_euclid]);

/// Adding any multiple of `b` preserves `rem_euclid(b)`.
#[simp]
pub law emod_add_mul_self(a: Int, k: Int, b: Int)
    requires b != 0
    ensures (a + k * b).rem_euclid(b) == a.rem_euclid(b)
    by crush([Int::rem_euclid, Int::ediv_add_emod]);

/// Adding `k * b` shifts `div_euclid(b)` by `k` when `b > 0`.
pub law ediv_add_mul_self(a: Int, k: Int, b: Int)
    requires b > 0
    ensures (a + k * b).div_euclid(b) == a.div_euclid(b) + k
    by crush([Int::div_euclid, Int::ediv_add_emod]);

/// `rem_euclid` is idempotent.
#[simp]
pub law emod_idem(a: Int, b: Int)
    requires b != 0
    ensures a.rem_euclid(b).rem_euclid(b) == a.rem_euclid(b)
    by crush([Int::rem_euclid, emod_bounds]);

/// Modular addition congruence for `rem_euclid`.
pub law emod_add_emod(a: Int, c: Int, b: Int)
    requires b > 0
    ensures (a.rem_euclid(b) + c).rem_euclid(b) == (a + c).rem_euclid(b)
    by crush([Int::ediv_add_emod, emod_add_mul_self]);

/// On non-negative dividends, truncating `/` agrees with Euclidean `div_euclid`.
pub law tdiv_eq_ediv_nonneg(a: Int, b: Int)
    requires a >= 0 && b != 0
    ensures a / b == a.div_euclid(b)
    by crush([tdiv_mul_add_tmod, ediv_mul_add_emod, tmod_sign_nonneg, tmod_abs_lt, emod_bounds]);

/// On non-negative dividends, truncating `%` agrees with Euclidean `rem_euclid`.
pub law tmod_eq_emod_nonneg(a: Int, b: Int)
    requires a >= 0 && b != 0
    ensures a % b == a.rem_euclid(b)
    by crush([tdiv_mul_add_tmod, ediv_mul_add_emod, tdiv_eq_ediv_nonneg]);

/// When `b` divides `a` exactly (`a % b == 0`), truncating and Euclidean division coincide.
pub law tdiv_eq_ediv_of_dvd(a: Int, b: Int)
    requires b != 0 && a % b == 0
    ensures a / b == a.div_euclid(b) && a.rem_euclid(b) == 0
    by crush([tdiv_mul_add_tmod, ediv_mul_add_emod, emod_bounds]);

/// Negative dividend with positive divisor and non-zero remainder: Euclidean quotient is one smaller.
pub law tdiv_vs_ediv_neg_pos(a: Int, b: Int)
    requires a < 0 && b > 0 && a % b != 0
    ensures a.div_euclid(b) == a / b - 1 && a.rem_euclid(b) == a % b + b
    by crush([tdiv_mul_add_tmod, ediv_mul_add_emod, tmod_sign_nonpos, tmod_abs_lt, emod_bounds]);

/// Negative dividend with negative divisor and non-zero remainder: Euclidean quotient is one larger.
pub law tdiv_vs_ediv_neg_neg(a: Int, b: Int)
    requires a < 0 && b < 0 && a % b != 0
    ensures a.div_euclid(b) == a / b + 1 && a.rem_euclid(b) == a % b - b
    by crush([tdiv_mul_add_tmod, ediv_mul_add_emod, tmod_sign_nonpos, tmod_abs_lt, emod_bounds]);

/// `Nat` division-remainder identity (`Nat.div_add_mod`, under `b > 0` for `/` and `%` well-formedness).
pub law nat_div_add_mod(a: Nat, b: Nat)
    requires b > 0
    ensures b * (a / b) + a % b == a
    by crush;

/// `Nat` remainder is strictly below a positive divisor (`Nat.mod_lt`).
#[kernel("Nat.mod_lt")]
pub law nat_mod_lt(a: Nat, b: Nat)
    requires b > 0
    ensures a % b < b;

/// `Nat` quotient never exceeds the dividend (`Nat.div_le_self`, under `b > 0` for `/` well-formedness).
pub law nat_div_le_self(a: Nat, b: Nat)
    requires b > 0
    ensures a / b <= a
    by crush;

/// Monotonicity of `Nat` division in the dividend (`Nat.div_le_div_right`).
pub law nat_div_mono(a: Nat, c: Nat, b: Nat)
    requires a <= c && b > 0
    ensures a / b <= c / b
    by crush([nat_div_add_mod, nat_mod_lt]);

/// `Nat` exact multiple cancellation `(a * b) / b == a`.
pub law nat_mul_div_cancel(a: Nat, b: Nat)
    requires b > 0
    ensures (a * b) / b == a
    by crush([nat_div_add_mod, nat_mod_lt]);

/// `Nat` multiple has zero remainder `(a * b) % b == 0`.
#[simp]
pub law nat_mul_mod_right(a: Nat, b: Nat)
    requires b > 0
    ensures (a * b) % b == 0
    by crush([nat_div_add_mod, nat_mul_div_cancel]);

/// `Nat` modular addition congruence `((a % b) + c) % b == (a + c) % b`.
pub law nat_mod_add_mod(a: Nat, c: Nat, b: Nat)
    requires b > 0
    ensures ((a % b) + c) % b == (a + c) % b
    by crush([nat_div_add_mod, nat_mod_lt]);

// ---- Exponentiation (`Nat::pow` and `Int::pow`) and ring/sign helpers -------------------------------

/// `a.pow(0) == 1` on `Nat` (`Nat.pow_zero`).
#[simp]
#[kernel("Nat.pow_zero")]
pub law nat_pow_zero(a: Nat)
    ensures a.pow(0) == 1;

/// `a.pow(1) == a` on `Nat`.
#[simp]
pub law nat_pow_one(a: Nat)
    ensures a.pow(1) == a
    by crush([Nat::pow_zero, Nat::pow_succ]);

/// `a.pow(n + 1) == a.pow(n) * a` on `Nat` (`Nat.pow_succ`).
#[kernel("Nat.pow_succ")]
pub law nat_pow_succ(a: Nat, n: Nat)
    ensures a.pow(n + 1) == a.pow(n) * a;

/// Additive exponent law on `Nat` (`Nat.pow_add`).
#[kernel("Nat.pow_add")]
pub law nat_pow_add(a: Nat, m: Nat, n: Nat)
    ensures a.pow(m + n) == a.pow(m) * a.pow(n);

/// Multiplicative exponent law on `Nat` (`Nat.pow_mul`).
#[kernel("Nat.pow_mul")]
pub law nat_pow_mul(a: Nat, m: Nat, n: Nat)
    ensures a.pow(m * n) == a.pow(m).pow(n);

/// Product-base exponent law on `Nat` (`Nat.mul_pow`).
#[kernel("Nat.mul_pow")]
pub law nat_mul_pow(a: Nat, b: Nat, n: Nat)
    ensures (a * b).pow(n) == a.pow(n) * b.pow(n);

/// Positive base gives positive power on `Nat`.
pub law nat_pow_pos(a: Nat, n: Nat)
    requires a > 0
    ensures a.pow(n) > 0
    decreases n
{
    if n == 0 {
        by simp([nat_pow_zero])
    } else {
        nat_pow_pos(a, n - 1);
        by crush([nat_pow_succ])
    }
}

/// Every power of two is strictly positive (`2^n > 0`).
#[simp]
pub law pow2_pos(n: Nat)
    ensures (2 as Nat).pow(n) > 0
    by nat_pow_pos(2, n);

/// Strict monotonicity of powers of two (`m < n ==> 2^m < 2^n`).
pub law pow2_strict_mono(m: Nat, n: Nat)
    requires m < n
    ensures (2 as Nat).pow(m) < (2 as Nat).pow(n)
    decreases n - m
{
    if n == m + 1 {
        pow2_pos(m);
        by crush([nat_pow_succ])
    } else {
        pow2_strict_mono(m, n - 1);
        pow2_pos(n - 1);
        by crush([nat_pow_succ])
    }
}

/// Non-strict monotonicity of powers of two (`m <= n ==> 2^m <= 2^n`).
pub law pow2_mono(m: Nat, n: Nat)
    requires m <= n
    ensures (2 as Nat).pow(m) <= (2 as Nat).pow(n)
{
    if m == n {
        by crush
    } else {
        pow2_strict_mono(m, n);
        by lia
    }
}

/// `2^n >= n + 1` for every natural `n`.
pub law pow2_ge_succ(n: Nat)
    ensures (2 as Nat).pow(n) >= n + 1
    decreases n
{
    if n == 0 {
        by simp([nat_pow_zero])
    } else {
        pow2_ge_succ(n - 1);
        by crush([nat_pow_succ])
    }
}

/// `a.pow(0) == 1` on `Int`.
#[simp]
pub law int_pow_zero(a: Int)
    ensures a.pow(0) == 1
    by crush([Int::pow]);

/// `a.pow(1) == a` on `Int`.
#[simp]
pub law int_pow_one(a: Int)
    ensures a.pow(1) == a
    by crush([Int::pow]);

/// `a.pow(n + 1) == a.pow(n) * a` on `Int`.
pub law int_pow_succ(a: Int, n: Nat)
    ensures a.pow(n + 1) == a.pow(n) * a
    by crush([Int::pow]);

/// Additive exponent law on `Int`: `a.pow(m + n) == a.pow(m) * a.pow(n)`.
pub law int_pow_add(a: Int, m: Nat, n: Nat)
    ensures a.pow(m + n) == a.pow(m) * a.pow(n)
    decreases n
{
    if n == 0 {
        by crush([int_pow_zero])
    } else {
        int_pow_add(a, m, n - 1);
        by crush([int_pow_succ, Int::mul_assoc])
    }
}

/// Non-negative base gives non-negative `Int` power.
pub law int_pow_nonneg(a: Int, n: Nat)
    requires a >= 0
    ensures a.pow(n) >= 0
    decreases n
{
    if n == 0 {
        by simp([int_pow_zero])
    } else {
        int_pow_nonneg(a, n - 1);
        by crush([int_pow_succ, int_mul_nonneg])
    }
}

/// Positive base gives positive `Int` power.
pub law int_pow_pos(a: Int, n: Nat)
    requires a > 0
    ensures a.pow(n) > 0
    decreases n
{
    if n == 0 {
        by simp([int_pow_zero])
    } else {
        int_pow_pos(a, n - 1);
        by crush([int_pow_succ, int_mul_pos])
    }
}

/// Right distributivity of `Int` multiplication over addition (`(a + b) * c == a * c + b * c`).
pub law int_add_mul(a: Int, b: Int, c: Int)
    ensures (a + b) * c == a * c + b * c
    by crush([Int::mul_comm, Int::mul_add]);

/// Product of two positive integers is positive.
pub law int_mul_pos(a: Int, b: Int)
    requires a > 0 && b > 0
    ensures a * b > 0
    by crush;

/// Product of two non-negative integers is non-negative.
pub law int_mul_nonneg(a: Int, b: Int)
    requires a >= 0 && b >= 0
    ensures a * b >= 0
    by crush;

/// Product of a non-negative integer and a non-positive integer is non-positive.
pub law int_mul_nonpos_of_nonneg_of_nonpos(a: Int, b: Int)
    requires a >= 0 && b <= 0
    ensures a * b <= 0
    by crush;

// ---- Bit-shift bounds and bitwise masking laws ------------------------------------------------------

/// Exact modular value of `u64` left shift: `((x << k) as Int) == (x * 2^k).rem_euclid(2^64)`.
pub law u64_shl_as_int(x: u64, k: u32)
    requires k < u64::BITS
    ensures ((x << k) as Int) == (x * (2 as Int).pow(k as Nat)).rem_euclid((2 as Int).pow(64))
    by bv;

/// Overflow-free `u64` left shift equals exact multiplication by `2^k`.
pub law u64_shl_exact(x: u64, k: u32)
    requires k < u64::BITS && x * (2 as Int).pow(k as Nat) <= (u64::MAX as Int)
    ensures ((x << k) as Int) == x * (2 as Int).pow(k as Nat)
    by crush([u64_shl_as_int, emod_bounds]);

/// `1u64 << k` equals exact `2^k` for every valid shift `k < 64`.
#[simp]
pub law u64_shl_one(k: u32)
    requires k < u64::BITS
    ensures ((1u64 << k) as Int) == (2 as Int).pow(k as Nat)
    by crush([u64_shl_exact, pow2_strict_mono(k as Nat, 64)]);

/// Exact value of logical `u64` right shift: `((x >> k) as Int) == (x as Int) / 2^k`.
pub law u64_shr_as_int(x: u64, k: u32)
    requires k < u64::BITS
    ensures ((x >> k) as Int) == (x as Int) / (2 as Int).pow(k as Nat)
    by bv;

/// Logical right shift never increases a `u64`.
#[simp]
pub law u64_shr_le(x: u64, k: u32)
    requires k < u64::BITS
    ensures (x >> k) <= x
    by bv;

/// Strict upper bound on `u64` right shift: `(x >> k) < 2^(64 - k)`.
pub law u64_shr_bound(x: u64, k: u32)
    requires k < u64::BITS
    ensures ((x >> k) as Int) < (2 as Int).pow((u64::BITS - k) as Nat)
    by crush([u64_shr_as_int, u32_lt_iff_int, nat_pow_add(2, k as Nat, (u64::BITS - k) as Nat), u64_bounds(x)]);

/// Bitwise AND on `u64` is bounded above by its left operand.
#[simp]
pub law u64_bitand_le_left(x: u64, y: u64)
    ensures (x & y) <= x
    by bv;

/// Bitwise AND on `u64` is bounded above by its right operand.
#[simp]
pub law u64_bitand_le_right(x: u64, y: u64)
    ensures (x & y) <= y
    by bv;

/// Masking a `u64` by `(1 << k) - 1` computes exact remainder modulo `2^k`.
pub law u64_bitand_mask_is_mod(x: u64, k: u32)
    requires k < u64::BITS
    ensures ((x & (1u64 << k).wrapping_sub(1u64)) as Int) == (x as Int) % (2 as Int).pow(k as Nat)
    by bv;

/// Exact modular value of `u32` left shift.
pub law u32_shl_as_int(x: u32, k: u32)
    requires k < u32::BITS
    ensures ((x << k) as Int) == (x * (2 as Int).pow(k as Nat)).rem_euclid((2 as Int).pow(32))
    by bv;

/// Exact value of logical `u32` right shift.
pub law u32_shr_as_int(x: u32, k: u32)
    requires k < u32::BITS
    ensures ((x >> k) as Int) == (x as Int) / (2 as Int).pow(k as Nat)
    by bv;

/// Strict upper bound on `u32` right shift: `(x >> k) < 2^(32 - k)`.
pub law u32_shr_bound(x: u32, k: u32)
    requires k < u32::BITS
    ensures ((x >> k) as Int) < (2 as Int).pow((u32::BITS - k) as Nat)
    by crush([u32_shr_as_int, u32_lt_iff_int, nat_pow_add(2, k as Nat, (u32::BITS - k) as Nat), u32_bounds(x)]);

/// Exact modular value of `usize` left shift.
pub law usize_shl_as_int(x: usize, k: u32)
    requires k < usize::BITS
    ensures ((x << k) as Int) == (x * (2 as Int).pow(k as Nat)).rem_euclid((2 as Int).pow(64))
    by bv;

/// Exact value of logical `usize` right shift.
pub law usize_shr_as_int(x: usize, k: u32)
    requires k < usize::BITS
    ensures ((x >> k) as Int) == (x as Int) / (2 as Int).pow(k as Nat)
    by bv;

/// Strict upper bound on `usize` right shift: `(x >> k) < 2^(64 - k)`.
pub law usize_shr_bound(x: usize, k: u32)
    requires k < usize::BITS
    ensures ((x >> k) as Int) < (2 as Int).pow((usize::BITS - k) as Nat)
    by crush([usize_shr_as_int, u32_lt_iff_int, nat_pow_add(2, k as Nat, (usize::BITS - k) as Nat), usize_bounds(x)]);

/// Bitwise AND on `usize` is bounded above by its right operand.
#[simp]
pub law usize_bitand_le_right(x: usize, y: usize)
    ensures (x & y) <= y
    by bv;

/// Exact value of arithmetic `i64` right shift: Euclidean floor division by `2^k`.
pub law i64_shr_as_int(x: i64, k: u32)
    requires k < i64::BITS
    ensures ((x >> k) as Int) == (x as Int).div_euclid((2 as Int).pow(k as Nat))
    by bv;

/// Exact value of arithmetic `i32` right shift: Euclidean floor division by `2^k`.
pub law i32_shr_as_int(x: i32, k: u32)
    requires k < i32::BITS
    ensures ((x >> k) as Int) == (x as Int).div_euclid((2 as Int).pow(k as Nat))
    by bv;

// ---- Machine-word bounds and `< <= > >=` to `Int` order bridge laws ---------------------------------

/// Exact range bounds for `u8`.
#[simp]
pub law u8_bounds(x: u8) ensures 0 <= (x as Int) && (x as Int) <= (u8::MAX as Int) by simp([u8::bounds_valid(x), u8::min_int, u8::max_int, u8::as_int]);
/// `u8` `<` agrees with exact `Int` `<`.
#[simp]
pub law u8_lt_iff_int(a: u8, b: u8) ensures (a < b) <==> ((a as Int) < (b as Int)) by bv;
/// `u8` `<=` agrees with exact `Int` `<=`.
#[simp]
pub law u8_le_iff_int(a: u8, b: u8) ensures (a <= b) <==> ((a as Int) <= (b as Int)) by bv;
/// `u8` `>` agrees with exact `Int` `>`.
#[simp]
pub law u8_gt_iff_int(a: u8, b: u8) ensures (a > b) <==> ((a as Int) > (b as Int)) by bv;
/// `u8` `>=` agrees with exact `Int` `>=`.
#[simp]
pub law u8_ge_iff_int(a: u8, b: u8) ensures (a >= b) <==> ((a as Int) >= (b as Int)) by bv;
/// Injectivity of `u8 as Int`.
#[simp]
pub law u8_eq_iff_int(a: u8, b: u8) ensures (a == b) <==> ((a as Int) == (b as Int)) by bv;

/// Exact range bounds for `u16`.
#[simp]
pub law u16_bounds(x: u16) ensures 0 <= (x as Int) && (x as Int) <= (u16::MAX as Int) by simp([u16::bounds_valid(x), u16::min_int, u16::max_int, u16::as_int]);
/// `u16` `<` agrees with exact `Int` `<`.
#[simp]
pub law u16_lt_iff_int(a: u16, b: u16) ensures (a < b) <==> ((a as Int) < (b as Int)) by bv;
/// `u16` `<=` agrees with exact `Int` `<=`.
#[simp]
pub law u16_le_iff_int(a: u16, b: u16) ensures (a <= b) <==> ((a as Int) <= (b as Int)) by bv;
/// `u16` `>` agrees with exact `Int` `>`.
#[simp]
pub law u16_gt_iff_int(a: u16, b: u16) ensures (a > b) <==> ((a as Int) > (b as Int)) by bv;
/// `u16` `>=` agrees with exact `Int` `>=`.
#[simp]
pub law u16_ge_iff_int(a: u16, b: u16) ensures (a >= b) <==> ((a as Int) >= (b as Int)) by bv;
/// Injectivity of `u16 as Int`.
#[simp]
pub law u16_eq_iff_int(a: u16, b: u16) ensures (a == b) <==> ((a as Int) == (b as Int)) by bv;

/// Exact range bounds for `u32`.
#[simp]
pub law u32_bounds(x: u32) ensures 0 <= (x as Int) && (x as Int) <= (u32::MAX as Int) by simp([u32::bounds_valid(x), u32::min_int, u32::max_int, u32::as_int]);
/// `u32` `<` agrees with exact `Int` `<`.
#[simp]
pub law u32_lt_iff_int(a: u32, b: u32) ensures (a < b) <==> ((a as Int) < (b as Int)) by bv;
/// `u32` `<=` agrees with exact `Int` `<=`.
#[simp]
pub law u32_le_iff_int(a: u32, b: u32) ensures (a <= b) <==> ((a as Int) <= (b as Int)) by bv;
/// `u32` `>` agrees with exact `Int` `>`.
#[simp]
pub law u32_gt_iff_int(a: u32, b: u32) ensures (a > b) <==> ((a as Int) > (b as Int)) by bv;
/// `u32` `>=` agrees with exact `Int` `>=`.
#[simp]
pub law u32_ge_iff_int(a: u32, b: u32) ensures (a >= b) <==> ((a as Int) >= (b as Int)) by bv;
/// Injectivity of `u32 as Int`.
#[simp]
pub law u32_eq_iff_int(a: u32, b: u32) ensures (a == b) <==> ((a as Int) == (b as Int)) by bv;

/// Exact range bounds for `u64`.
#[simp]
pub law u64_bounds(x: u64) ensures 0 <= (x as Int) && (x as Int) <= (u64::MAX as Int) by simp([u64::bounds_valid(x), u64::min_int, u64::max_int, u64::as_int]);
/// `u64` `<` agrees with exact `Int` `<`.
#[simp]
pub law u64_lt_iff_int(a: u64, b: u64) ensures (a < b) <==> ((a as Int) < (b as Int)) by bv;
/// `u64` `<=` agrees with exact `Int` `<=`.
#[simp]
pub law u64_le_iff_int(a: u64, b: u64) ensures (a <= b) <==> ((a as Int) <= (b as Int)) by bv;
/// `u64` `>` agrees with exact `Int` `>`.
#[simp]
pub law u64_gt_iff_int(a: u64, b: u64) ensures (a > b) <==> ((a as Int) > (b as Int)) by bv;
/// `u64` `>=` agrees with exact `Int` `>=`.
#[simp]
pub law u64_ge_iff_int(a: u64, b: u64) ensures (a >= b) <==> ((a as Int) >= (b as Int)) by bv;
/// Injectivity of `u64 as Int`.
#[simp]
pub law u64_eq_iff_int(a: u64, b: u64) ensures (a == b) <==> ((a as Int) == (b as Int)) by bv;

/// Exact range bounds for `usize`.
#[simp]
pub law usize_bounds(x: usize) ensures 0 <= (x as Int) && (x as Int) <= (usize::MAX as Int) by simp([usize::bounds_valid(x), usize::min_int, usize::max_int, usize::as_int]);
/// `usize` `<` agrees with exact `Int` `<`.
#[simp]
pub law usize_lt_iff_int(a: usize, b: usize) ensures (a < b) <==> ((a as Int) < (b as Int)) by bv;
/// `usize` `<=` agrees with exact `Int` `<=`.
#[simp]
pub law usize_le_iff_int(a: usize, b: usize) ensures (a <= b) <==> ((a as Int) <= (b as Int)) by bv;
/// `usize` `>` agrees with exact `Int` `>`.
#[simp]
pub law usize_gt_iff_int(a: usize, b: usize) ensures (a > b) <==> ((a as Int) > (b as Int)) by bv;
/// `usize` `>=` agrees with exact `Int` `>=`.
#[simp]
pub law usize_ge_iff_int(a: usize, b: usize) ensures (a >= b) <==> ((a as Int) >= (b as Int)) by bv;
/// Injectivity of `usize as Int`.
#[simp]
pub law usize_eq_iff_int(a: usize, b: usize) ensures (a == b) <==> ((a as Int) == (b as Int)) by bv;

/// Exact range bounds for `i8`.
#[simp]
pub law i8_bounds(x: i8) ensures (i8::MIN as Int) <= (x as Int) && (x as Int) <= (i8::MAX as Int) by simp([i8::bounds_valid(x), i8::min_int, i8::max_int, i8::as_int]);
/// `i8` `<` agrees with exact `Int` `<`.
#[simp]
pub law i8_lt_iff_int(a: i8, b: i8) ensures (a < b) <==> ((a as Int) < (b as Int)) by bv;
/// `i8` `<=` agrees with exact `Int` `<=`.
#[simp]
pub law i8_le_iff_int(a: i8, b: i8) ensures (a <= b) <==> ((a as Int) <= (b as Int)) by bv;
/// `i8` `>` agrees with exact `Int` `>`.
#[simp]
pub law i8_gt_iff_int(a: i8, b: i8) ensures (a > b) <==> ((a as Int) > (b as Int)) by bv;
/// `i8` `>=` agrees with exact `Int` `>=`.
#[simp]
pub law i8_ge_iff_int(a: i8, b: i8) ensures (a >= b) <==> ((a as Int) >= (b as Int)) by bv;
/// Injectivity of `i8 as Int`.
#[simp]
pub law i8_eq_iff_int(a: i8, b: i8) ensures (a == b) <==> ((a as Int) == (b as Int)) by bv;

/// Exact range bounds for `i16`.
#[simp]
pub law i16_bounds(x: i16) ensures (i16::MIN as Int) <= (x as Int) && (x as Int) <= (i16::MAX as Int) by simp([i16::bounds_valid(x), i16::min_int, i16::max_int, i16::as_int]);
/// `i16` `<` agrees with exact `Int` `<`.
#[simp]
pub law i16_lt_iff_int(a: i16, b: i16) ensures (a < b) <==> ((a as Int) < (b as Int)) by bv;
/// `i16` `<=` agrees with exact `Int` `<=`.
#[simp]
pub law i16_le_iff_int(a: i16, b: i16) ensures (a <= b) <==> ((a as Int) <= (b as Int)) by bv;
/// `i16` `>` agrees with exact `Int` `>`.
#[simp]
pub law i16_gt_iff_int(a: i16, b: i16) ensures (a > b) <==> ((a as Int) > (b as Int)) by bv;
/// `i16` `>=` agrees with exact `Int` `>=`.
#[simp]
pub law i16_ge_iff_int(a: i16, b: i16) ensures (a >= b) <==> ((a as Int) >= (b as Int)) by bv;
/// Injectivity of `i16 as Int`.
#[simp]
pub law i16_eq_iff_int(a: i16, b: i16) ensures (a == b) <==> ((a as Int) == (b as Int)) by bv;

/// Exact range bounds for `i32`.
#[simp]
pub law i32_bounds(x: i32) ensures (i32::MIN as Int) <= (x as Int) && (x as Int) <= (i32::MAX as Int) by simp([i32::bounds_valid(x), i32::min_int, i32::max_int, i32::as_int]);
/// `i32` `<` agrees with exact `Int` `<`.
#[simp]
pub law i32_lt_iff_int(a: i32, b: i32) ensures (a < b) <==> ((a as Int) < (b as Int)) by bv;
/// `i32` `<=` agrees with exact `Int` `<=`.
#[simp]
pub law i32_le_iff_int(a: i32, b: i32) ensures (a <= b) <==> ((a as Int) <= (b as Int)) by bv;
/// `i32` `>` agrees with exact `Int` `>`.
#[simp]
pub law i32_gt_iff_int(a: i32, b: i32) ensures (a > b) <==> ((a as Int) > (b as Int)) by bv;
/// `i32` `>=` agrees with exact `Int` `>=`.
#[simp]
pub law i32_ge_iff_int(a: i32, b: i32) ensures (a >= b) <==> ((a as Int) >= (b as Int)) by bv;
/// Injectivity of `i32 as Int`.
#[simp]
pub law i32_eq_iff_int(a: i32, b: i32) ensures (a == b) <==> ((a as Int) == (b as Int)) by bv;

/// Exact range bounds for `i64`.
#[simp]
pub law i64_bounds(x: i64) ensures (i64::MIN as Int) <= (x as Int) && (x as Int) <= (i64::MAX as Int) by simp([i64::bounds_valid(x), i64::min_int, i64::max_int, i64::as_int]);
/// `i64` `<` agrees with exact `Int` `<`.
#[simp]
pub law i64_lt_iff_int(a: i64, b: i64) ensures (a < b) <==> ((a as Int) < (b as Int)) by bv;
/// `i64` `<=` agrees with exact `Int` `<=`.
#[simp]
pub law i64_le_iff_int(a: i64, b: i64) ensures (a <= b) <==> ((a as Int) <= (b as Int)) by bv;
/// `i64` `>` agrees with exact `Int` `>`.
#[simp]
pub law i64_gt_iff_int(a: i64, b: i64) ensures (a > b) <==> ((a as Int) > (b as Int)) by bv;
/// `i64` `>=` agrees with exact `Int` `>=`.
#[simp]
pub law i64_ge_iff_int(a: i64, b: i64) ensures (a >= b) <==> ((a as Int) >= (b as Int)) by bv;
/// Injectivity of `i64 as Int`.
#[simp]
pub law i64_eq_iff_int(a: i64, b: i64) ensures (a == b) <==> ((a as Int) == (b as Int)) by bv;

/// Exact range bounds for `isize`.
#[simp]
pub law isize_bounds(x: isize) ensures (isize::MIN as Int) <= (x as Int) && (x as Int) <= (isize::MAX as Int) by simp([isize::bounds_valid(x), isize::min_int, isize::max_int, isize::as_int]);
/// `isize` `<` agrees with exact `Int` `<`.
#[simp]
pub law isize_lt_iff_int(a: isize, b: isize) ensures (a < b) <==> ((a as Int) < (b as Int)) by bv;
/// `isize` `<=` agrees with exact `Int` `<=`.
#[simp]
pub law isize_le_iff_int(a: isize, b: isize) ensures (a <= b) <==> ((a as Int) <= (b as Int)) by bv;
/// `isize` `>` agrees with exact `Int` `>`.
#[simp]
pub law isize_gt_iff_int(a: isize, b: isize) ensures (a > b) <==> ((a as Int) > (b as Int)) by bv;
/// `isize` `>=` agrees with exact `Int` `>=`.
#[simp]
pub law isize_ge_iff_int(a: isize, b: isize) ensures (a >= b) <==> ((a as Int) >= (b as Int)) by bv;
/// Injectivity of `isize as Int`.
#[simp]
pub law isize_eq_iff_int(a: isize, b: isize) ensures (a == b) <==> ((a as Int) == (b as Int)) by bv;

/// Unsigned wrapping addition without overflow agrees with exact `Int` addition (`u32`).
pub law u32_wrapping_add_exact(a: u32, b: u32)
    requires fits::<u32>((a as Int) + (b as Int))
    ensures (a.wrapping_add(b) as Int) == (a as Int) + (b as Int)
    by crush([u32::wrapping_add::ensures(a, b), fits, u32::min_int, u32::max_int, emod_bounds]);

/// Unsigned wrapping subtraction without underflow agrees with exact `Int` subtraction (`u32`).
pub law u32_wrapping_sub_exact(a: u32, b: u32)
    requires b <= a
    ensures (a.wrapping_sub(b) as Int) == (a as Int) - (b as Int)
    by crush([u32::wrapping_sub::ensures(a, b), u32_le_iff_int, u32_bounds, emod_bounds]);

/// Unsigned wrapping addition without overflow agrees with exact `Int` addition (`u64`).
pub law u64_wrapping_add_exact(a: u64, b: u64)
    requires fits::<u64>((a as Int) + (b as Int))
    ensures (a.wrapping_add(b) as Int) == (a as Int) + (b as Int)
    by crush([u64::wrapping_add::ensures(a, b), fits, u64::min_int, u64::max_int, emod_bounds]);

/// Unsigned wrapping subtraction without underflow agrees with exact `Int` subtraction (`u64`).
pub law u64_wrapping_sub_exact(a: u64, b: u64)
    requires b <= a
    ensures (a.wrapping_sub(b) as Int) == (a as Int) - (b as Int)
    by crush([u64::wrapping_sub::ensures(a, b), u64_le_iff_int, u64_bounds, emod_bounds]);

/// Unsigned wrapping addition without overflow agrees with exact `Int` addition (`usize`).
pub law usize_wrapping_add_exact(a: usize, b: usize)
    requires fits::<usize>((a as Int) + (b as Int))
    ensures (a.wrapping_add(b) as Int) == (a as Int) + (b as Int)
    by crush([usize::wrapping_add::ensures(a, b), fits, usize::min_int, usize::max_int, emod_bounds]);

/// Unsigned wrapping subtraction without underflow agrees with exact `Int` subtraction (`usize`).
pub law usize_wrapping_sub_exact(a: usize, b: usize)
    requires b <= a
    ensures (a.wrapping_sub(b) as Int) == (a as Int) - (b as Int)
    by crush([usize::wrapping_sub::ensures(a, b), usize_le_iff_int, usize_bounds, emod_bounds]);

/// Signed wrapping addition without overflow agrees with exact `Int` addition (`i64`).
pub law i64_wrapping_add_exact(a: i64, b: i64)
    requires fits::<i64>((a as Int) + (b as Int))
    ensures (a.wrapping_add(b) as Int) == (a as Int) + (b as Int)
    by crush([i64::wrapping_add::ensures(a, b), fits, i64::min_int, i64::max_int, i64_bounds, emod_bounds]);

/// Signed wrapping subtraction without overflow agrees with exact `Int` subtraction (`i64`).
pub law i64_wrapping_sub_exact(a: i64, b: i64)
    requires fits::<i64>((a as Int) - (b as Int))
    ensures (a.wrapping_sub(b) as Int) == (a as Int) - (b as Int)
    by crush([i64::wrapping_sub::ensures(a, b), fits, i64::min_int, i64::max_int, i64_bounds, emod_bounds]);
