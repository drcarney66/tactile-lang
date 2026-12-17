//! L0_prim: fixed-width machine integers, lossless `as` widening, target-first `narrow`/`truncate`,
//! checked arithmetic, wrapping/bitwise operations, and truncating vs Euclidean division.
#![oracle(pass)]
#![run(42)]

use lang::bool::bool;
use lang::ghost_num::Int;
use lang::int::{i8, i16, i32, i64, u8, u16, u32, u64};
use std::num::div_pow2_is_shr;

/// Overflow-free unsigned midpoint (exact `Int` specification arithmetic).
pub fn midpoint(lo: u64, hi: u64) -> (m: u64)
    requires lo <= hi
    ensures lo <= m && m <= hi
    ensures (m as Int) == ((lo as Int) + (hi as Int)) / 2
{
    lo + (hi - lo) / 2u64
}

/// Lossless `as` widening across unsigned, signed, and `bool` widths, paired with target-first
/// checked narrowing `u8::narrow` and explicit low-bit `u8::truncate`.
pub fn widen_and_narrow(a: u8, b: u8, flag: bool) -> (out: u8)
    requires (a as u16) + (b as u16) <= 250u16
    ensures (out as Int) == (a as Int) + (b as Int) + (flag as Int)
{
    let wide_a: u16 = a as u16;
    let wide_b: u32 = b as u32;
    let bump: u32 = (flag as u8) as u32;
    let sum: u32 = (wide_a as u32) + wide_b + bump;
    u8::narrow(sum)
}

/// Signed widening (`i8 -> i16 -> i32 -> i64`), checked `i16::narrow`, and bit-preserving
/// `cast_signed` / `cast_unsigned` round-trip.
pub fn signed_roundtrip(x: i8, y: i8) -> (out: i16)
    requires x >= -64i8 && x <= 63i8
    requires y >= -64i8 && y <= 63i8
    ensures (out as Int) == (x as Int) + (y as Int)
{
    let a: i32 = x as i32;
    let b: i64 = y as i64;
    let total: i64 = (a as i64) + b;
    let narrowed: i16 = i16::narrow(total);
    let raw: u16 = narrowed.cast_unsigned();
    raw.cast_signed()
}

/// Demonstrates Rust-matching truncating `/` and `%` on signed integers versus explicit
/// `div_euclid` and `rem_euclid`.
pub fn signed_div_kinds(a: i32, b: i32) -> (res: (i32, i32, i32, i32))
    requires b > 0i32
    ensures (res.0 as Int) == (a as Int) / (b as Int)
    ensures (res.1 as Int) == (a as Int) % (b as Int)
    ensures (res.2 as Int) == (a as Int).div_euclid(b as Int)
    ensures (res.3 as Int) == (a as Int).rem_euclid(b as Int)
    ensures (res.0 as Int) * (b as Int) + (res.1 as Int) == (a as Int)
    ensures (res.2 as Int) * (b as Int) + (res.3 as Int) == (a as Int)
    ensures 0 <= (res.3 as Int) && (res.3 as Int) < (b as Int)
{
    let tq: i32 = a / b;
    let tr: i32 = a % b;
    let eq: i32 = a.div_euclid(b);
    let er: i32 = a.rem_euclid(b);
    (tq, tr, eq, er)
}

/// Bitwise shifts and masks with explicit parenthesization across precedence levels.
pub fn pack_nibbles(hi: u8, lo: u8) -> (packed: u8)
    requires hi < 16u8 && lo < 16u8
    ensures ((packed >> 4) & 0x0fu8) == hi
    ensures (packed & 0x0fu8) == lo
{
    (hi << 4) | (lo & 0x0fu8)
}

/// Bitwise AND is bounded above by either operand (`by bv`).
pub law bitand_le_left(x: u64, y: u64)
    ensures (x & y) <= x
    by bv;

/// Low-byte truncation agrees with Euclidean reduction modulo `2.pow(8)`.
pub law truncate_mod_256(x: u32)
    ensures (u8::truncate(x) as Int) == (x as Int).rem_euclid(2.pow(8))
    by crush([u8::truncate]);

/// Exact `Int` arithmetic verifies wrapping addition modulo `2.pow(8)`.
pub law wrapping_add_wraparound()
    ensures 250u8.wrapping_add(10u8) == 4u8
    by bv;

/// Division by a power of two equals logical right shift (`std::num::div_pow2_is_shr`).
pub law div_8_is_shr_3(x: u64)
    ensures x / 8u64 == x >> 3u32
    by crush([div_pow2_is_shr(x, 3u32)]);

/// Exercises every primitive arithmetic helper and computes the verified exit code `42u8`.
pub fn main() -> u8 {
    let m: u64 = midpoint(20u64, 40u64);
    let w: u8 = widen_and_narrow(10u8, 5u8, true);
    let s: i16 = signed_roundtrip(-10i8, 16i8);
    let (tq, tr, eq, er) = signed_div_kinds(-7i32, 2i32);
    let nib: u8 = pack_nibbles(2u8, 10u8);
    let low: u8 = u8::truncate(0x0102u32);
    let wrap: u8 = 250u8.wrapping_add(10u8);

    // m = 30, w = 16, s = 6, tq = -3, tr = -1, eq = -4, er = 1, nib = 42, low = 2, wrap = 4.
    let ok_mid: bool = m == 30u64;
    let ok_w: bool = w == 16u8;
    let ok_s: bool = s == 6i16;
    let ok_div: bool = tq == -3i32 && tr == -1i32 && eq == -4i32 && er == 1i32;
    let ok_bits: bool = nib == 42u8 && low == 2u8 && wrap == 4u8;

    if ok_mid && ok_w && ok_s && ok_div && ok_bits {
        nib
    } else {
        1u8
    }
}

/// Agreement theorem tying `main`'s proof model to `#![run(42)]`.
pub law main_returns_run()
    ensures main() == 42u8
    by eval([main::body]);
