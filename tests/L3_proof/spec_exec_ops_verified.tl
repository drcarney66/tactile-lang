//! H12 positive oracle: the contract model of executable operators matches their runtime meaning.
#![oracle(pass)]

use lang::int::{u8, u32, u64, i32, i64};

pub fn widen(x: u8) -> (r: u64)
    requires x == 200u8
    ensures r == 200u64
{ x as u64 }

pub fn div(a: u64, b: u64) -> (r: u64)
    requires b > 0u64
    ensures r == a / b && r <= a
{ a / b }

pub fn sub(a: u64, b: u64) -> (r: u64)
    requires b <= a
    ensures r == a - b && r + b == a
{ a - b }

pub fn narrow(x: u64) -> (r: u8)
    requires x <= 255u64
    ensures r == u8::narrow(x) && r as u64 == x
{ u8::narrow(x) }

pub fn shl_small(x: u64) -> (r: u64)
    requires x <= 1000u64
    ensures r == x * 2u64
{ x << 1u32 }

pub fn trunc(x: u64) -> (r: u8)
    requires x == 1000001u64
    ensures r == u8::truncate(x) && r == 65u8
{ u8::truncate(x) }

pub fn wrapped(a: u8) -> (r: u8)
    requires a == 200u8
    ensures r == a.wrapping_add(100u8)
{ 44u8 }

pub fn chained(x: u32) -> (r: u32)
    requires x == 4294967295u32
    ensures r == x.wrapping_add(1u32).wrapping_add(1u32)
{ x.wrapping_add(1u32).wrapping_add(1u32) }

pub fn offset(base: u64, rel: i32) -> (pc: u64)
    ensures pc == base.wrapping_add((rel as i64).cast_unsigned())
{ base.wrapping_add((rel as i64).cast_unsigned()) }

pub fn low_byte(x: i64) -> (r: u64)
    requires x.cast_unsigned() == 18446744073709551615u64
    ensures u8::truncate(x.cast_unsigned()) as u64 == 255u64 && r == 0u64
{ 0u64 }

pub fn is_a(x: u8) -> (r: bool)
    requires x == 97u8
    ensures r
{ x == b'a' }

pub fn sign_extended() -> (r: u32)
    ensures r == 4294967240u32
{
    let y: i8 = 200u8.cast_signed();
    u32::truncate(y)
}

pub fn largest_literals() -> (r: u64)
    ensures r == 18446744073709551615u64
{
    let top: u8 = 255;
    0xFFFF_FFFF_FFFF_FFFFu64 / (top as u64) * (top as u64)
}

fn keep(v: u32) -> (r: u32)
    ensures r == v
{ v }

/// The source type of `x as u64` is only known from the later call.
pub fn inferred_widening() -> (r: u64)
    ensures r == 7u64
{
    let x = 7;
    let y = x as u64;
    let _kept = keep(x);
    y
}

pub fn main() -> u8 { 0u8 }
