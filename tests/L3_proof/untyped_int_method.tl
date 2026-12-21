//! A method on an associated constant had no type, and was read as unsigned: `r <= 255` was proven
//! for a sign-extended -128.
#![oracle(rejected)]

use lang::int::{i8, i64, u8, u64};

pub fn f() -> (r: u64)
    ensures r <= 255u64
{
    (i8::MAX.wrapping_add(1i8) as i64).cast_unsigned()
}

pub fn main() -> u8 { if f() <= 255u64 { 0u8 } else { 1u8 } }
