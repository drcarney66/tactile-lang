//! `i8::MIN` was a 64-bit word in an 8-bit value, so `128 > 200` held and `f` returned 0.
#![oracle(rejected)]

use lang::int::{i8, u8, u32};

pub fn f() -> (r: u32)
    ensures r == 0u32
{
    if i8::MIN.cast_unsigned() > 200u8 { 0u32 } else { 1u32 }
}

pub fn main() -> u8 {
    if f() == 0u32 { 0u8 } else { 1u8 }
}
