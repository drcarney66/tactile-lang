//! `wrapping_shr` on a signed word copies the sign bit. The model divided, so it proved `r <= x`,
//! but `halve(2147483648)` is 3221225472.
#![oracle(rejected)]

use lang::int::{u8, u32};

pub fn halve(x: u32) -> (r: u32)
    ensures r <= x
{
    x.cast_signed().wrapping_shr(1u32).cast_unsigned()
}

pub fn main() -> u8 {
    if halve(2147483648u32) <= 2147483648u32 { 0u8 } else { 1u8 }
}
