//! `cast_signed` results compare as signed values: `255u8` reads as -1, which is not greater than 1.
#![oracle(unproved("unexpressible ensures"))]

use lang::int::{u8, u64};

pub fn f(a: u8, b: u8) -> (r: u64)
    requires a == 255u8 && b == 1u8
    ensures a.cast_signed() > b.cast_signed()
{ 0u64 }

pub fn main() -> u8 { 0u8 }
