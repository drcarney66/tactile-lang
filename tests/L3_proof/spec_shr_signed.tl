//! A signed right shift rounds toward minus infinity: `-7 >> 1` is `-4`, never `-3`.
#![oracle(unproved("proof failed for law `shr_negative`"))]

use lang::int::{u8, u32, i32};

pub law shr_negative() ensures ((0i32 - 7i32) >> 1u32) == (0i32 - 3i32) by crush([]);

pub fn main() -> u8 { 0u8 }
