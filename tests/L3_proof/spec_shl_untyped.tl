//! `x + y` is a `u8`, so `<< 1` drops its high bit: the machine computes 144, not 400.
#![oracle(unproved("proof failed for law `p`"))]

use lang::int::u8;

pub law p() ensures { let x = 100u8; let y = 100u8; ((x + y) << 1) == 400 } by crush;

pub fn main() -> u8 { 0u8 }
