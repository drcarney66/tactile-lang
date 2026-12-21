//! Division by zero has no value in a specification (the model used to define it as zero).
#![oracle(unproved("divisor may be zero"))]

use lang::int::u64;

pub law div_by_zero() ensures 7u64 / 0u64 == 0u64 by decide;

pub fn main() -> u8 { 0u8 }
