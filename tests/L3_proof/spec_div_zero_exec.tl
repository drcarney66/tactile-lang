//! Division by zero in an exec contract is not provable.
#![oracle(unproved("proof failed for law `div_by_zero`"))]

use lang::int::u64;

pub fn div_by_zero() -> (r: u64)
    ensures r == 5u64 / 0u64
{ 0u64 }

pub fn main() -> u8 { 0u8 }
