//! `a - b` in a contract is the exact integer difference, not truncating `Nat` subtraction.
#![oracle(unproved("proof failed for law `sub_nonneg`"))]

use lang::int::u64;

pub fn sub_nonneg(a: u64, b: u64) -> (r: u64)
    requires a == 1u64 && b == 2u64
    ensures a - b >= 0u64 && r == 0u64
{ 0u64 }

pub fn main() -> u8 { 0u8 }
