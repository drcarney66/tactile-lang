//! A contract may not call a function with a `requires`: nothing checks it at the call, and the
//! model gave `half(2)` a value the function never promises.
#![oracle(rejected)]

use lang::int::u64;

pub fn half(x: u64) -> (r: u64)
    requires x > 10u64
    ensures r == x / 2u64
{
    x / 2u64
}

pub fn claim() -> (r: u64)
    ensures half(2u64) == 1u64
{
    0u64
}

pub fn main() -> u8 { 0u8 }
