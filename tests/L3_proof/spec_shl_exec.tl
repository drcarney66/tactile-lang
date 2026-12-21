//! Shifts in executable code drop the high bits in the contract model too.
#![oracle(unproved("proof failed for law `doubled`"))]

use lang::int::{u32, u64};

pub fn doubled(x: u64) -> (r: u64)
    requires x >= 9223372036854775809u64
    ensures r == x * 2u64
{ x << 1u32 }

pub fn main() -> u8 { 0u8 }
