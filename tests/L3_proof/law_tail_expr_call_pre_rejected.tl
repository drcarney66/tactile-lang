//! A tail expression that the proof does not read still owes its calls' `requires`.
#![oracle(unproved("the proof does not reach this call"))]

use lang::int::{u8, u64};

ghost fn small(x: u64) -> (r: u64)
    requires x < 10u64
    ensures r == x
{ x }

law uses(y: u64)
    ensures y == y
{
    small(100u64) == 100u64
}

pub fn main() -> u8 { 0u8 }
