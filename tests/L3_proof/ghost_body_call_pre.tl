//! A ghost fn without `ensures` owes the preconditions of the calls in its body too.
#![oracle(unproved("precondition of a specification function call may not hold"))]

use lang::int::{u8, u64};

ghost fn small(x: u64) -> (r: u64)
    requires x < 10u64
    ensures r < 10u64
{
    x
}

ghost fn bad() -> (r: u64)
{
    small(100u64)
}

pub fn main() -> u8 { 0u8 }
