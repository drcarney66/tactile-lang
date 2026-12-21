//! A `decreases` clause owes the preconditions of its calls, even where no call recurses.
#![oracle(unproved("precondition of a specification function call may not hold"))]

use lang::int::{u8, u64};

ghost fn small(x: u64) -> (r: u64)
    requires x < 10u64
{
    x
}

ghost fn bad(n: u64) -> u64
    decreases small(n)
{
    n
}

pub fn main() -> u8 { 0u8 }
