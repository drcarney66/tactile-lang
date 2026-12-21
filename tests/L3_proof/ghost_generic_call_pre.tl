//! A generic ghost fn has no theorem, but its `requires` owes the preconditions of its calls.
#![oracle(unproved("precondition of a specification function call may not hold"))]

use lang::int::{u8, u64};

ghost fn small(x: u64) -> (r: u64)
    requires x < 10u64
{
    x
}

ghost fn bad<T>(t: T, y: u64) -> u64
    requires small(y) == y
{
    y
}

pub fn main() -> u8 { 0u8 }
