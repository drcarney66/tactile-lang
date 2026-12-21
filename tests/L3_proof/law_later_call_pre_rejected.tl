//! A call of a law proven later applies nothing, so its `requires` cannot be checked.
#![oracle(unproved("only a `law` proven before this one is applied"))]

use lang::int::{u8, u64};

law uses(y: u64)
    ensures y == y
{
    later(100u64);
}

law later(x: u64)
    requires x < 10u64
    ensures x == x
{ }

pub fn main() -> u8 { 0u8 }
