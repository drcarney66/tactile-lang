//! A law applied under a branch owes its `requires` under the branch condition.
#![oracle(unproved("the `requires` of a call in this proof was not proved"))]

use lang::int::{u8, u64};

law small_law(x: u64)
    requires x < 10u64
    ensures x == x
{ }

law uses(y: u64)
    ensures y == y
{
    if y < 100u64 {
        small_law(y);
    }
}

pub fn main() -> u8 { 0u8 }
