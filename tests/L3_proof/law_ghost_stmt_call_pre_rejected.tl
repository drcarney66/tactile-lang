//! A ghost proof function called as a statement owes its `requires`.
#![oracle(unproved("the `requires` of a call in this proof was not proved"))]

use lang::int::{u8, u64};

ghost fn lem2(x: u64)
    requires x < 10u64
    ensures x < 11u64
{ }

law uses(y: u64)
    ensures y == y
{
    lem2(100u64);
}

pub fn main() -> u8 { 0u8 }
