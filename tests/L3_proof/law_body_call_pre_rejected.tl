//! A call in a law's proof owes the callee's `requires` under the conditions it is reached in.
#![oracle(unproved("the `requires` of a call in this proof was not proved"))]

use lang::int::{u8, u64};

ghost fn small(x: u64) -> (r: u64)
    requires x < 10u64
    ensures r == x
{ x }

law below_twenty(x: u64)
    ensures x == x
{
    if x < 20u64 { assert(small(x) == x); }
}

pub fn main() -> u8 { 0u8 }
