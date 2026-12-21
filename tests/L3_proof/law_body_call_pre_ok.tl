//! Calls in law proofs whose `requires` follow from the law's `requires` and the branch.
#![oracle(pass)]

use lang::int::{u8, u64};

ghost fn small(x: u64) -> (r: u64)
    requires x < 10u64
    ensures r == x
{ x }

law lem(y: u64)
    ensures y == y
{ }

law by_requires(x: u64)
    requires x < 10u64
    ensures x == x
{
    assert(small(x) == x);
    let y = small(x);
    lem(small(x));
}

law by_branch(x: u64)
    ensures x == x
{
    if x < 10u64 { assert(small(x) == x); }
}

law by_implication(x: u64)
    ensures x == x
{
    assert(x < 10u64 ==> small(x) == x);
}

pub fn main() -> u8 { 0u8 }
