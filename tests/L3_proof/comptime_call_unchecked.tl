//! A `comptime` item is not expanded, so its failing precondition is never checked: no proof.
#![oracle(unproved("`comptime` items are not expanded"))]

use lang::int::{u64, u8};

fn must_hold(x: u64) -> u64
    requires x == 1u64
{
    x
}

comptime must_hold(2u64);

pub fn main() -> (code: u8)
    ensures code == 1u8
{
    1u8
}
