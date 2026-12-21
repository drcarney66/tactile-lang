//! A `requires` of a number was accepted and meant nothing.
#![oracle(check_err("type-mismatch"))]

use lang::int::{u8, u64};

fn f(x: u64) -> (r: u64)
    requires x
    ensures r == x
{
    x
}

pub fn main() -> u8 { 0u8 }
