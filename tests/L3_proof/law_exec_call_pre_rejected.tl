//! A law calling an `exec` fn owes that fn's `requires`.
#![oracle(unproved("precondition of an executable function call in a law's statement may not hold"))]

use lang::int::{u8, u64};

fn need(x: u64) -> (r: u64)
    requires x < 10u64
    ensures r == x
{ x }

law l() ensures need(100u64) == 100u64 { }

pub fn main() -> u8 { 0u8 }
