//! A binder of an inferred type has no stated range, so it is refused.
#![oracle(unproved("unexpressible ensures"))]

use lang::int::{u8, u64};

pub fn f(n: u64) -> (r: u8)
    requires n == 300u64
    ensures exists x: _ { x >= 0u8 && x as u64 == 300u64 }
{
    0u8
}

pub fn main() -> u8 { 0u8 }
