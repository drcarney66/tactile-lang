//! A ghost call after a join owes its `requires` on every arm.
#![oracle(unproved("call_pre"))]

use lang::int::{u8, u64};

ghost fn small(x: u64) -> (r: u64)
    requires x < 10u64
    ensures r == x
{ x }

fn f(c: bool) -> (r: u64)
    ensures r == r
{
    let x = if c { 5u64 } else { 20u64 };
    let ghost y = small(x);
    x
}
pub fn main() -> u8 { 0u8 }
