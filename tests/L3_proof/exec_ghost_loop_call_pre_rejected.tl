//! A ghost call in a loop body owes its `requires` on every iteration.
#![oracle(unproved("call_pre"))]

use lang::int::{u8, u64};

ghost fn small(x: u64) -> (r: u64)
    requires x < 10u64
    ensures r == x
{ x }

fn f(n: u64) -> (r: u64)
    requires n < 100u64
    ensures r == r
{
    let mut i: u64 = 0u64;
    while i < n
        invariant i <= n
        decreases n - i
    {
        let ghost y = small(i);
        i += 1u64;
    }
    i
}
pub fn main() -> u8 { 0u8 }
