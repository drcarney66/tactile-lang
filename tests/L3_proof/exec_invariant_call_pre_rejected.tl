//! A call in a loop invariant owes the callee's `requires` at the loop head.
#![oracle(unproved("call_pre"))]

use lang::int::{u8, u64};

ghost fn small(x: u64) -> (r: u64)
    requires x < 10u64
    ensures r == x
{ x }

fn f() {
    let mut i: u64 = 0u64;
    while i < 30u64
        invariant i <= 30u64
        invariant small(i) == i
        decreases 30u64 - i
    { i += 1u64; }
}
pub fn main() -> u8 { 0u8 }
