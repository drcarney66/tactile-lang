//! A call in a loop measure owes the callee's `requires`.
#![oracle(unproved("call_pre"))]

use lang::int::{u8, u64};

ghost fn small(x: u64) -> (r: u64)
    requires x < 10u64
    ensures r == x
{ x }

fn f(n: u64) {
    let mut i: u64 = 0u64;
    while i < n
        decreases (n - i) + small(100u64) - small(100u64)
    { i += 1u64; }
}
pub fn main() -> u8 { 0u8 }
