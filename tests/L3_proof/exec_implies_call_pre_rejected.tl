//! A guard that does not imply the callee's `requires` does not discharge it.
#![oracle(unproved("call_pre"))]

use lang::int::{u8, u64};

ghost fn small(x: u64) -> (r: u64)
    requires x < 10u64
    ensures r == x
{ x }

fn f(a: u64) requires a < 100u64 { assert(a < 100u64 ==> small(a) == a); }
pub fn main() -> u8 { 0u8 }
