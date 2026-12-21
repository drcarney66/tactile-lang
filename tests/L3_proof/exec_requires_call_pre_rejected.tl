//! A call in an `exec` fn's `requires` owes the callee's `requires`.
#![oracle(unproved("call_pre"))]

use lang::int::{u8, u64};

ghost fn small(x: u64) -> (r: u64)
    requires x < 10u64
    ensures r == x
{ x }

fn f(a: u64)
    requires small(100u64) == 100u64
{ }
pub fn main() -> u8 { 0u8 }
