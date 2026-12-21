//! A call in a `let ghost` of an `exec` fn owes the callee's `requires`.
#![oracle(unproved("call_pre"))]

use lang::int::{u8, u64};

ghost fn small(x: u64) -> (r: u64)
    requires x < 10u64
    ensures r == x
{ x }

fn f() { let ghost y = small(100u64); }
pub fn main() -> u8 { 0u8 }
