//! A call in a `ghost` argument owes the callee's `requires`.
#![oracle(unproved("call_pre"))]

use lang::int::{u8, u64};

ghost fn small(x: u64) -> (r: u64)
    requires x < 10u64
    ensures r == x
{ x }

fn g(ghost x: u64) { }
fn f() { g(ghost small(100u64)); }
pub fn main() -> u8 { 0u8 }
