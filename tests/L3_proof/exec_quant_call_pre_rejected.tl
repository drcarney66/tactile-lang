//! A call under a `forall` owes the callee's `requires` for every binding.
#![oracle(unproved("call_pre"))]

use lang::int::{u8, u64};

ghost fn small(x: u64) -> (r: u64)
    requires x < 10u64
    ensures r == x
{ x }

fn f()
    requires forall x: u64 { small(x) == x }
{ }
pub fn main() -> u8 { 0u8 }
