//! A law calling an `exec` fn within its `requires` is proven.
#![oracle(pass)]

use lang::int::{u8, u64};

fn need(x: u64) -> (r: u64)
    requires x < 10u64
    ensures r == x
{ x }

law at_three() ensures need(3u64) == 3u64 { }

law below_ten(x: u64)
    requires x < 10u64
    ensures need(x) == x
{ }

pub fn main() -> u8 { 0u8 }
