#![oracle(unproved("unresolved path: cmp::max"))]
//! H5: `std::cmp::max` in a law must not mean the local `max`.
use lang::int::{u8, u64};

pub open(pub) ghost fn max(a: u64, b: u64) -> u64 { a }

pub law max_is_first(a: u64, b: u64)
    ensures std::cmp::max(a, b) == a
    by crush([max]);

pub fn main() -> u8 { 0u8 }
