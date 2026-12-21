//! A closure passed for a function parameter is applied, not a function of the same name.
#![oracle(unproved("proof failed"))]

use lang::int::u64;

pub open(pub) ghost fn f(x: u64) -> u64 { 1000u64 }
pub open(pub) ghost fn h(f: ghost fn(u64) -> u64) -> u64 { f(0u64) }

pub law p() ensures h(|x: u64| 5u64) == 1000u64 by crush([h, f]);

pub fn main() -> u8 { 0u8 }
