//! A function passed as a value cannot drop its preconditions.
#![oracle(unproved("a function with preconditions may not be used as a value"))]

use lang::int::u64;

pub open(pub) ghost fn add_small(a: u64) -> u64
    requires a < 10u64
{ a + 1u64 }

pub open(pub) ghost fn app(f: ghost fn(u64) -> u64, x: u64) -> u64 { f(x) }

pub law u64_above_max()
    ensures app(add_small, 18446744073709551615u64) > 18446744073709551615u64
    by eval([app, add_small]);

pub fn main() -> u8 { 0u8 }
