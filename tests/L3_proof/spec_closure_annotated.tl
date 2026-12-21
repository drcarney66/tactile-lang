//! A closure result declared wider than the slot it fills is rejected.
#![oracle(unproved("value may not fit its machine integer type"))]

use lang::int::{u64, u8};

pub ghost struct S { pub f: ghost fn(u8) -> u8 }

pub open(pub) ghost fn app(s: S) -> u64 { (s.f)(0u8) as u64 }

pub law bad()
    ensures app(S { f: |k: u8| -> u64 { 300u64 } }) == 300u64
    by crush([app]);

pub fn main() -> u8 { 0u8 }
