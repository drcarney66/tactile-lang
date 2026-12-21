//! A precondition that divides must be defined at the call.
#![oracle(unproved("divisor may be zero"))]

use lang::int::u8;

pub open(pub) ghost fn f(d: u8) -> u8 requires 10u8 / d == 0u8 { 0u8 }

pub law p() ensures f(0u8) == 0u8 by crush([f]);

pub fn main() -> u8 { 0u8 }
