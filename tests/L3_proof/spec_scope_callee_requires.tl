//! A callee's `requires` names are those of the callee: `Self::ok` in `S::h` is `S::ok`, not the
//! caller's `T::ok`.
#![oracle(unproved("precondition of a specification function call may not hold"))]

use lang::bool::bool;
use lang::int::{u64, u8};

pub struct S;
pub struct T;
impl S {
    pub open(pub) ghost fn ok(x: u64) -> bool { x < 10u64 }
    pub open(pub) ghost fn h(x: u64) -> u64
        requires Self::ok(x)
    {
        x
    }
}
impl T {
    pub open(pub) ghost fn ok(x: u64) -> bool { true }
    pub open(pub) ghost fn call(x: u64) -> u64 { S::h(x) }
}

pub law p() ensures T::call(100u64) == 100u64 by crush([T::call, S::h]);

pub fn main() -> u8 { 0u8 }
