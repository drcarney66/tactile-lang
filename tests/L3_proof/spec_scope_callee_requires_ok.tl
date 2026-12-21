//! Positive twin of `spec_scope_callee_requires`: the callee's precondition, stated in the callee's
//! scope, is satisfied.
#![oracle(pass)]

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
    pub open(pub) ghost fn call(x: u64) -> u64
        requires S::ok(x)
    {
        S::h(x)
    }
}

pub law p() ensures T::call(5u64) == 5u64 by crush([T::call, S::h, S::ok]);

pub fn main() -> u8 { 0u8 }
