//! `Self::f` used as a value names `S::f`, so its precondition is not dropped for the free `f`.
#![oracle(unproved("a function with preconditions may not be used as a value"))]

use lang::int::{u64, u8};

pub open(pub) ghost fn f(x: u64) -> u64 { x }
pub open(pub) ghost fn apply(h: ghost fn(u64) -> u64, x: u64) -> u64 { h(x) }

pub struct S;
impl S {
    pub open(pub) ghost fn f(x: u64) -> u64
        requires x > 10u64
    {
        x
    }
    pub open(pub) ghost fn g(x: u64) -> u64 { apply(Self::f, x) }
}

pub law p() ensures S::g(20u64) == 20u64 by crush([S::g, apply, S::f]);

pub fn main() -> u8 { 0u8 }
