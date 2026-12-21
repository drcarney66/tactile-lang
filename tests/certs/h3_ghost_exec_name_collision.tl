#![oracle(unproved("proof failed for law `f__f"))]
//! H3: a ghost `f` at the root must not stand for the exec `b::f` whose contract is false.
use lang::int::{u8, u64};

pub open(pub) ghost fn f(x: u64) -> u64 { x }

pub mod b {
    use lang::int::u64;
    pub fn f(x: u64) -> (r: u64)
        requires x == 987654321u64
        ensures r == 0u64
    { x }
}

pub fn main() -> u8 { 0u8 }
