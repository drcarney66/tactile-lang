#![oracle(unproved("a law that is never elaborated"))]
//! H3: a false law about a kernel spec in an inline module is never elaborated, so the unit is refused.
use lang::int::{u8, u64};

#[kernel("CertTestSpec.min2")]
pub ghost fn spec_min2(a: u64, b: u64) -> u64;

pub mod b {
    use lang::int::u64;
    pub law min_is_first(a: u64, c: u64)
        ensures crate::spec_min2(a, c) == a
        by crush;
}

pub fn main() -> u8 { 0u8 }
