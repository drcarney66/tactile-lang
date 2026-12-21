#![oracle(unproved("this `impl` law is never proven"))]
//! H3: a false law about a kernel spec in a trait impl is never elaborated, so the unit is refused.
use lang::int::{u8, u64};

#[kernel("CertTestSpec.min2")]
pub ghost fn spec_min2(a: u64, b: u64) -> u64;

pub trait Marker {}
pub struct S;
impl Marker for S {
    law min_is_first(a: u64, c: u64)
        ensures spec_min2(a, c) == a
        by crush;
}

pub fn main() -> u8 { 0u8 }
