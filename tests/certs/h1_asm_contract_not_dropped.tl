#![oracle(unproved("nothing checks it"))]
//! H1: an `asm fn` contract over a kernel spec is not checked, so it must not pass.

use lang::int::u64;

#[kernel("CertTestSpec.min2")]
pub ghost fn spec_min2(a: u64, b: u64) -> u64;

pub asm fn pick_high(a: u64, b: u64) -> (r: u64)
    ensures r == spec_min2(a, b)
{
    "cmp x0, x1"
    "csel x0, x1, x0, lo"
    "ret"
}

pub fn keep() -> u64 {
    0u64
}
