#![oracle(unproved("nothing checks it"))]
//! H1: a local function's contract over a kernel spec is not checked, so it must not pass.

use lang::int::u64;

#[kernel("CertTestSpec.min2")]
pub ghost fn spec_min2(a: u64, b: u64) -> u64;

pub fn outer(p: u64, q: u64) -> u64 {
    fn pick_high(a: u64, b: u64) -> (r: u64)
        ensures r == spec_min2(a, b)
    {
        if a < b {
            b
        } else {
            a
        }
    }
    pick_high(p, q)
}
