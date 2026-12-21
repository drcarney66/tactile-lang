#![oracle(unproved("no certificate template covers crate::min_u64"))]
//! H3: no certificate covered this body, yet the verdict was `pass` with no theorem at all for the
//! false contract.

use lang::int::u64;

#[kernel("CertTestSpec.min2")]
pub ghost fn spec_min2(a: u64, b: u64) -> u64;

pub fn min_u64(a: u64, b: u64) -> (r: u64)
    ensures r == spec_min2(a, b)
{
    0u64
}
