#![oracle(unproved("lean rejected the certificate"))]
//! H2: the certificate replaced the spec's arguments with the function's parameters, so this false
//! contract `min(p, q) == spec_min2(p, p)` was certified as `== spec_min2(p, q)`.

use lang::int::u64;

#[kernel("CertTestSpec.min2")]
pub ghost fn spec_min2(a: u64, b: u64) -> u64;

pub fn pick_low(p: u64, q: u64) -> (out: u64)
    ensures out == spec_min2(p, p)
{
    if p < q {
        p
    } else {
        q
    }
}
