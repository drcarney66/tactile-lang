#![oracle(certified)]
//! H2 (honest twin): the certificate states the spec call with its arguments in source order.

use lang::int::u64;

#[kernel("CertTestSpec.min2")]
pub ghost fn spec_min2(a: u64, b: u64) -> u64;

pub fn pick_low(p: u64, q: u64) -> (out: u64)
    ensures out == spec_min2(q, p)
{
    if p < q {
        p
    } else {
        q
    }
}
