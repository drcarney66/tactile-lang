#![oracle(unproved("no faithful Lean translation"))]
//! H2: type arguments of a generic spec have no counterpart in the bound Lean constant, so the
//! certificate refuses them instead of dropping them.

use lang::int::u64;

#[kernel("CertTestSpec.min2")]
pub ghost fn spec_min2<T>(a: u64, b: u64) -> u64;

pub fn pick_low(p: u64, q: u64) -> (out: u64)
    ensures out == spec_min2::<u32>(q, p)
{
    if p < q {
        p
    } else {
        q
    }
}
