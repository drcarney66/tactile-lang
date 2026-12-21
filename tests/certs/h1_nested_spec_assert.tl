//! Gate 5 regression (H1): a spec assert nested in another assert's `by` block, over a local the
//! block binds to a spec value, is found; the certificate cannot state it, so it is refused.
#![oracle(unproved("an assert mentions a #[kernel] spec"))]

use lang::int::{u8, u64};

#[kernel("CertTestSpec.min2")]
pub ghost fn spec_min2(a: u64, b: u64) -> u64;

pub fn f(a: u64) -> (r: u64)
    ensures r == a
{
    assert(a == a) by { let ghost m = spec_min2(a, 0u64); assert(a == m); };
    a
}

pub fn main() -> u8 { 0u8 }
