#![oracle(unproved("a postcondition of a #[kernel] spec is never checked"))]
//! H3: a false postcondition on a kernel spec passed with no theorem. `min2(5, 7)` is 5, not 0,
//! and nothing ever checked the claim against the bound Lean constant.

use lang::int::u64;

#[kernel("CertTestSpec.min2")]
pub ghost fn spec_min2(a: u64, b: u64) -> (r: u64)
    ensures r == 0u64;

pub fn keep() -> u64 {
    0u64
}
