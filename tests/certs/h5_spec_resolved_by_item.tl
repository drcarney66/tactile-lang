#![oracle(unproved("lean rejected the certificate"))]
//! H5: specs were resolved by bare name, so `shadow::spec` (max) was certified as the outer
//! `spec` (min), and this false contract passed.

use lang::int::u64;

mod shadow {
    use lang::int::u64;

    #[kernel("CertTestSpec.max2")]
    pub ghost fn spec(a: u64, b: u64) -> u64;
}

#[kernel("CertTestSpec.min2")]
pub ghost fn spec(a: u64, b: u64) -> u64;

pub fn min_u64(a: u64, b: u64) -> (r: u64)
    ensures r == shadow::spec(a, b)
{
    if a < b {
        a
    } else {
        b
    }
}
