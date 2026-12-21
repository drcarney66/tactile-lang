#![oracle(certified)]
//! H5 (honest twin): `shadow::spec` is certified against its own binding, not the outer `spec`.

use lang::int::u64;

mod shadow {
    use lang::int::u64;

    #[kernel("CertTestSpec.min2")]
    pub ghost fn spec(a: u64, b: u64) -> u64;
}

#[kernel("CertTestSpec.max2")]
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
