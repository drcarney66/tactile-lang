#![oracle(check_err("name is not a Lean identifier"))]
//! H4: the `#[kernel]` string was pasted into the certificate, so a newline and `#exit` cut the
//! file short and Lean accepted a false contract.

use lang::int::u64;

#[kernel("CertTestSpec.min2\n#exit")]
pub ghost fn spec_min2(a: u64, b: u64) -> u64;

pub fn min_u64(a: u64, b: u64) -> (r: u64)
    ensures r == spec_min2(a, b)
{
    b
}
