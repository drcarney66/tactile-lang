//! A `cfg(test)` definition is not part of the build: the verifier and both back ends see the
//! real `limit`, not the last one written.
#![oracle(pass)]
#![run(0)]

use lang::int::{u64, u8};

fn limit() -> (r: u64)
    ensures r == 10u64
{
    10u64
}

#[cfg(test)]
fn limit() -> (r: u64)
    ensures r == 1000u64
{
    1000u64
}

pub fn main() -> (code: u8)
    ensures code == 0u8
{
    let r = limit();
    if r == 10u64 { 0u8 } else { 1u8 }
}
