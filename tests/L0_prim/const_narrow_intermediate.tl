//! `128u8 << 1u32` is 0 at run time, so `K` is 0 to contracts and to both back ends; a `u64` fold
//! of `K` would read 128.
#![oracle(pass)]
#![run(0)]

use lang::int::{u8, u32};

const K: u8 = (128u8 << 1u32) >> 1u32;

fn k() -> (r: u8)
    ensures r == 0u8
{
    K
}

pub fn main() -> u8 { k() }
