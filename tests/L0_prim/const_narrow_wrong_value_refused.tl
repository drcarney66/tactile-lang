//! `K` is 0, not the 128 a `u64` fold would give it.
#![oracle(refuted("k.ensures"))]

use lang::int::{u8, u32};

const K: u8 = (128u8 << 1u32) >> 1u32;

fn k() -> (r: u8)
    ensures r == 128u8
{
    K
}
