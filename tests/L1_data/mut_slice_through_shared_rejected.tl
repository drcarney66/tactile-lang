//! A write of an element of a `&[T]` slice is refused.
#![oracle(check_err("assign-through-shared"))]

use lang::int::{u8, u64, usize};

fn poke(x: &[u64])
    requires x.len() > 0usize
{
    x[0usize] = 1u64;
}

pub fn main() -> u8 {
    let a = [0u64; 2];
    poke(&a);
    0u8
}
