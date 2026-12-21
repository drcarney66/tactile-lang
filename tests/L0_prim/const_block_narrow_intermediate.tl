//! A block is a constant too: its tail is computed at its type.
#![oracle(pass)]
#![run(0)]

use lang::int::{u8, u32};

const K: u8 = { (128u8 << 1u32) >> 1u32 };

fn k() -> (r: u8)
    ensures r == 0u8
{
    K
}

pub fn main() -> u8 { k() }
