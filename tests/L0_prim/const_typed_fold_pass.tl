//! Constants whose every intermediate fits its type fold as the machine computes them.
#![oracle(pass)]

use lang::int::{u8, u32};

const S: u32 = (1u32 << 12u32) + 0x10u32;
const T: u8 = (200u8 >> 3u32) * 9u8;

fn f() -> (r: u32)
    ensures r == 4112u32
{
    S
}

fn g() -> (r: u8)
    ensures r == 225u8
{
    T
}

pub fn main() -> u8 {
    if f() != 4112u32 { return 1u8; }
    if g() != 225u8 { return 2u8; }
    0u8
}
