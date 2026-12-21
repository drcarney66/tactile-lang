//! The C back end passes a local by its place, so `x` here is read after the block has written it:
//! the program ran to 22 while its proof said 12. No unit with such an operand may pass.
#![oracle(rejected)]

use lang::int::u64;

fn pair(a: u64, b: u64) -> (r: u64)
    ensures r == a.wrapping_mul(10u64).wrapping_add(b)
{
    a.wrapping_mul(10u64).wrapping_add(b)
}

fn go() -> (r: u64)
    ensures r == 12u64
{
    let mut x = 1u64;
    pair(x, { x = 2u64; x })
}

pub fn main() -> u8 { 0u8 }
