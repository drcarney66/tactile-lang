//! A row naming an effect nothing declares would drop it.
#![oracle(check_err("unknown-effect"))]

use lang::int::{u64, u8};

fn f(x: u64) -> u64 with NoSuchEffect {
    x
}

pub fn main() -> (code: u8)
    ensures code == 5u8
{
    u8::truncate(f(5u64))
}
