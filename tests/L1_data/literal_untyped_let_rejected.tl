//! The C back end types `x` from its literal alone, as an `i32`: the program ran to a truncated
//! value while its proof said 5000000000. No unit whose literal it types that way may pass.
#![oracle(rejected)]

use lang::int::u64;

fn go() -> (r: u64)
    ensures r == 5000000000u64
{
    let x = 5000000000;
    let y: u64 = x;
    y
}

pub fn main() -> u8 { 0u8 }
