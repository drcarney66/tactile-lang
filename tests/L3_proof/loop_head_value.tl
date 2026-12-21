//! The loop model read every value the loop head computes as 0, so `x == 0` was proven for a
//! function that returns 5, and the walk then trusted the loop.
#![oracle(rejected)]

use lang::int::{u64, u8};

fn five() -> u64 { 5u64 }

fn f() -> (r: u64)
    ensures r == 0u64
{
    let mut x: u64 = 0u64;
    let mut i: u64 = 0u64;
    loop
        decreases 1u64 - i
    {
        x = five();
        if i < 1u64 {
            i += 1u64;
        } else {
            break;
        }
    }
    x
}

pub fn main() -> u8 {
    if f() == 0u64 { 0u8 } else { 1u8 }
}
