//! The loop model dropped what the right side of `&&` writes, so `x == 0` was an invariant of a
//! loop whose condition sets `x` to 5.
#![oracle(rejected)]

use lang::int::{u64, u8};

fn five() -> u64 { 5u64 }

fn f() -> (r: u64)
    ensures r == 0u64
{
    let mut x: u64 = 0u64;
    let mut i: u64 = 0u64;
    while i < 1u64 && { x = five(); true }
        invariant x == 0u64
        decreases 1u64 - i
    {
        i += 1u64;
    }
    x
}

pub fn main() -> u8 {
    if f() == 0u64 { 0u8 } else { 1u8 }
}
