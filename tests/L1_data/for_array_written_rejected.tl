//! An array is a value, so this loop sums the elements it started with: 3. The C back end iterates
//! the array in place and sums 101. No unit whose loop writes the array it iterates may pass.
#![oracle(rejected)]

use lang::int::{u64, usize};

pub fn sum() -> u64 {
    let mut a = [1u64, 2u64];
    let mut s = 0u64;
    for x in a {
        a[1usize] = 100u64;
        s = s.wrapping_add(x);
    }
    s
}

pub fn main() -> u8 { 0u8 }
