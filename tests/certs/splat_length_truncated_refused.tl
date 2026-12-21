//! `ArrSplat` holds a `u32`, so this splat's model length was 4294967297 mod 2^32 and `n == 1`
//! was proved. A zero-size element keeps the array out of the layout limits.
#![oracle(unproved("repeating a value 2^32 or more times"))]

use lang::int::{u8, usize};

pub fn main() -> u8 {
    let a = [(); 4294967297usize];
    let n = a.len();
    assert n == 1usize;
    if n == 1usize { 0u8 } else { 1u8 }
}
