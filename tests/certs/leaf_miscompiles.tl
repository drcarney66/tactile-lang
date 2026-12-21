//! Leaf back-end shapes that once produced wrong code under `verdict=pass`:
//! a checked add clobbering the flags of an earlier compare (`with trap` keeps the check),
//! a parallel-move cycle that must go through the scratch register, and more join parameters
//! than the dead-parameter pass could converge on.
#![oracle(pass)]
#![run(0)]

use lang::int::u64;

pub fn pick_after_add(a: u64, b: u64, x: u64, y: u64) -> u64 with trap {
    let c = a < b;
    let s = x + y;
    if c { s } else { 0u64 }
}

pub fn swaps(a: u64, b: u64, n: u64) -> u64 {
    let mut x: u64 = a;
    let mut y: u64 = b;
    let mut i: u64 = 0u64;
    while i < n
        invariant i <= n
        decreases n - i
    {
        let t = x;
        x = y;
        y = t;
        i = i.wrapping_add(1u64);
    }
    x.wrapping_mul(10u64).wrapping_add(y)
}

pub fn chain(x: u64, c: bool) -> (r: u64)
    ensures r == x
{
    let mut s: u64 = 0u64;
    if c { s = 1u64; }
    if c { s = 2u64; }
    if c { s = 3u64; }
    if c { s = 4u64; }
    if c { s = 5u64; }
    if c { s = 6u64; }
    if c { s = 7u64; }
    if c { s = 8u64; }
    if c { s = 9u64; }
    if c { s = 10u64; }
    if c { s = 11u64; }
    if c { s = 12u64; }
    if c { s = 13u64; }
    if c { s = 14u64; }
    if c { s = 15u64; }
    if c { s = 16u64; }
    if c { s = 17u64; }
    let _z = s;
    x
}

pub fn main() -> u8 with trap {
    if pick_after_add(5u64, 1u64, 2u64, 3u64) != 0u64 { return 1u8; }
    if pick_after_add(1u64, 5u64, 2u64, 3u64) != 5u64 { return 2u8; }
    if swaps(3u64, 4u64, 1u64) != 43u64 { return 3u8; }
    if swaps(3u64, 4u64, 2u64) != 34u64 { return 4u8; }
    if swaps(3u64, 4u64, 5u64) != 43u64 { return 5u8; }
    if chain(100u64, true) != 100u64 { return 6u8; }
    0u8
}
