//! A branch on a literal must test that literal: the verified leaf back end once rotated a
//! literal-bound `while` into `cbz xzr` and skipped the loop.
#![oracle(pass)]
#![run(0)]

use lang::int::{u64, usize};

pub fn last_of_five(x: &[u64]) -> u64
    requires x.len() == 5usize
{
    let mut i: usize = 0usize;
    let mut s: u64 = 0u64;
    while i < 5usize
        invariant i <= 5usize
        decreases 5usize - i
    {
        s = x[i];
        i += 1usize;
    }
    s
}

pub fn count_from_three(n: u64) -> u64 {
    let mut i: u64 = 0u64;
    while i < 3u64
        invariant i <= 3u64
        decreases 3u64 - i
    {
        i = i.wrapping_add(1u64);
    }
    i.wrapping_add(n)
}

pub fn once(x: u64) -> u64 {
    let mut go = true;
    let mut r: u64 = x;
    let mut fuel: u64 = 1u64;
    while go
        invariant fuel <= 1u64
        invariant go ==> fuel == 1u64
        decreases fuel
    {
        r = r.wrapping_add(100u64);
        go = false;
        fuel = 0u64;
    }
    r
}

pub fn pick(x: u64) -> u64 {
    if true { x } else { 7u64 }
}

pub fn main() -> u8 {
    let a: [u64; 5] = [1000u64, 1001u64, 1002u64, 1003u64, 1004u64];
    if last_of_five(&a) != 1004u64 { return 1u8; }
    if count_from_three(10u64) != 13u64 { return 2u8; }
    if once(5u64) != 105u64 { return 3u8; }
    if pick(3u64) != 3u64 { return 4u8; }
    0u8
}
