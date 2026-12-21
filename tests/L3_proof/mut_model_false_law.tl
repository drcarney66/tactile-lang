//! A false fact about what a `&mut` call leaves behind: `zero` really returns 2.
#![oracle(unproved("proof failed for law `zero`"))]

use lang::int::{u8, u32};

pub open(pub) fn inc(x: &mut u32)
    requires *x <= 10u32
    ensures *x == *old(x) + 1u32
{
    *x += 1u32;
}

pub open(pub) fn use_inc(a: u32) -> (r: u32)
    requires a <= 5u32
    ensures r <= 7u32
{
    let mut x = a;
    inc(&mut x);
    inc(&mut x);
    x
}

pub law zero() ensures use_inc(0u32) == 3u32 by crush([use_inc, inc]);

pub fn main() -> u8 { if use_inc(0u32) == 2u32 { 0u8 } else { 1u8 } }
