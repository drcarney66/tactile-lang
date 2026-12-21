//! A `&mut` function with a loop has no model yet, so a law cannot use a caller of it.
#![oracle(unproved("executable fn not elaborated from Core0: use_down"))]

use lang::int::{u8, u32};

pub open(pub) fn down(x: &mut u32)
    ensures *x == 0u32
{
    while *x > 0u32
        decreases *x
    {
        *x -= 1u32;
    }
}

pub open(pub) fn use_down() -> (r: u32)
    ensures r == 0u32
{
    let mut n = 3u32;
    down(&mut n);
    n
}

pub law zero() ensures use_down() == 0u32 by crush([use_down, down]);

pub fn main() -> u8 { if use_down() == 0u32 { 0u8 } else { 1u8 } }
