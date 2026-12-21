//! A false `ensures` on the function that writes: the value does change.
#![oracle(unproved("proof failed for law `inc_safe_post_"))]

use lang::int::{u8, u32};

pub open(pub) fn inc(x: &mut u32, y: &mut u32)
    requires *x <= 10u32 && *y <= 10u32
    ensures *x == *old(x) + 1u32 && *y == *old(y)
{
    *x += 1u32;
    *y += 1u32;
}

pub fn main() -> u8 {
    let mut a = 1u32;
    let mut b = 1u32;
    inc(&mut a, &mut b);
    if a == 2u32 && b == 2u32 { 0u8 } else { 1u8 }
}
