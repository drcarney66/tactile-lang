//! A compound assignment through a `&` reference is refused.
#![oracle(check_err("assign-through-shared"))]

use lang::int::{u8, u64};

fn poke(x: &u64)
    requires *x < 10u64
{
    *x += 1u64;
}

pub fn main() -> u8 {
    let a = 0u64;
    poke(&a);
    0u8
}
