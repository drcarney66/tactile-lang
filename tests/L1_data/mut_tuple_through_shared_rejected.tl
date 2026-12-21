//! A write of a tuple field through a `&` reference is refused.
#![oracle(check_err("assign-through-shared"))]

use lang::int::{u8, u64};

fn poke(x: &(u64, u64)) {
    x.0 = 1u64;
}

pub fn main() -> u8 {
    let t = (0u64, 0u64);
    poke(&t);
    0u8
}
