//! `&mut *x` where `x: &T` would make a `&mut` of what only a `&` reaches.
#![oracle(check_err("borrow-mut-through-shared"))]

use lang::int::{u8, u64};

fn set(x: &mut u64) {
    *x = 1u64;
}

fn poke(x: &u64) {
    set(&mut *x);
}

pub fn main() -> u8 {
    let a = 0u64;
    poke(&a);
    0u8
}
