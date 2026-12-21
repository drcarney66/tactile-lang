//! `&mut` of a binding not declared `mut` is refused.
#![oracle(check_err("borrow-mut-immutable"))]

use lang::int::{u8, u64};

fn set(x: &mut u64) {
    *x = 1u64;
}

pub fn main() -> u8 {
    let a = 0u64;
    set(&mut a);
    u8::truncate(a)
}
