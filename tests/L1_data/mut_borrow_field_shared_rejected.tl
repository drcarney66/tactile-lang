//! `&mut x.n` where `x: &S` is refused.
#![oracle(check_err("borrow-mut-through-shared"))]

use lang::int::{u8, u64};

pub struct S { pub n: u64 }

fn set(x: &mut u64) {
    *x = 1u64;
}

fn poke(x: &S) {
    set(&mut x.n);
}

pub fn main() -> u8 {
    let s = S { n: 0u64 };
    poke(&s);
    0u8
}
