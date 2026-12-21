//! `&mut &T` lets `x` be rebound, but not what it names: the write goes through a `&`.
#![oracle(check_err("assign-through-shared"))]

use lang::int::{u8, u64};

pub struct S { pub n: u64 }

fn poke(x: &mut &S) {
    x.n = 1u64;
}

pub fn main() -> u8 {
    let s = S { n: 0u64 };
    let mut r = &s;
    poke(&mut r);
    0u8
}
