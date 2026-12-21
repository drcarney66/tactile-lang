//! A closure returning a captured `&` gives a `&`.
#![oracle(check_err("type-mismatch"))]

use lang::int::{u8, u64};

pub struct S { pub n: u64 }

fn poke(x: &S) {
    let f = || x;
    let r: &mut S = f();
    r.n = 5u64;
}

pub fn main() -> u8 {
    let a = S { n: 0u64 };
    poke(&a);
    if a.n == 5u64 { 0u8 } else { 1u8 }
}
