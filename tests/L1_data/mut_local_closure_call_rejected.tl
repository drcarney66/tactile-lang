//! A local closure that takes `&mut S` is not given a `&S`.
#![oracle(check_err("type-mismatch"))]

use lang::int::{u8, u64};

pub struct S { pub n: u64 }

fn poke(x: &S) {
    let f = |s: &mut S| s.n = 5u64;
    f(x);
}

pub fn main() -> u8 {
    let a = S { n: 0u64 };
    poke(&a);
    if a.n == 5u64 { 0u8 } else { 1u8 }
}
