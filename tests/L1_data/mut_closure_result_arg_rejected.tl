//! A closure result that is `&` may not be passed as `&mut`.
#![oracle(check_err("type-mismatch"))]

use lang::int::{u8, u64};

pub struct S { pub n: u64 }

fn set(s: &mut S) { s.n = 5u64; }

fn poke(x: &S) {
    let f = |p: &S| p;
    set(f(x));
}

pub fn main() -> u8 {
    let a = S { n: 0u64 };
    poke(&a);
    if a.n == 5u64 { 0u8 } else { 1u8 }
}
