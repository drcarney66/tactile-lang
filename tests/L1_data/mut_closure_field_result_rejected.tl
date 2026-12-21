//! A closure in a field returns what its body returns.
#![oracle(check_err("type-mismatch"))]

use lang::int::{u8, u64};

pub struct S { pub n: u64 }

struct W<F> { f: F }

fn poke(x: &S) {
    let w = W { f: |p: &S| p };
    let r: &mut S = (w.f)(x);
    r.n = 5u64;
}

pub fn main() -> u8 {
    let a = S { n: 0u64 };
    poke(&a);
    if a.n == 5u64 { 0u8 } else { 1u8 }
}
