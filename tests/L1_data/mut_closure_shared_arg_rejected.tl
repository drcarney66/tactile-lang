//! A `&S` is not passed to a value bound as `FnOnce(&mut S)`.
#![oracle(check_err("type-mismatch"))]

use lang::int::{u8, u64};

pub struct S { pub n: u64 }

fn apply<F: FnOnce(&mut S)>(x: &S, f: F) {
    f(x);
}

pub fn main() -> u8 {
    let a = S { n: 0u64 };
    apply(&a, |p| p.n = 5u64);
    if a.n == 5u64 { 0u8 } else { 1u8 }
}
