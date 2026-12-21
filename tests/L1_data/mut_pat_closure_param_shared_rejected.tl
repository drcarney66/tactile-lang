//! A closure parameter pattern under `&mut &` binds as `&`.
#![oracle(check_err("assign-through-shared"))]

use lang::int::{u8, u64};

pub struct S { pub n: u64 }

fn apply<F: FnOnce(&mut &S)>(x: &mut &S, f: F) {
    f(x);
}

pub fn main() -> u8 {
    let a = S { n: 0u64 };
    let mut r = &a;
    apply(&mut r, |S { n }| *n = 5u64);
    if a.n == 5u64 { 0u8 } else { 1u8 }
}
