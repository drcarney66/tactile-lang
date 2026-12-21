//! A field of an item of a slice's `iter` is not written.
#![oracle(check_err("assign-through-shared"))]

use lang::int::{u8, u64, usize};

pub struct S { pub n: u64 }

fn f(v: &[S]) {
    for mut s in v.iter() {
        s.n = 5u64;
    }
}

pub fn main() -> u8 {
    let a = [S { n: 0u64 }];
    f(&a);
    if a[0usize].n == 5u64 { 0u8 } else { 1u8 }
}
