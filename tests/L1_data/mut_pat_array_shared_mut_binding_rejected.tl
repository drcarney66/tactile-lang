//! `mut a` in an array pattern under `&` is still a `&` to the element.
#![oracle(check_err("assign-through-shared"))]

use lang::int::{u8, u64, usize};

pub struct S { pub n: u64 }

fn f(s: &[S; 1]) {
    match s {
        [mut a] => a.n = 5u64,
    }
}

pub fn main() -> u8 {
    let x = [S { n: 0u64 }];
    f(&x);
    if x[0usize].n == 5u64 { 0u8 } else { 1u8 }
}
