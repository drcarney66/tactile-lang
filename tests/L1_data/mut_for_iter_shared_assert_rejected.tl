//! A write through an item of `iter` would falsify the assertion after the loop.
#![oracle(check_err("assign-through-shared"))]

use lang::int::{u8, u64, usize};

fn f(v: &[u64; 2]) {
    for mut x in v.iter() {
        *x = 5u64;
    }
}

pub fn main() -> u8 {
    let a = [0u64; 2];
    f(&a);
    assert(a[0usize] == 0u64);
    if a[0usize] == 0u64 { 0u8 } else { 1u8 }
}
