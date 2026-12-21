//! A `for` over what has no known item is refused, not typed as anything.
#![oracle(check_err("for-item-unknown"))]

use lang::int::{u8, u64, usize};
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;

fn f(v: &mut Vec<u64>) {
    for x in v.iter_mut() {
        *x = 5u64;
    }
}

pub fn main() -> u8 with Alloc {
    let mut v: Vec<u64> = Vec::new();
    v.push(0u64);
    f(&mut v);
    if v[0usize] == 5u64 { 0u8 } else { 1u8 }
}
