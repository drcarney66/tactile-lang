//! A field of an item of `iter` is behind the item's `&`.
#![oracle(check_err("assign-through-shared"))]

use lang::int::{u8, u64, usize};
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;

fn f(v: &Vec<(u64, u64)>) {
    for mut t in v.iter() {
        t.0 = 5u64;
    }
}

pub fn main() -> u8 with Alloc {
    let mut v: Vec<(u64, u64)> = Vec::new();
    v.push((0u64, 0u64));
    f(&v);
    if v[0usize].0 == 5u64 { 0u8 } else { 1u8 }
}
