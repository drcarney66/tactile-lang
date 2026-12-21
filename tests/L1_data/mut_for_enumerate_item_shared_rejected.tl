//! The second part of an `enumerate` item over `iter` is the `&T` of the inner iterator.
#![oracle(check_err("assign-through-shared"))]

use lang::int::{u8, u64, usize};
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;

fn f(v: &Vec<u64>) {
    for (_i, mut x) in v.iter().enumerate() {
        *x = 5u64;
    }
}

pub fn main() -> u8 with Alloc {
    let mut v: Vec<u64> = Vec::new();
    v.push(0u64);
    f(&v);
    if v[0usize] == 5u64 { 0u8 } else { 1u8 }
}
