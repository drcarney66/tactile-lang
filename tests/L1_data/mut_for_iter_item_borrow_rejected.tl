//! An item of `iter` is not borrowed `&mut`.
#![oracle(check_err("borrow-mut-through-shared"))]

use lang::int::{u8, u64, usize};
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;

fn bump(n: &mut u64) { *n = 5u64; }

fn f(v: &Vec<u64>) {
    for mut x in v.iter() {
        bump(&mut *x);
    }
}

pub fn main() -> u8 with Alloc {
    let mut v: Vec<u64> = Vec::new();
    v.push(0u64);
    f(&v);
    if v[0usize] == 5u64 { 0u8 } else { 1u8 }
}
