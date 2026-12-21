//! A std `Vec` pushed to while the slice `as_slice` returned still borrows it, in a single file. The
//! file alone does not say that the result borrows the receiver, and this proved `pass`.
#![oracle(check_err("borrow-conflict"))]

use lang::int::{u8, u32, usize};
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;

pub fn f() -> (n: usize) with Alloc {
    let mut v: Vec<u32> = Vec::new();
    v.push(1u32);
    let s = v.as_slice();
    v.push(2u32);
    s.len()
}

fn main() -> u8 with Alloc {
    if f() == 1usize { 0u8 } else { 1u8 }
}
