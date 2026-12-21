//! A method of `Vec` allocates, called by a function that declares no effects.
#![oracle(check_err("row-outgrows-boundary"))]

use std::alloc::vec::Vec;

pub fn one() -> usize {
    let mut v: Vec<u64> = Vec::new();
    v.push(1u64);
    v.len()
}

fn main() -> u8 { let n = one(); 0u8 }
