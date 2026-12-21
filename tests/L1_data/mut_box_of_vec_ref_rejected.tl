//! An element of the `Vec` a `Box<&Vec<T>>` points to is behind a `&`.
#![oracle(check_err("assign-through-shared"))]

use lang::int::{u8, u64, usize};
use std::alloc::alloc::Alloc;
use std::alloc::box::Box;
use std::alloc::vec::Vec;

fn poke(b: &mut Box<&Vec<u64>>) {
    b[0usize] = 5u64;
}

pub fn main() -> u8 with Alloc {
    let mut v: Vec<u64> = Vec::new();
    v.push(0u64);
    let w = v;
    let mut b: Box<&Vec<u64>> = Box::new(&w);
    poke(&mut b);
    if w[0usize] == 5u64 { 0u8 } else { 1u8 }
}
