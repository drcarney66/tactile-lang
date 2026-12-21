//! `Vec::push` through `&Vec<T>` would push onto a copy of the header.
#![oracle(check_err("borrow-mut-through-shared"))]

use lang::int::{u8, u64};
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;

fn poke(v: &Vec<u64>) with Alloc {
    v.push(1u64);
}

pub fn main() -> u8 with Alloc {
    let v: Vec<u64> = Vec::new();
    poke(&v);
    0u8
}
