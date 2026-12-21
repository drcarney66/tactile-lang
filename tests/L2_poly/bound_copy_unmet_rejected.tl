//! `dup` copies its argument, so `T: Copy` must hold where it is called: `W` owns a `Vec`, and
//! copying it would give two owners of one buffer.
#![oracle(check_err("trait-bound-unsatisfied"))]

use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;

pub struct W { pub v: Vec<u32> }

fn dup<T: Copy>(x: T) -> (T, T) { (x, x) }

pub fn main() -> u8 with Alloc {
    let mut v: Vec<u32> = Vec::new();
    v.push(1u32);
    let p = dup(W { v });
    0u8
}
