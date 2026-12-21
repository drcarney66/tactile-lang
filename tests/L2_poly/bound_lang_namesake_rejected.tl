//! A trait of the program's own named like a `lang` trait does not meet a bound on it: `W` owns a
//! `Vec`, and copying it would give two owners of one buffer.
#![oracle(check_err("trait-bound-unsatisfied"))]

use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;

pub mod own {
    pub trait Copy {}
}

pub struct W { pub v: Vec<u32> }
impl own::Copy for W {}

fn dup<T: Copy>(x: T) -> (T, T) { (x, x) }

pub fn main() -> u8 with Alloc {
    let mut v: Vec<u32> = Vec::new();
    v.push(1u32);
    let p = dup(W { v });
    0u8
}
