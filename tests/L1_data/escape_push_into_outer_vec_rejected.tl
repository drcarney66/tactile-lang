//! A `Vec` made outside a loop may not keep references into an iteration.
#![oracle(check_err("escaping-local-loan"))]

use lang::int::{u8, u64};
use std::alloc::vec::Vec;
use std::alloc::alloc::Alloc;

fn f(n: u64) -> u64 with Alloc + div + trap {
    let mut v: Vec<&u64> = Vec::new();
    let mut i = 0u64;
    while i < n decreases n - i {
        let t = i;
        v.push(&t);
        i += 1u64;
    }
    0u64
}

pub fn main() -> u8 { 0u8 }
