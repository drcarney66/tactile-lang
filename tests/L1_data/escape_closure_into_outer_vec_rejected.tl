//! A closure holds what it captured by reference, so a `Vec` made outside a loop may not keep one
//! that captured a local of an iteration.
#![oracle(check_err("escaping-local-loan"))]

use lang::int::{u8, u64};
use std::alloc::vec::Vec;
use std::alloc::alloc::Alloc;

fn f(n: u64) -> u64 with Alloc + trap {
    let mut v = Vec::new();
    for i in 0u64..n {
        let a = i;
        v.push(|| a);
    }
    n
}

pub fn main() -> u8 { 0u8 }
