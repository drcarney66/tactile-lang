//! A `for` loop over a field consumes it: a second loop over it was accepted, so the vector
//! was freed twice.
#![oracle(check_err("use-after-move"))]

use lang::int::{u32, u8, usize};
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;

pub struct S { pub v: Vec<u32> }

pub fn f() -> u32 with Alloc {
    let mut q: Vec<u32> = Vec::new();
    q.push(1u32);
    let s = S { v: q };
    let mut n = 0u32;
    for x in s.v {
        n = n.wrapping_add(x);
    }
    for x in s.v {
        n = n.wrapping_add(x);
    }
    n
}

fn main() -> u8 { 0u8 }
