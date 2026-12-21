//! An imported type that is not `Copy` is moved: a closure's capture of the value refuses the move.
#![oracle(check_err("borrow-conflict"))]

use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;

fn consume(v: Vec<u32>) {}

pub fn main() -> (r: u8) with Alloc {
    let v: Vec<u32> = Vec::new();
    let g = || v.len();
    consume(v);
    if g() == 0usize { 1u8 } else { 0u8 }
}
