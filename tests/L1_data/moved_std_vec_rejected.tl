//! A moved std `Vec` used again in a single file. The borrow pass took a type it could not
//! decide for `Copy`, and this proved `pass`.
#![oracle(rejected)]

use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;

fn eat(v: Vec<u32>) -> u32 {
    1u32
}

fn main() -> u8 with Alloc {
    let a: Vec<u32> = Vec::new();
    let x = eat(a);
    let y = eat(a);
    0u8
}
