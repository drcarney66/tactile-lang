//! A later argument writes the index of an element passed by `&mut`. The model wrote the result
//! back at the new index, and its bounds check gave `i < 2`; the machine writes the element it
//! borrowed and leaves `i == 100`.
#![oracle(unproved("an index of a place passed by `&mut` changes before it is written back"))]

use lang::int::{u8, u64, usize};

fn zero(i: &mut usize) -> u64 {
    *i = 100usize;
    0u64
}

fn set7(x: &mut u64, y: u64) {
    *x = 7u64;
}

pub fn run() with trap {
    let mut a = [1u64, 1u64];
    let mut i = 0usize;
    set7(&mut a[i], zero(&mut i));
    assert i < 2usize;
}

pub fn main() -> u8 {
    0u8
}
