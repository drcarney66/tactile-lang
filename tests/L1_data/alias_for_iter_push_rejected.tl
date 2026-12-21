//! A `for` loop's iterator borrows `v` until the loop ends, even where the body no longer uses
//! the element: `push` may move the elements the next iteration reads. This passed.
#![oracle(check_err("borrow-conflict"))]

use lang::int::{u8, u32};
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;

pub fn main() -> u8 with Alloc {
    let mut v: Vec<u32> = Vec::new();
    v.push(0u32);
    let mut r: u32 = 0u32;
    for x in v.iter() {
        r = *x;
        if v.len() < 8usize {
            v.push(1u32);
        }
    }
    u8::truncate(r)
}
