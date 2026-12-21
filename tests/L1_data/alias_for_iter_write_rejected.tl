//! The element of `for x in a.iter()` points into `a`, so `a` cannot be written in the body.
//! This verified, and the C back end then divided by the zero just written.
#![oracle(check_err("borrow-conflict"))]

use lang::int::{u8, u64};

pub fn f() -> u64 {
    let mut a: [u64; 1usize] = [7u64];
    let mut got: u64 = 0u64;
    for x in a.iter() {
        if *x != 0u64 {
            a[0usize] = 0u64;
            got = 100u64 / *x;
        }
    }
    got
}

pub fn main() -> u8 {
    u8::truncate(f())
}
