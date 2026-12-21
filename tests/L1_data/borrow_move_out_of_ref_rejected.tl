//! `*r` used by value moved a non-`Copy` value out from behind `&` while its owner kept it.
#![oracle(check_err("move-out-of-ref"))]

use lang::int::{u32, u8};
use std::alloc::vec::Vec;

pub fn f(v: Vec<u32>) {
    let r = &v;
    let p: Vec<u32> = *r;
}

fn main() -> u8 { 0u8 }
