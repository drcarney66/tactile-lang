//! `*b` on a `Box` was an open type rather than the box's target.
#![oracle(check_err("type-mismatch"))]

use lang::int::{u8, u64};
use lang::bool::bool;
use std::alloc::box::Box;

fn f(b: Box<u64>) -> bool {
    let r: bool = *b;
    r
}

pub fn main() -> u8 { 0u8 }
