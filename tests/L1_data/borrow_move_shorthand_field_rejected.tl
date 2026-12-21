//! A shorthand struct field `S { a }` did not check whether `a` had been moved.
#![oracle(check_err("use-after-move"))]

use lang::int::{u32, u8};
use std::alloc::vec::Vec;

struct S { a: Vec<u32> }

fn take(v: Vec<u32>) {}

pub fn f(a: Vec<u32>) -> S {
    take(a);
    S { a }
}

fn main() -> u8 { 0u8 }
