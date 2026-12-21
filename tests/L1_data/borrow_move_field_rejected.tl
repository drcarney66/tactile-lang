//! Moving a non-`Copy` field out of a struct left the field readable, so it could be moved twice.
#![oracle(check_err("use-after-move"))]

use lang::int::{u32, u8};
use std::alloc::vec::Vec;

struct S { a: Vec<u32> }

fn take(v: Vec<u32>) {}

pub fn f(s: S) {
    take(s.a);
    take(s.a);
}

fn main() -> u8 { 0u8 }
