//! A call to a method of a later `impl` checked neither its arguments nor its result.
#![oracle(check_err("type-mismatch"))]

use lang::int::{u8, u32, u64};

struct S {}

fn f() -> (r: u8) {
    let x: u8 = S::big(7u64);
    x
}

impl S {
    fn big(x: u32) -> u64 { 300u64 }
}

pub fn main() -> u8 { 0u8 }
