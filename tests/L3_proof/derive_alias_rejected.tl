//! Later passes know `derive` by name, so an alias of it is refused rather than half read.
#![oracle(check_err("unknown-attribute"))]

use derive::copy::derive as d;
use lang::copy::Copy;
use lang::int::{u64, u8};

#[d(Copy)]
struct S {
    a: u64,
}

pub fn main() -> (code: u8)
    ensures code == 1u8
{
    1u8
}
