//! A contract may not call a function that can trap: the model gave `inc(255)` the value 256, so
//! a `u8` greater than 255 was proven.
#![oracle(rejected)]

use lang::int::{u8, u64};

pub fn inc(x: u8) -> u8 with trap { x + 1u8 }

pub fn claim() -> (r: u64)
    ensures inc(255u8) > 255u8
{
    0u64
}

pub fn main() -> u8 { 0u8 }
