//! A constant the machine would trap computing is refused: `255u8 + 1u8` overflows `u8`.
#![oracle(check_err("const-overflow"))]

use lang::int::{u8, u32};

const K: u8 = (255u8 + 1u8) >> 4u32;

pub fn main() -> u8 { K }
