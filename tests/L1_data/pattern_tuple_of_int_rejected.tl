//! A tuple pattern took a `u64` apart and bound a `&u64` from nowhere.
#![oracle(check_err("type-mismatch"))]

use lang::int::{u8, u64};

fn f(x: u64) -> u8 {
    let (a, b) = x;
    let r: &u64 = a;
    if *r == 0u64 { 0u8 } else { 1u8 }
}

pub fn main() -> u8 { 0u8 }
