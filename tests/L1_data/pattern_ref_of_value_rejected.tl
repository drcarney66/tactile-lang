//! A `&` pattern on a number bound what it "pointed to", of any type.
#![oracle(check_err("type-mismatch"))]

use lang::int::{u8, u64};

fn f(x: u64) -> u8 {
    let &a = x;
    let r: &u64 = a;
    if *r == 0u64 { 0u8 } else { 1u8 }
}

pub fn main() -> u8 { 0u8 }
