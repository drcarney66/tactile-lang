//! A variant pattern on a number read the variant's payload out of it.
#![oracle(check_err("type-mismatch"))]

use lang::int::{u8, u64};

enum E { P(&u64), Q }

fn f(x: u64) -> u8 {
    match x {
        E::P(p) => if *p == 0u64 { 0u8 } else { 1u8 },
        _ => 2u8,
    }
}

pub fn main() -> u8 { 0u8 }
