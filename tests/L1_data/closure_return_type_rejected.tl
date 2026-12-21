//! A `return` in a closure with an inferred return type agrees with the closure's body.
#![oracle(check_err("type-mismatch"))]

use lang::int::{u8, u64};

fn f() {
    let g = |x: u8| {
        if x > 0u8 {
            return 300u64;
        }
        x
    };
}

pub fn main() -> u8 { 0u8 }
