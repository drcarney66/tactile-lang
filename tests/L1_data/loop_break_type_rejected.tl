//! A `loop`'s `break` value was never typed, so a `bool` could hold 2.
#![oracle(check_err("type-mismatch"))]

use lang::int::u8;
use lang::bool::bool;

fn f() -> (r: bool) with div {
    loop {
        break 2u8;
    }
}

pub fn main() -> u8 { 0u8 }
