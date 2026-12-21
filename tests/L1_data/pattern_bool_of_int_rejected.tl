//! A `bool` literal pattern was accepted against a `u8`.
#![oracle(check_err("type-mismatch"))]

use lang::int::u8;

fn f(x: u8) -> u8 {
    match x {
        true => 1u8,
        _ => 2u8,
    }
}

pub fn main() -> u8 { 0u8 }
