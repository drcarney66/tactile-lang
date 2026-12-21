//! A literal pattern of one integer type was accepted against another: its suffix was
//! never looked at.
#![oracle(check_err("type-mismatch"))]

use lang::int::{u8, u64};

fn f(x: u8) -> u8 {
    match x {
        3u64 => 1u8,
        _ => 2u8,
    }
}

pub fn main() -> u8 { 0u8 }
