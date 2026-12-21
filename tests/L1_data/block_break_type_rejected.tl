//! The value of `break 'a v` from a labelled block is typed against the block, not left alone.
#![oracle(check_err("type-mismatch"))]

use lang::int::{u8, u64};
use lang::bool::bool;

fn f(b: bool) -> u8 {
    'a: {
        if b {
            break 'a 300u64;
        }
        1u8
    }
}

pub fn main() -> u8 { 0u8 }
