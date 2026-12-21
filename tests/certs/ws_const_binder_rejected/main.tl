//! A parameter named like a constant another file declares would be read as the constant.
//! alone: check_err unknown-name
#![oracle(check_err("shadows-constant"))]

use crate::helper::SEVEN;
use lang::int::{u64, u8};

mod helper;

fn f(SEVEN: u64) -> (r: u64)
    ensures r == SEVEN
{
    SEVEN
}

pub fn main() -> (code: u8)
    ensures code == 7u8
{
    u8::truncate(f(3u64))
}
