//! No `Byte` is 300.
#![oracle(unproved("proof failed for law `f`"))]

use lang::int::{u8, u64};

pub type Byte = u8;

pub fn f(n: u64) -> (r: u8)
    requires n == 300u64
    ensures exists x: Byte { x as u64 == 300u64 }
{
    0u8
}

pub fn main() -> u8 { 0u8 }
