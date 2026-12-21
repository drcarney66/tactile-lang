//! A false `ensures`. `tlc --leaves` proves nothing, so it must not report a pass for this file
//! (check `unit.refuse.cli.leaves_unverified`).
#![oracle(refuted("f.ensures"))]

use lang::int::{u8, u32};

pub fn f(x: u32) -> (r: u32)
    ensures r == 1u32
{
    x
}

pub fn main() -> u8 { 0u8 }
