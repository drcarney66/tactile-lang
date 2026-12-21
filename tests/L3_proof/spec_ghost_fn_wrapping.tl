//! H12: wrapping operations inside a `ghost fn` keep the width of their operands.
#![oracle(unproved("proof failed for law `bumped_grows`"))]

use lang::int::u8;

pub open(pub) ghost fn bumped(x: u8) -> u8 { x.wrapping_add(1u8) }
pub law bumped_grows(x: u8) ensures bumped(x) > x by crush;

pub fn main() -> u8 { 0u8 }
