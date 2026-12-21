//! H12: `wrapping_add` wraps at the receiver's width (it used to be an unbounded `Nat` addition).
#![oracle(unproved("proof failed for law `wrap_grows`"))]

use lang::int::u8;

pub law wrap_grows() ensures forall x: u8 { x.wrapping_add(1u8) > x } by crush;

pub fn main() -> u8 { 0u8 }
