//! An underflowing range bound in a quantifier domain is not truncated to zero: the machine
//! subtraction it names traps.
#![oracle(unproved("u8 `-` may trap"))]

use lang::int::u8;

pub law p() ensures forall x in (0u8 - 1u8)..5u8 { x >= 0u8 } by crush([]);

pub fn main() -> u8 { 0u8 }
