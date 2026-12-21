//! A signed result of an executable model is read as its signed value, not its bit pattern.
#![oracle(unproved("proof failed"))]

use lang::int::{i64, i8, u8};

pub open(pub) fn neg_one() -> i8 { 255u8.cast_signed() }

pub law p() ensures neg_one() as i64 == 255i64 by crush([neg_one]);

pub fn main() -> u8 { 0u8 }
