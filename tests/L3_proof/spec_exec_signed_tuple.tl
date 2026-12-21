//! Signed values inside a compound result of an executable model fail closed.
#![oracle(unproved("signed values cross an executable call boundary inside a compound type"))]

use lang::int::{i8, u8};

pub open(pub) fn pr() -> (i8, i8) { (255u8.cast_signed(), 1i8) }

pub law p() ensures pr().0 > pr().1 by crush([pr]);

pub fn main() -> u8 { 0u8 }
