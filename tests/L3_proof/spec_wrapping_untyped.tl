//! A wrapping operation on an untyped receiver must agree at every width.
#![oracle(unproved("machine operation on a value of unknown width may overflow"))]

use lang::int::{u16, u8};

pub law p() ensures { let y = 3; y == 3u8 && y.wrapping_add(255) == 258u16 } by crush;

pub fn main() -> u8 { 0u8 }
