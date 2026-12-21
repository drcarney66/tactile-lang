//! A shift amount that may reach the width of the shifted type has no defined value.
#![oracle(unproved("shift amount may reach the width"))]

use lang::int::{u8, u32};

pub law shr_past_width(x: u32) ensures x >> 32u32 == 0u32 by crush;

pub fn main() -> u8 { 0u8 }
