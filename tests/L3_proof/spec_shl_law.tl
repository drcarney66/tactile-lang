//! Shifts wrap at the width of the shifted type.
#![oracle(unproved("proof failed for law `shl_is_exact`"))]

use lang::int::{u8, u32};

pub law shl_is_exact() ensures 200u8 << 1u32 == 400 by decide;

pub fn main() -> u8 { 0u8 }
