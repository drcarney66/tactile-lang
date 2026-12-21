//! H12: `saturating_sub` clamps at zero.
#![oracle(unproved("proof failed for law `sat_is_exact`"))]

use lang::ghost_num::Int;
use lang::int::{u8, u32};

pub law sat_is_exact(x: u32) requires x < 10u32 ensures x.saturating_sub(10u32) as Int == (x as Int) - 10 by crush;

pub fn main() -> u8 { 0u8 }
