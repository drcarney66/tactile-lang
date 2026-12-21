//! H12: `saturating_add` clamps at the type's maximum.
#![oracle(unproved("proof failed for law `sat_grows`"))]

use lang::int::u8;

pub law sat_grows(x: u8) ensures x.saturating_add(1u8) > x by crush;

pub fn main() -> u8 { 0u8 }
