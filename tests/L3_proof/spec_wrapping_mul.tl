//! H12: `wrapping_mul` is multiplication modulo the width.
#![oracle(unproved("proof failed for law `wrap_is_exact`"))]

use lang::ghost_num::Nat;
use lang::int::u8;

pub law wrap_is_exact(x: u8, y: u8) ensures x.wrapping_mul(y) as Nat == (x as Nat) * (y as Nat) by crush;

pub fn main() -> u8 { 0u8 }
