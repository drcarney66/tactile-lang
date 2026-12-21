//! Casting an `Int` to `Nat` requires it to be nonnegative.
#![oracle(unproved("may be negative"))]

use lang::ghost_num::{Int, Nat};
use lang::int::u8;

pub law int_nat_roundtrip(a: Int) ensures (a as Nat) as Int == a by crush;

pub fn main() -> u8 { 0u8 }
