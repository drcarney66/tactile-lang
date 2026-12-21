//! A closure stored in a wider function field keeps the type of its parameter: 300 is no `u8`.
#![oracle(unproved("value may not fit its machine integer type"))]

use lang::ghost_num::Nat;
use lang::int::u8;

pub struct F { pub c: ghost fn(Nat) -> Nat }

pub law p() ensures { let s = F { c: |x: u8| (x as u8) as Nat }; (s.c)(300) } == 300 by crush;

pub fn main() -> u8 { 0u8 }
