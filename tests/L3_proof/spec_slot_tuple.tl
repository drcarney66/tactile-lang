//! A tuple element of machine type must fit it, also in a call argument.
#![oracle(unproved("value may not fit its machine integer type"))]

use lang::ghost_num::Nat;
use lang::int::u8;

pub open(pub) ghost fn second(p: (u8, u8)) -> Nat { p.1 as Nat }

pub law tuple_holds_300() ensures second((0u8, (200u8 as Nat) + 100)) == 300 by crush([second]);

pub fn main() -> u8 { 0u8 }
