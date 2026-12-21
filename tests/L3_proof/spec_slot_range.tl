//! A value flowing into a machine-typed slot (here through field shorthand) must fit it.
#![oracle(unproved("value may not fit its machine integer type"))]

use lang::ghost_num::Nat;
use lang::int::u8;

pub struct Byte { pub x: u8 }

pub open(pub) ghost fn byte(x: Nat) -> Byte { Byte { x } }

pub law byte_holds_300() ensures byte(300).x as Nat == 300 by decide;

pub fn main() -> u8 { 0u8 }
