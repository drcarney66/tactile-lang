//! A precondition that casts a signed value to Nat must be defined at the call.
#![oracle(unproved("Int value used as Nat may be negative"))]

use lang::ghost_num::Nat;
use lang::int::{i8, u8};

pub open(pub) ghost fn f(x: i8) -> u8 requires x as Nat == 5 { 0u8 }

pub law p() ensures f(-5i8) == 0u8 by crush([f]);

pub fn main() -> u8 { 0u8 }
