//! A recursive specification function cannot return a value outside its result type.
#![oracle(unproved("value may not fit its machine integer type"))]

use lang::ghost_num::Nat;
use lang::int::u8;

pub open(pub) ghost fn big(n: Nat) -> u8
    decreases n
{ if n == 0 { 200u8 } else { (big(n - 1) as Nat) + 100 } }

pub law big_is_300() ensures big(1) as Nat == 300 by crush([big]);

pub fn main() -> u8 { 0u8 }
