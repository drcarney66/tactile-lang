//! A law reads `x.clone()` as `x`, also where an inherent or blanket `impl` of the program gives a
//! primitive a method of the name.
#![oracle(check_err("impl-shadowed"))]

use lang::int::u8;

impl u8 { fn clone(self) -> u8 { 0u8 } }

trait Sat { fn max(self, rhs: u8) -> u8; }
impl<T> Sat for T { fn max(self, rhs: u8) -> u8 { 0u8 } }

law l()
    ensures 7u8.clone() == 7u8
{}

pub fn main() -> u8 { if 7u8.clone() != 7u8 { return 1u8; } 0u8 }
