//! A law in an inline module is never elaborated, so the unit is refused: `one()` is 1.
#![oracle(rejected)]

use lang::int::u8;

mod m {
    pub open(pub) fn one() -> u8 { 1u8 }
    pub law one_is_zero() ensures one() == 0u8 by crush([one]);
}

pub fn main() -> u8 { 0u8 }
