//! A ghost function's `ensures` in an inline module is never elaborated.
#![oracle(rejected)]

use lang::int::u8;

mod m {
    pub open(pub) ghost fn one() -> (r: u8)
        ensures r == 0u8
    { 1u8 }
}

pub fn main() -> u8 { 0u8 }
