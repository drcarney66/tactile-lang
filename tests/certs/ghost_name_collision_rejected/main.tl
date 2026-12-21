//! Only one of two ghost `fn`s of one name is verified, so the unit is not proven.
#![oracle(unproved("two ghost items are named `g`"))]

mod a;
mod b;

use lang::int::u8;

pub fn main() -> u8 { 0u8 }
