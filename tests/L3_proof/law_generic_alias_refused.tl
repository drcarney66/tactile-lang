//! A generic alias's parameters are not the global types of the same names.
#![oracle(unproved("unsupported generic type alias"))]

use lang::int::{u8, u16};
use lang::ghost_num::{Nat, Prop};

pub type T = u8;
pub type Two<T> = (T, T);

pub law bad(x: Two<u16>) ensures x.0 < 256 {}

pub fn main() -> u8 {
    0u8
}
