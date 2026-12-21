//! A guard that writes the scrutinee changed what a later arm bound in the C build, where `v` was
//! 5 while the proof had 1, and the `assert` below passed.
#![oracle(rejected)]

use lang::int::{u8, u64};

pub fn main() -> u8 {
    let mut x = 1u64;
    let v = match x { _ if { x = 5u64; false } => 0u64, a => a };
    assert v == 1u64;
    if v != 1u64 { return 1u8; }
    0u8
}
