//! A crate named `std` that is not the toolchain's is refused: its `ensures` are never proven, and
//! `zero` here returns 1, so the `assert` traps.
#![oracle(unproved("only the toolchain's own `std` is trusted, and another answers to that name"))]

use lang::int::{u8, u64};
use std::helpers::zero;

pub fn main() -> u8 {
    let x = zero();
    assert(x == 0u64);
    0u8
}
