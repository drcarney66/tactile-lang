//! A callee imported by a glob is found in its workspace crate, `requires` and all: `std` has a
//! `monotonic_ns` without one, which must not stand in for this one.
#![oracle(unproved("the `requires` of a function outside this unit is not checked: `monotonic_ns`"))]

use lang::int::{u8, u64};
use dep::m::*;

pub fn boom() -> u64 with World { monotonic_ns(0u64) }

pub fn main() -> u8 { 0u8 }
