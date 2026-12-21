//! `S::k` is declared in an `impl` of an alias of `S`, so its `requires` is found there, and the
//! `k` of an unrelated trait must not stand in for it.
#![oracle(unproved("the `requires` of a function outside this unit is not checked: `S::k`"))]

use lang::int::{u8, u64};
use dep::m::S;

pub trait Unrelated { fn k(x: u64) -> u64; }

pub fn boom() -> u64 { S::k(0u64) }

pub fn main() -> u8 { 0u8 }
