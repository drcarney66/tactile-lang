#![oracle(unproved("ambiguous name, cannot be resolved here: one"))]
//! H5: `one` is a `use` alias of `two`, so the law about `one()` is refused, not proven about
//! the local `one`.
use lang::int::{u8, u64};
pub mod m { pub open(pub) ghost fn two() -> lang::int::u64 { 2u64 } }
use crate::m::two as one;

pub open(pub) ghost fn one() -> u64 { 1u64 }

pub law one_is_one()
    ensures one() == 1u64
    by crush([one]);

pub fn main() -> u8 { 0u8 }
