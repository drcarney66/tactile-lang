//! `a::f` is `dep::m::f`, re-exported: a law may not take it for this crate's `u::f`.
#![oracle(unproved("ambiguous name, cannot be resolved here: f"))]

use lang::int::{u8, u64};
mod u;
mod a { pub use dep::m::f; }

pub law f_is_one() ensures a::f() == 1u64 by crush([a::f]);

pub fn main() -> u8 { 0u8 }
