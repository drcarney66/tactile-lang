//! `f` here is `dep::m::f`, which the glob brings in and which returns 2; `u::f` is not imported.
#![oracle(unproved("ambiguous name, cannot be resolved here: f"))]

use lang::int::{u8, u64};
use dep::m::*;
mod u;

pub law f_is_one() ensures f() == 1u64 by crush([f]);

pub fn main() -> u8 { 0u8 }
