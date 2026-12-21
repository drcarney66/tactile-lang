//! A unit on its own does not index what a glob import reaches, so `std`'s `monotonic_ns`, which has
//! no `requires`, stood in for the imported one: `monotonic_ns(0)` divides by zero.
#![oracle(unproved("a glob import may supply a called function, so its `requires` is not checked"))]

use lang::int::{u8, u64};
use certs::glob_requires_refused::dep::m::*;

pub fn boom() -> u64 with World { monotonic_ns(0u64) }

pub fn main() -> u8 { 0u8 }
