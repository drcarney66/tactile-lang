//! The `requires` of a dependency's function is not checked where this unit calls it, so the call is
//! refused: `need_big(0)` breaks `requires x > 5`.
#![oracle(unproved("the `requires` of a function outside this unit is not checked: `need_big`"))]

use lang::int::{u8, u64};
use dep::need_big;

pub fn boom() -> u64 { need_big(0u64) }

pub fn main() -> u8 { 0u8 }
