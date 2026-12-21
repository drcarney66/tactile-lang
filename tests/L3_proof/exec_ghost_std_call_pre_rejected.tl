//! The `requires` of a library function called in ghost code is not checked, so it is not proven.
#![oracle(unproved("outside this unit is not checked"))]

use lang::int::{u8, u64};
use std::num::ilog2_nat;

fn f() { let ghost y = ilog2_nat(0); }
pub fn main() -> u8 { 0u8 }
