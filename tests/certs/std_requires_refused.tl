//! The `requires` of a `std` or `lang` function is not checked at the call, so the call is refused:
//! `unwrap` of `Option::None` breaks it.
#![oracle(unproved("the `requires` of a function outside this unit is not checked: `unwrap`"))]

use lang::int::{u8, u64};

pub fn boom(o: Option<u64>) -> u64 { o.unwrap() }

pub fn main() -> u8 { 0u8 }
