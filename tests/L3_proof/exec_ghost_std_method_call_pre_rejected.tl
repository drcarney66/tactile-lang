//! The `requires` of a slice method called in ghost code is not checked, so it is not proven.
#![oracle(unproved("outside this unit is not checked: `sub_slice`"))]

use lang::int::{u8, usize};

fn f(s: &[u8]) { let ghost t = s.sub_slice(5usize, 100usize); }

pub fn main() -> u8 { 0u8 }
