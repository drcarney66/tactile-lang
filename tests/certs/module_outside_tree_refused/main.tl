//! `hidden.tl` is compiled, since `use crate::..` reaches it, but no `mod` declares it and nothing
//! in it was verified: its false `ensures` passed.
#![oracle(unproved("a file outside the root crate's `mod` tree is not verified"))]

use lang::int::{u8, u64};
use crate::hidden::f;

pub fn main() -> u8 {
    if f() == 1u64 { 0u8 } else { 7u8 }
}
