//! A ghost associated `const` is never verified, so its calls' `requires` are not.
#![oracle(unproved("is never verified"))]

use lang::int::{u8, u64};

ghost fn small(x: u64) -> (r: u64)
    requires x < 10u64
    ensures r == x
{ x }
pub struct S { pub a: u64 }
impl S { ghost const K: u64 = small(100u64); }
pub fn main() -> u8 { 0u8 }
