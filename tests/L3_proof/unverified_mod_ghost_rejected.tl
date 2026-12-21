//! A ghost `fn` of an inline module is never verified, so its calls' `requires` are not.
#![oracle(unproved("is never verified"))]

use lang::int::{u8, u64};

ghost fn small(x: u64) -> (r: u64)
    requires x < 10u64
    ensures r == x
{ x }
mod m {
    pub ghost fn g() -> u64 { crate::small(100u64) }
}
pub fn main() -> u8 { 0u8 }
