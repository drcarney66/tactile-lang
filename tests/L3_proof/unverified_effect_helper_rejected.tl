//! A ghost helper of an `effect` is never verified, so its calls' `requires` are not.
#![oracle(unproved("is never verified"))]

use lang::int::{u8, u64};

ghost fn small(x: u64) -> (r: u64)
    requires x < 10u64
    ensures r == x
{ x }
pub effect E {
    fn op();
    ghost fn helper() -> u64 { small(100u64) }
}
pub fn main() -> u8 { 0u8 }
