//! No proposition states that a bound function takes and returns machine values, so the binder is
//! refused.
#![oracle(unproved("the range of a bound variable cannot be stated"))]

use lang::ghost_num::{Nat, Prop};
use lang::int::u8;

pub law from(q: ghost fn(u8) -> u8) requires q(0) > 300 ensures exists f: ghost fn(u8) -> u8 { f(0) > 300 } {}

pub law bad() ensures exists f: ghost fn(u8) -> u8 { f(0) > 300 } {
    from(|x: u8| 301);
}

pub fn main() -> u8 {
    0u8
}
