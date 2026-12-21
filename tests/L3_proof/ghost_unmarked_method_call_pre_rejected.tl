//! A method of a ghost type's `impl` not marked `ghost` is checked like the marked ones.
#![oracle(unproved("precondition of a specification function call may not hold"))]

use lang::int::{u8, u64};

ghost fn small(x: u64) -> (r: u64)
    requires x < 10u64
    ensures r == x
{ x }

pub ghost enum G { A, B }
impl G {
    fn f(self) -> u64 { small(100u64) }
}

pub fn main() -> u8 { 0u8 }
