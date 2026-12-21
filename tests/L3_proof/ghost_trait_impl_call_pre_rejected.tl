//! A ghost method of a trait `impl` is checked like any other ghost code.
#![oracle(unproved("precondition of a specification function call may not hold"))]

use lang::int::{u8, u64};

ghost fn small(x: u64) -> (r: u64)
    requires x < 10u64
    ensures r == x
{ x }
trait T { ghost fn g(&self) -> u64; }
pub struct S { pub a: u64 }
impl T for S {
    ghost fn g(&self) -> u64 { small(100u64) }
}
pub fn main() -> u8 { 0u8 }
