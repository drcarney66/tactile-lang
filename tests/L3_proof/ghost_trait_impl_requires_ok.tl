//! A ghost method of a trait `impl` is checked under its own `requires`.
#![oracle(pass)]

use lang::int::{u8, u64};

ghost fn small(x: u64) -> (r: u64)
    requires x < 10u64
    ensures r == x
{ x }
trait T { ghost fn g(&self) -> u64; }
pub struct S { pub a: u64 }
impl T for S {
    ghost fn g(&self) -> u64 requires self.a < 10u64 { small(self.a) }
}
pub fn main() -> u8 { 0u8 }
