//! An `ensures` of a method of a trait `impl` on a ghost type is proved.
#![oracle(unproved("unable to prove ghost fn `ensures`"))]

use lang::bool::bool;
use lang::int::u8;

pub ghost enum G { A, B }
trait T { fn g(&self) -> bool; }
impl T for G {
    fn g(&self) -> (r: bool) ensures r == true { false }
}
pub fn main() -> u8 { 0u8 }
