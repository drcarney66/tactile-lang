//! A raw pointer's address is not in its pointee's range.
#![oracle(unproved("unexpressible ensures"))]

use lang::int::{u8, usize};

pub fn f() -> (r: u8)
    ensures forall p: *const u8 { p as usize < 256usize }
{
    0u8
}

pub fn main() -> u8 { 0u8 }
