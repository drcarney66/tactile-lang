//! An unannotated fold accumulator has the type of its initial value.
#![oracle(unproved("value may not fit its machine integer type"))]

use lang::int::u8;
use lang::seq::Seq;

pub law bad()
    ensures Seq::empty().push(200u8).push(100u8).fold(0u8, |acc, x| acc + x) == 300
    by crush([]);

pub fn main() -> u8 { 0u8 }
