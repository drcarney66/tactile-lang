//! Elements of a signed slice compare as signed values: -1 is not greater than 1.
#![oracle(unproved("unexpressible ensures"))]

use lang::int::{u8, u64, i8, usize};

pub fn f(xs: &[i8]) -> (r: u64)
    requires xs.len() == 2usize && xs.view().index_at(0).cast_unsigned() == 255u8 && xs.view().index_at(1).cast_unsigned() == 1u8
    ensures xs.view().index_at(0) > xs.view().index_at(1)
{ 0u64 }

pub fn main() -> u8 { 0u8 }
