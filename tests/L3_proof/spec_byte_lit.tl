//! Byte literals keep their value in executable code (they used to be modelled as `true`, so any
//! two of them compared equal).
#![oracle(refuted("distinct.ensures"))]

pub fn distinct() -> (r: bool)
    ensures r
{ b'a' == b'b' }

pub fn main() -> u8 { 0u8 }
