//! Compiled code casts a reference's address, while contracts see the referent. The cast is refused.
#![oracle(check_err("invalid-cast"))]

pub fn low(x: &u32) -> (r: u32)
    ensures r == *x
{ x as u32 }

pub fn main() -> u8 { 0u8 }
