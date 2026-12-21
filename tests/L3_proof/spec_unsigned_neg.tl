//! Unary `-` on an unsigned value has no Core0 form. The exec model used to drop the negation, so
//! `r == x` passed while the compiled program computes `0 - x`.
#![oracle(check_err("t12-invalid-unop-type"))]

pub fn negate(x: u64) -> (r: u64)
    ensures r == x
{ -x }

pub fn main() -> u8 { 0u8 }
