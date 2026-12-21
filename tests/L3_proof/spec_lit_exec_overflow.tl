//! H11: an executable literal that does not fit its type is a type error (it used to be silently
//! truncated, here to zero).
#![oracle(check_err("int-lit-overflow"))]

use lang::int::u64;

pub fn truncated() -> (r: u64)
    ensures r == 0u64
{ 18446744073709551616u64 }

pub fn main() -> u8 { 0u8 }
