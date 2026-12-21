//! H11: an executable literal outside its type's range is a type error. Codegen keeps the low bits
//! (here 44) while the verifier kept the written 300, so this contract used to pass.
#![oracle(check_err("int-lit-overflow"))]

use lang::int::u8;

fn widen(x: u8) -> (r: u64)
    ensures r == x as u64
{ x as u64 }

pub fn three_hundred() -> (r: u64)
    ensures r == 300u64
{ widen(300) }

pub fn main() -> u8 { 0u8 }
