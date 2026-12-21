//! A law reads `x.clone()` as `x` only where no method of the program's own gives something else:
//! `S`'s inherent `clone` returns another value.
#![oracle(unproved("proof failed for law `l`"))]

use lang::int::u8;

struct S { x: u8 }

impl S { fn clone(&self) -> S { S { x: 0u8 } } }

law l(s: S)
    ensures s.clone().x == s.x
{}

pub fn main() -> u8 { 0u8 }
