//! `zero` in the law of `dep::m::Z` is `dep`'s, which returns 1, so the law is false there: an `impl`
//! here may not prove it about `u::zero`.
#![oracle(unproved("a law of another crate's trait names `zero`, which this unit also declares"))]

use lang::int::u8;
use dep::m::Z;
mod u;

pub struct S;

impl Z for S {
    law zero_is_zero(a) by crush([zero]);
}

pub fn main() -> u8 { 0u8 }
