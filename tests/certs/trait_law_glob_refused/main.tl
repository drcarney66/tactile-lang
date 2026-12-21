//! `zero` in the law of `t::Z` is `dep::m::zero`, which the glob in `t.tl` brings in and which
//! returns 1: an `impl` in another file may not prove it about `u::zero`.
#![oracle(unproved("ambiguous name, cannot be resolved here: zero"))]

use lang::int::u8;
use crate::t::Z;
mod t;
mod u;

pub struct S;

impl Z for S {
    law zero_is_zero(a) by crush([zero]);
}

pub fn main() -> u8 { 0u8 }
