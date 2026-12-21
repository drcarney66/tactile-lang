//! `narrow` and `truncate` are conversions only on primitive (or generic) types: a function of a
//! struct or module with either name is that function.
#![oracle(pass)]
#![run(18)]

use lang::int::u64;

pub struct S;

impl S {
    pub fn truncate(x: u64) -> (r: u64)
        ensures r == 7u64
    { 7u64 }
}

mod helper {
    pub fn narrow(x: u64) -> u64 { 11u64 }
}

pub fn main() -> (r: u64) {
    S::truncate(3u64).wrapping_add(helper::narrow(4u64))
}
