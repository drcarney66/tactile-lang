//! Front-end negative oracle: a trait `impl` function called through its type's path resolves to
//! no code.
#![oracle(unproved("calls by type path that resolve to no code are not supported"))]

use lang::int::u64;

pub trait Make { fn make() -> u64; }

pub struct S;

impl Make for S {
    fn make() -> u64 { 5u64 }
}

pub fn main() -> (r: u64) {
    S::make()
}
