//! Front-end negative oracle: an associated constant must be declared by the type it is named on.
#![oracle(check_err("unknown-name"))]

use lang::int::u64;

struct S { a: u64 }

impl S {
    const LIMIT: u64 = 7u64;
}

pub fn main() -> (r: u64) {
    S::MISSING
}
