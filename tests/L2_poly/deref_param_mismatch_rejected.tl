//! `*x` of a type parameter was an open type, so a `T` could be taken for a `bool`.
#![oracle(check_err("type-mismatch"))]

use lang::int::u8;
use lang::bool::bool;

fn f<T>(x: T) -> bool {
    let r: bool = *x;
    r
}

pub fn main() -> u8 { 0u8 }
