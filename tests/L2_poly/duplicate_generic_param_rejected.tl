//! Two generic parameters of one name were accepted; the name meant the second.
#![oracle(check_err("duplicate-def"))]

use lang::int::u8;

fn keep<T, T>(a: T) -> T {
    a
}

pub fn main() -> u8 {
    0u8
}
