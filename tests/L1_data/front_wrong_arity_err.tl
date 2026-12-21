//! Front-end negative oracle: a call must pass as many arguments as the function declares.
#![oracle(check_err("wrong-arity"))]

use lang::int::u64;

fn add(a: u64, b: u64) -> (r: u64) {
    a.wrapping_add(b)
}

pub fn main() -> (r: u64) {
    add(1u64, 2u64, 3u64)
}
