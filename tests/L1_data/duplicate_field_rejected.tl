//! Two fields of one name were accepted; a read took the second.
#![oracle(check_err("duplicate-def"))]

use lang::int::{u8, u64};

struct S {
    x: u64,
    x: u64,
}

fn get(s: &S) -> u64 {
    s.x
}

pub fn main() -> u8 {
    0u8
}
