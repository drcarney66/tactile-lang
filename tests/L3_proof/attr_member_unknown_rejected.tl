//! An unknown attribute on an `impl` member is refused too.
#![oracle(check_err("unknown-attribute"))]

use lang::int::{u64, u8};

struct S {
    n: u64,
}

impl S {
    #[ensure(r == 1u64)]
    fn one(&self) -> (r: u64) {
        2u64
    }
}

pub fn main() -> u8 {
    let s = S { n: 0u64 };
    if s.one() == 1u64 { 0u8 } else { 1u8 }
}
