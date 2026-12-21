//! Nothing reads `linear` on a function, so it is refused.
#![oracle(check_err("misplaced-modifier"))]

use lang::int::{u64, u8};

linear fn f() -> u64 {
    7u64
}

pub fn main() -> (code: u8) {
    u8::truncate(f())
}
