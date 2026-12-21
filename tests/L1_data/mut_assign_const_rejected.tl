//! A constant names no storage that an assignment could write.
#![oracle(check_err("assign-immutable"))]

use lang::int::{u8, u64};

pub struct S { pub n: u64 }

const C: S = S { n: 0u64 };

pub fn main() -> u8 {
    C.n = 1u64;
    u8::truncate(C.n)
}
