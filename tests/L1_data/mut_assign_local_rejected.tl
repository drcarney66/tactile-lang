//! A binding not declared `mut` is not assigned.
#![oracle(check_err("assign-immutable"))]

use lang::int::{u8, u64};

pub fn main() -> u8 {
    let a = 1u64;
    a = 2u64;
    u8::truncate(a)
}
