//! `let S { n } = &mut r` for `r: &S` binds `n` as `&`.
#![oracle(check_err("assign-through-shared"))]

use lang::int::{u8, u64};

pub struct S { pub n: u64 }

pub fn main() -> u8 {
    let x = S { n: 0u64 };
    let mut r = &x;
    let S { n } = &mut r;
    *n = 5u64;
    if x.n == 5u64 { 0u8 } else { 1u8 }
}
