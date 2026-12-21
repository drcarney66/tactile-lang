//! A local `let r = &a` names `a` through a `&`, so `r.n` is not written.
#![oracle(check_err("assign-through-shared"))]

use lang::int::{u8, u64};

pub struct S { pub n: u64 }

pub fn main() -> u8 {
    let mut a = S { n: 0u64 };
    a.n = 2u64;
    let r = &a;
    r.n = 1u64;
    0u8
}
