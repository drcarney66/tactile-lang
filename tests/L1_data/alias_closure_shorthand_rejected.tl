//! A closure that uses `r` only as a shorthand field still captures it, so `a` stays borrowed
//! through `r` while `g` is live.
#![oracle(check_err("borrow-conflict"))]

use lang::int::{u8, u64};

pub struct C { pub n: u64 }
pub struct W<'a> { pub r: &'a C }

pub fn main() -> u8 {
    let mut a = C { n: 5u64 };
    let r = &a;
    let g = |y: u64| -> u64 { let w = W { r }; w.r.n };
    a.n = 7u64;
    u8::truncate(g(0u64))
}
