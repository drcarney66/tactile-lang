//! `W { r }` stores `r`, so `a` stays borrowed while `w` is live. Shorthand fields did not count as
//! uses or carry loans, and this proved `out == 5` while the C back end returned 7.
#![oracle(check_err("borrow-conflict"))]

use lang::int::{u8, u64};

pub struct C { pub n: u64 }
pub struct W<'a> { pub r: &'a C }

pub fn f() -> (out: u64)
    ensures out == 5u64
{
    let mut a = C { n: 5u64 };
    let r = &a;
    let w = W { r };
    a.n = 7u64;
    w.r.n
}

pub fn main() -> u8 {
    u8::truncate(f())
}
