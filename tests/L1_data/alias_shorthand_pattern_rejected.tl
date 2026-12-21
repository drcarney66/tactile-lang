//! `let W { r } = w` binds `r` to the stored reference, so `a` stays borrowed while `r` is live.
//! Shorthand pattern bindings carried no loans, and this proved `out == 5` while the C back end
//! returned 7.
#![oracle(check_err("borrow-conflict"))]

use lang::int::{u8, u64};

pub struct C { pub n: u64 }
pub struct W<'a> { pub r: &'a C }

pub fn f() -> (out: u64)
    ensures out == 5u64
{
    let mut a = C { n: 5u64 };
    let w = W { r: &a };
    let W { r } = w;
    a.n = 7u64;
    r.n
}

pub fn main() -> u8 {
    u8::truncate(f())
}
