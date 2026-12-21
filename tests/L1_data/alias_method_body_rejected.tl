//! A method body is borrow checked: `p` still borrows `x` when `x.n` is written. Method bodies
//! were not checked, and this proved `r == 5` while the C back end returned 7.
#![oracle(check_err("borrow-conflict"))]

use lang::int::{u8, u64};

pub struct C { pub n: u64 }
pub struct S { pub k: u64 }

impl S {
    pub fn f() -> (r: u64)
        ensures r == 5u64
    {
        let mut x = C { n: 5u64 };
        let p = &x;
        x.n = 7u64;
        p.n
    }
}

pub fn main() -> u8 {
    u8::truncate(S::f())
}
