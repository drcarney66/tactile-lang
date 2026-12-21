//! A trait's default method body is borrow checked like any other.
#![oracle(check_err("borrow-conflict"))]

use lang::int::{u8, u64};

pub struct C { pub n: u64 }
pub struct S { pub k: u64 }

trait T {
    fn f(&self) -> (r: u64)
        ensures r == 5u64
    {
        let mut x = C { n: 5u64 };
        let p = &x;
        x.n = 7u64;
        p.n
    }
}

impl T for S {}

pub fn main() -> u8 {
    let s = S { k: 0u64 };
    u8::truncate(s.f())
}
