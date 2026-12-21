//! A `&self` method borrows its result from `self` alone unless it says otherwise: returning
//! another argument, even through a generic that takes the reference by value, needs `from`.
#![oracle(check_err("loan-not-in-return-set"))]

use lang::int::{u8, u64};

pub struct C { pub n: u64 }
pub struct S { pub k: C }

fn id<T>(x: T) -> T {
    x
}

impl S {
    pub fn pick(&self, p: &C) -> &C {
        id(p)
    }
}

pub fn f() -> (r: u64)
    ensures r == 5u64
{
    let s = S { k: C { n: 1u64 } };
    let mut x = C { n: 5u64 };
    let p = s.pick(&x);
    x.n = 7u64;
    p.n
}

pub fn main() -> u8 {
    u8::truncate(f())
}
