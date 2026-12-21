//! A method result declared `from v` borrows the argument: `x` cannot change while `p` is live.
//! Method signatures were not registered, so this proved `r == 5` while the C back end
//! returned 7.
#![oracle(check_err("borrow-conflict"))]

use lang::int::{u8, u64};

pub struct C { pub n: u64 }
pub struct S { pub k: u64 }

impl S {
    pub fn pick<'a>(&self, v: &'a C) -> &'a C
        from v
    {
        v
    }
}

pub fn f() -> (r: u64)
    ensures r == 5u64
{
    let mut x = C { n: 5u64 };
    let s = S { k: 0u64 };
    let p = s.pick(&x);
    x.n = 7u64;
    p.n
}

pub fn main() -> u8 {
    u8::truncate(f())
}
