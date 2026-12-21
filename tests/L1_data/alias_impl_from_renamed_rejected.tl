//! The `impl` writes the same `from a` as its trait, but its `a` is another parameter: generic callers
//! lend the one the trait names, so the body may return only that one.
#![oracle(check_err("loan-not-in-return-set"))]

use lang::int::{u8, u64};

pub struct C { pub n: u64 }
pub struct S { pub k: C }

pub trait Pick {
    fn pick(&self, a: &C, bb: &C) -> &C from a;
}

impl Pick for S {
    fn pick(&self, cc: &C, a: &C) -> &C from a {
        a
    }
}

fn run<P: Pick>(p: &P) -> (r: u64)
    ensures r == 5u64
{
    let w = C { n: 1u64 };
    let mut x = C { n: 5u64 };
    let q = p.pick(&w, &x);
    x.n = 7u64;
    q.n
}

pub fn main() -> u8 {
    let s = S { k: C { n: 1u64 } };
    u8::truncate(run(&s))
}
