//! A generic caller reads only the trait: `T` is `&C` here, but the trait lends its result nothing of
//! `self`, so an `impl` may not either. This verified `run` while the C back end returned false.
#![oracle(check_err("loan-not-in-return-set"))]

use lang::int::{u8, u64};

pub struct C { pub n: u64 }
pub struct S { pub k: C }

pub trait Get<T> {
    fn get(&self) -> T;
    fn bump(&mut self);
}

impl Get<&C> for S {
    fn get(&self) -> &C {
        &self.k
    }
    fn bump(&mut self) {
        self.k.n = 7u64;
    }
}

fn view(c: &C) -> (n: u64)
    ensures n == c.n
{
    c.n
}

fn run<P: Get<&C>>(p: &mut P) -> (r: bool)
    ensures r
{
    let q = p.get();
    let a = view(q);
    p.bump();
    let b = view(q);
    a == b
}

pub fn main() -> u8 {
    let mut s = S { k: C { n: 5u64 } };
    if run(&mut s) { 1u8 } else { 0u8 }
}
