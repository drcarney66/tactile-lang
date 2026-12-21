//! The blanket `impl` is declared after `dep`'s `S`, whose inherent `ans` the back ends would run
//! for `f::<S>`.
//! alone: check_err row-outgrows-boundary
#![oracle(check_err("impl-shadowed"))]

use lang::int::u8;
use dep::m::{make, S};

pub trait Answer {
    fn ans(&self) -> u8;
}

impl<T> Answer for T {
    fn ans(&self) -> u8 {
        0u8
    }
}

fn f<T: Answer>(t: &T) -> u8 {
    t.ans()
}

fn main() -> u8 {
    let s: S = make();
    f(&s)
}
