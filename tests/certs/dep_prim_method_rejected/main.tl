//! `dep` gives `i8` a `saturating_mul` of its own, which returns 0: folded as the built-in, `X`
//! was 127 and `f`'s `ensures` held.
//! alone: check_err row-outgrows-boundary
#![oracle(check_err("impl-shadowed"))]

use lang::int::{i8, u8};
use dep::m::{one, Sat};

const X: i8 = 100i8.saturating_mul(2i8);

fn f() -> (r: i8)
    ensures X == 127i8
{
    X
}

pub fn main() -> u8 {
    if f() != 0i8 { return one(); }
    0u8
}
