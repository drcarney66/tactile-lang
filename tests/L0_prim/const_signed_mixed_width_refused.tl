//! `i8::MIN` is -128 at every width, not the pattern 128 of an `i16`.
#![oracle(unproved("proof failed for law `f`"))]

use lang::int::{i8, i16};

fn f(x: i16) -> (r: i16)
    requires x == 128i16
    ensures r == i8::MIN
{
    x
}
