//! `0.wrapping_add(i8::MIN)` at 16 bits is -128, not 128.
#![oracle(unproved("proof failed for law `f`"))]

use lang::int::{i8, i16};

fn f(x: i16) -> (r: i16)
    requires x == 0i16
    ensures r == x.wrapping_add(i8::MIN)
{
    128i16
}
