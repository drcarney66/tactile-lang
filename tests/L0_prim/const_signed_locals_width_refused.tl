//! `x` is 255 and `y` is -1: equal low bytes do not make them equal.
#![oracle(unproved("proof failed for law `f`"))]

use lang::int::{u8, i8, i16};

fn f(x: i16, y: i8) -> (r: i16)
    requires x == 255i16 && y.cast_unsigned() == 255u8
    ensures x == y
{
    x
}
