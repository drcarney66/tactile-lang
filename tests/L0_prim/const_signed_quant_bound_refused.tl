//! `..3i8` starts at -128, whose unsigned pattern is 128.
#![oracle(unproved("unexpressible ensures"))]

use lang::int::{i8, u8};

fn f(y: u8) -> (r: u8)
    ensures forall v in ..3i8 { v.cast_unsigned() < 3u8 }
{
    y
}
