//! `1000 + i8::MIN` is 872; the pattern of `i8::MIN` read unsigned would give 1128.
#![oracle(unproved("unexpressible ensures"))]

use lang::int::{u16, i8};

fn f(x: u16) -> (r: u16)
    requires x == 1000u16
    ensures r == x + i8::MIN
{
    1128u16
}
