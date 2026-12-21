//! `i8::MIN / -1i8` traps, so no value of it is proved.
#![oracle(unproved("unsupported chk op"))]

use lang::int::{i8};

const M: i8 = -128i8;

fn f() -> (r: i8)
    ensures r == -128i8
{
    M / -1i8
}
