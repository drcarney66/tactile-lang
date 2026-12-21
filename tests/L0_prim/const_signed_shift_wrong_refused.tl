//! The signed `>>` copies the sign bit: `-5i8 >> 1u32` is -3.
#![oracle(refuted("f.ensures"))]

use lang::int::{i8, u32};

const C: i8 = -5i8;

fn f() -> (r: i8)
    ensures r == -2i8
{
    C >> 1u32
}
