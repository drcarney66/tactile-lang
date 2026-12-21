//! Arguments nothing reads are refused: `alway` is not an inlining hint.
#![oracle(check_err("bad-attribute-args"))]

use lang::int::u8;
use std::mem::inline;

#[inline(alway)]
fn zero() -> u8 {
    0u8
}

pub fn main() -> u8 {
    zero()
}
