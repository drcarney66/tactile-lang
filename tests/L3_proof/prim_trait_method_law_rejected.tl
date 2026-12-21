//! A law reads `x.saturating_mul(y)` as the built-in operation, and so does a constant, so a
//! program cannot give `i8` its own method of that name. Read so, `l` held, though `X` is 0.
#![oracle(check_err("impl-shadowed"))]

use lang::int::{i8, u8};

trait Sat { fn saturating_mul(self, rhs: i8) -> i8; }
impl Sat for i8 { fn saturating_mul(self, rhs: i8) -> i8 { 0i8 } }

const X: i8 = 100i8.saturating_mul(2i8);

law l()
    ensures X == 127i8
{}

pub fn main() -> u8 { if X != 127i8 { return 1u8; } 0u8 }
