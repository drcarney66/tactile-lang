//! `const A: u8 = !0;` is 255.
#![oracle(unproved("proof failed for law `not_zero`"))]

use lang::int::{u8};

const A: u8 = !0;

law not_zero()
    ensures A == 0u8
{}
