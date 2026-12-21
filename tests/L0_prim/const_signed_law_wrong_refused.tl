//! `!0i8` is -1.
#![oracle(unproved("proof failed for law `not_zero`"))]

use lang::int::{i8};

law not_zero()
    ensures !0i8 == 0i8
{}
