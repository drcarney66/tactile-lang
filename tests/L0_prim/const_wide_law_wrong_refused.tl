//! `1i64 << 63u32` is `i64::MIN`, not 0.
#![oracle(unproved("proof failed for law `top_bit`"))]

use lang::int::{i64, u32};

law top_bit()
    ensures (1i64 << 63u32) == 0i64
{}
