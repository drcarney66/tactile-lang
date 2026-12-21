//! Deeply nested code is type-checked, not passed over.
#![oracle(check_err("type-mismatch"))]

use lang::int::{u8, u64};

fn f() {
    { { { { { { { { { { { { { { { { { { { { { { { { { { { { { { { { { { { let x: bool = 5u64; } } } } } } } } } } } } } } } } } } } } } } } } } } } } } } } } } } }
}

pub fn main() -> u8 {
    0u8
}
