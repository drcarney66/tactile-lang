//! A call of a function `cfg` removes resolves to nothing and is refused.
#![oracle(check_err("unknown-name"))]

use lang::int::{u64, u8};

#[cfg(target_os = "macos")]
fn guarded(x: u64)
    requires x < 10u64
{
}

pub fn main() -> u8 {
    guarded(100u64);
    0u8
}
