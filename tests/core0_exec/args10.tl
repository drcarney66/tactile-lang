//! known-answer execution test: >8 AAPCS64 stack arguments (10 args -> exit 134).
use lang::int::{u8, u64};

fn sum10(
    a: u64, b: u64, c: u64, d: u64, e: u64,
    f: u64, g: u64, h: u64, i: u64, j: u64,
) -> u64 {
    a + b + c + d + e + f + g + h + i + j
}

pub fn main() -> u8 {
    let s = sum10(1u64, 2u64, 3u64, 4u64, 5u64, 6u64, 7u64, 8u64, 48u64, 50u64);
    u8::truncate(s)
}
