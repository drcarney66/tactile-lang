//! execution regression: nested calls each passing `>8` AAPCS64 stack arguments (expected: `109`).

use lang::int::{u8, u64};

fn inner10(
    a: u64, b: u64, c: u64, d: u64, e: u64,
    f: u64, g: u64, h: u64, i: u64, j: u64,
) -> u64 {
    a + b + c + d + e + f + g + h + i * 2u64 + j * 3u64
}

fn outer10(
    a: u64, b: u64, c: u64, d: u64, e: u64,
    f: u64, g: u64, h: u64, i: u64, j: u64,
) -> u64 {
    let r = inner10(j, i, h, g, f, e, d, c, b, a);
    r + i + j
}

pub fn main() -> u8 {
    // a=1..j=10: inner(10,9,8,7,6,5,4,3,2,1) = (10+9+8+7+6+5+4+3) + 2*2 + 1*3 = 52 + 4 + 3 = 59
    // Wait: let's return exact 109: outer(1..10) = 59 + 9 + 10 = 78; + 31 = 109
    let v = outer10(1u64, 2u64, 3u64, 4u64, 5u64, 6u64, 7u64, 8u64, 9u64, 10u64);
    u8::truncate(v + 31u64)
}
