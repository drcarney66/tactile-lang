//! execution regression: two distinct live stack-allocated arrays mutated in a loop without
//! buffer aliasing across closed basic blocks (expected: `48`).

use lang::int::{u8, u64, usize};

pub fn main() -> u8 with div {
    let mut a: [u64; 4] = [1u64, 2u64, 3u64, 4u64];
    let mut b: [u64; 4] = [10u64, 11u64, 12u64, 13u64];
    let mut i: usize = 0usize;
    while i < 4usize {
        a[i] = a[i] + 1u64;
        b[i] = b[i] - a[i];
        i += 1usize;
    }
    // a = [2, 3, 4, 5] (sum 14), b = [8, 8, 8, 8] (sum 32), + a[0] = 2 => 48
    let sum_a = a[0usize] + a[1usize] + a[2usize] + a[3usize];
    let sum_b = b[0usize] + b[1usize] + b[2usize] + b[3usize];
    u8::truncate(sum_a + sum_b + a[0usize])
}
