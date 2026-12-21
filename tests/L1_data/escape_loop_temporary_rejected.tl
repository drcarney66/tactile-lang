//! A borrow of a temporary made in a loop body ends with the iteration.
#![oracle(check_err("escaping-local-loan"))]

use lang::int::{u8, u64, usize};

fn f(n: u64) -> u64 with div {
    let start: [u64; 2usize] = [7u64, 7u64];
    let mut s: &[u64] = &start;
    let mut acc: u64 = 0u64;
    let mut i: u64 = 0u64;
    while i < n decreases n - i {
        let u: &[u64] = &[i, i];
        let prev = s[0usize];
        s = u;
        acc = acc.wrapping_mul(10u64).wrapping_add(prev);
        i += 1u64;
    }
    acc
}

pub fn main() -> u8 with div {
    u8::truncate(f(3u64) % 251u64)
}
