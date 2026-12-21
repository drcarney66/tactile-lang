//! A slice of a loop body's local may not outlive the iteration: the next one reuses its slot.
#![oracle(check_err("escaping-local-loan"))]

use lang::int::{u8, u64, usize};

fn f() -> u64 with div {
    let start: [u64; 2usize] = [7u64, 7u64];
    let mut s: &[u64] = start.as_slice();
    let mut acc: u64 = 0u64;
    let mut i: u64 = 0u64;
    while i < 3u64 decreases 3u64 - i {
        let t: [u64; 2usize] = [i, i];
        let prev = s[0usize];
        s = t.as_slice();
        acc = acc.wrapping_mul(10u64).wrapping_add(prev);
        i += 1u64;
    }
    acc.wrapping_mul(10u64).wrapping_add(s[0usize])
}

pub fn main() -> u8 with div {
    u8::truncate(f() % 251u64)
}
