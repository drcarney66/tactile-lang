//! A slice used as an array: its length is not known.
#![oracle(check_err("array-slice-mismatch"))]

use lang::int::u64;

pub fn narrow() -> u64 {
    let a: [u64; 3] = [1u64, 2u64, 3u64];
    let s: &[u64] = &a;
    let r: &[u64; 2] = s;
    r[0usize]
}
