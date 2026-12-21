//! A slice of a block's `Vec` ends with the block.
#![oracle(check_err("escaping-local-loan"))]

use lang::int::{u8, u64, usize};
use std::alloc::vec::Vec;
use std::alloc::alloc::Alloc;

fn mk(x: u64) -> Vec<u64> with Alloc + trap {
    let mut v: Vec<u64> = Vec::new();
    v.push(x);
    v
}

pub fn main() -> u8 with Alloc + trap {
    let start: [u64; 2usize] = [7u64, 7u64];
    let mut s: &[u64] = &start;
    {
        let v = mk(1u64);
        s = v.as_slice();
    }
    let w = mk(99u64);
    u8::truncate(s[0usize] + w[0usize])
}
