//! A closure's body is a frame of its own: it may not return a reference into it.
#![oracle(check_err("escaping-local-loan"))]

use lang::int::{u8, u64, usize};

fn f() -> u64 {
    let h = || -> &[u64] { let t = [1u64]; return &t; };
    let s = h();
    s[0usize]
}

pub fn main() -> u8 { 0u8 }
