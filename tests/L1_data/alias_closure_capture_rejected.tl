//! A closure holds a reference to each local it captures: `x` cannot be written while `g` is
//! live. Read-only captures were untracked, and the C back end's `g` saw the write.
#![oracle(check_err("borrow-conflict"))]

use lang::int::{u8, u64};

pub struct C { pub n: u64 }

pub fn main() -> u8 {
    let mut x = C { n: 5u64 };
    let g = |y: u64| -> u64 { x.n };
    x.n = 7u64;
    u8::truncate(g(0u64))
}
