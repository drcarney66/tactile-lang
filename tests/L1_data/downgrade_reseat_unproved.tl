//! Re-pointing a `&` local made from `&mut` once wrote into the borrowed place: this proved
//! `a == 100` and the binary returned 3.
#![oracle(unproved("proof failed for law `run_safe_assert_0`"))]

use lang::int::{u8, u64};

fn run() -> u64 {
    let mut a: u64 = 3u64;
    let b: u64 = 100u64;
    let mut s: &u64 = &mut a;
    s = &b;
    assert a == 100u64;
    a
}

pub fn main() -> u8 {
    if run() != 3u64 { return 1u8; }
    0u8
}
