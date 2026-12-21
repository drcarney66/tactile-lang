//! A `&` pattern may copy a `Copy` value out of what it matches.
#![oracle(pass)]

use lang::int::{u8, u64};

fn total(xs: &[u64]) -> u64 {
    let mut n = 0u64;
    for &x in xs.iter() {
        n = n.wrapping_add(x);
    }
    n
}

pub fn main() -> u8 { 0u8 }
