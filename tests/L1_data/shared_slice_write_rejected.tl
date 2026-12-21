//! A write through a shared slice. No layer may let this pass: the model reads `a` as
//! unchanged while the slice would write its storage.
#![oracle(rejected)]

use lang::int::{u8, u64, usize};

fn view(x: &[u64]) -> &[u64] {
    x
}

pub fn write_shared() -> u64 with trap {
    let a: [u64; 2] = [1u64, 2u64];
    let t: &[u64] = view(&a);
    t[0usize] = 9u64;
    a[0usize] * 10u64 + t[0usize]
}

pub fn main() -> u8 with trap {
    u8::truncate(write_shared())
}
