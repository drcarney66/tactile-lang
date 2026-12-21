//! Comparing a data-carrying enum with a payload-free variant compares the tag alone, which is
//! the whole value of that variant. The C back end may refuse a unit, but what it emits must run.
#![oracle(faithful)]
#![run(0)]

use lang::int::{u8, u64};

enum K {
    A(u64),
    B,
    C,
}

fn is_b(k: &K) -> bool {
    k == &K::B
}

fn not_c(k: K) -> bool {
    K::C != k
}

pub fn main() -> u8 {
    if is_b(&K::A(1u64)) { return 1u8; }
    if !is_b(&K::B) { return 2u8; }
    if is_b(&K::C) { return 3u8; }
    if !not_c(K::A(2u64)) { return 4u8; }
    if not_c(K::C) { return 5u8; }
    if !not_c(K::B) { return 6u8; }
    0u8
}
