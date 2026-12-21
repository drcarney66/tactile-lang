//! A write to a ghost field re-establishes the struct's `invariant`, like any other write. It was
//! dropped, so the invariant went unchecked.
#![oracle(unproved("proof failed for law `bump_safe_inv_make_"))]

use lang::int::{u8, u64};

pub struct G {
    a: u64,
    ghost g: u64,
} invariant {
    self.g <= 10u64
}

pub open(pub) fn bump(s: &mut G) {
    ghost s.g = 11u64;
}

pub fn main() -> u8 {
    0u8
}
