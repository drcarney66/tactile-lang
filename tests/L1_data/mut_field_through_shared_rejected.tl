//! A write of a field through a `&` reference is refused: the proof takes `x` for a copy of what
//! it names, and the back end passes one, so the write would be lost in both.
#![oracle(check_err("assign-through-shared"))]

use lang::int::{u8, u64};

pub struct S { pub n: u64 }

fn poke(x: &S) {
    x.n = 1u64;
}

pub fn main() -> u8 {
    let s = S { n: 0u64 };
    poke(&s);
    0u8
}
