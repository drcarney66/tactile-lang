//! Thirty nested blocks are still checked: a write through `&` in the innermost one is refused.
#![oracle(check_err("assign-through-shared"))]

use lang::int::{u8, u64};

pub struct S { pub n: u64 }

fn poke(r: &S, k: u64) {
    { { { { { { { { { { { { { { { { { { { { { { { { { { { { { { r.n = 5u64; } } } } } } } } } } } } } } } } } } } } } } } } } } } } } }
}

pub fn main() -> u8 {
    let a = S { n: 0u64 };
    poke(&a, 99u64);
    assert(a.n == 0u64);
    if a.n == 5u64 { 0u8 } else { 1u8 }
}
