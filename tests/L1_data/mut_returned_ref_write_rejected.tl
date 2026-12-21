//! A write through the `&` reference a call returns is refused.
#![oracle(check_err("assign-through-shared"))]

use lang::int::{u8, u64};

pub struct S { pub n: u64 }

fn get(s: &S) -> &S {
    s
}

fn poke(s: &S) {
    get(s).n = 1u64;
}

pub fn main() -> u8 {
    let a = S { n: 0u64 };
    poke(&a);
    0u8
}
