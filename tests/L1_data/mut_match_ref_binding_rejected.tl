//! A field bound by matching a `&` reference is a `&` reference itself, so it is not written.
#![oracle(check_err("assign-through-shared"))]

use lang::int::{u8, u64};

pub struct S { pub n: u64 }

fn poke(x: &S) {
    match x {
        S { n } => {
            *n = 1u64;
        }
    }
}

pub fn main() -> u8 {
    let s = S { n: 0u64 };
    poke(&s);
    0u8
}
