//! A field matched behind `&mut &` is a `&`, and is not passed as `&mut`.
#![oracle(check_err("type-mismatch"))]

use lang::int::{u8, u64};

pub struct S { pub n: u64 }

fn bump(n: &mut u64) {
    *n = 5u64;
}

fn f(s: &mut &S) {
    match s {
        S { n } => bump(n),
    }
}

pub fn main() -> u8 {
    let x = S { n: 0u64 };
    let mut r = &x;
    f(&mut r);
    if x.n == 5u64 { 0u8 } else { 1u8 }
}
