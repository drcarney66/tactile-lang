//! Matching a struct behind `&mut &` binds its fields as `&`.
#![oracle(check_err("assign-through-shared"))]

use lang::int::{u8, u64};

pub struct S { pub n: u64 }

fn f(s: &mut &S) {
    match s {
        S { n } => *n = 5u64,
    }
}

pub fn main() -> u8 {
    let x = S { n: 0u64 };
    let mut r = &x;
    f(&mut r);
    if x.n == 5u64 { 0u8 } else { 1u8 }
}
