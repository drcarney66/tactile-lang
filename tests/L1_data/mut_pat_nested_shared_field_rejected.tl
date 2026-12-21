//! A nested pattern through a `&` field binds as `&`, under `&mut` too.
#![oracle(check_err("assign-through-shared"))]

use lang::int::{u8, u64};

pub struct I { pub n: u64 }
pub struct S<'a> { pub r: &'a I }

fn f(s: &mut S) {
    match s {
        S { r: I { n } } => *n = 5u64,
    }
}

pub fn main() -> u8 {
    let x = I { n: 0u64 };
    let mut s = S { r: &x };
    f(&mut s);
    if x.n == 5u64 { 0u8 } else { 1u8 }
}
