//! Matching `&mut &(..)` passes through a `&`, so the fields bind as `&`.
#![oracle(check_err("assign-through-shared"))]

use lang::int::{u8, u64};

fn f(s: &mut &(u64, u64)) {
    let (a, _b) = s;
    *a = 5u64;
}

pub fn main() -> u8 {
    let x = (0u64, 0u64);
    let mut r = &x;
    f(&mut r);
    if x.0 == 5u64 { 0u8 } else { 1u8 }
}
