//! A parameter pattern under `&mut &` binds as `&`, not to be passed as `&mut`.
#![oracle(check_err("type-mismatch"))]

use lang::int::{u8, u64};

fn bump(n: &mut u64) { *n = 5u64; }

fn f((a, _): &mut &(u64, u64)) {
    bump(a);
}

pub fn main() -> u8 {
    let x = (0u64, 0u64);
    let mut r = &x;
    f(&mut r);
    assert(x.0 == 0u64);
    if x.0 == 5u64 { 0u8 } else { 1u8 }
}
