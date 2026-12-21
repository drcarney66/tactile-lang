//! A nested tuple pattern through a `&` element binds as `&`.
#![oracle(check_err("assign-through-shared"))]

use lang::int::{u8, u64};

fn f(s: &mut (&(u64, u64), u64)) {
    let ((a, _), _) = s;
    *a = 5u64;
}

pub fn main() -> u8 {
    let x = (0u64, 0u64);
    let mut s = (&x, 0u64);
    f(&mut s);
    if x.0 == 5u64 { 0u8 } else { 1u8 }
}
