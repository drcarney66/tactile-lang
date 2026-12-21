//! Matching a tuple struct behind `&mut &` binds its fields as `&`.
#![oracle(check_err("assign-through-shared"))]

use lang::int::{u8, u64};

pub struct T(pub u64);

fn f(s: &mut &T) {
    match s {
        T(n) => *n = 5u64,
    }
}

pub fn main() -> u8 {
    let x = T(0u64);
    let mut r = &x;
    f(&mut r);
    if x.0 == 5u64 { 0u8 } else { 1u8 }
}
