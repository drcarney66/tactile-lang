//! Matching an enum behind `&mut &` binds its payload as `&`.
#![oracle(check_err("assign-through-shared"))]

use lang::int::{u8, u64};

pub enum E { V(u64), W }

fn f(s: &mut &E) {
    match s {
        E::V(n) => *n = 5u64,
        E::W => {}
    }
}

pub fn main() -> u8 {
    let x = E::V(0u64);
    let mut r = &x;
    f(&mut r);
    match x {
        E::V(n) => if n == 5u64 { 0u8 } else { 1u8 },
        E::W => 2u8,
    }
}
