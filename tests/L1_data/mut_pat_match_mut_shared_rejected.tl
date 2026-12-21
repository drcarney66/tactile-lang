//! Matching `&mut &Option<T>` binds the payload as `&`.
#![oracle(check_err("assign-through-shared"))]

use lang::int::{u8, u64};
use lang::option::Option;

fn f(s: &mut &Option<u64>) {
    match s {
        Option::Some(v) => *v = 5u64,
        Option::None => {}
    }
}

pub fn main() -> u8 {
    let x = Option::Some(0u64);
    let mut r = &x;
    f(&mut r);
    match x {
        Option::Some(n) => if n == 5u64 { 0u8 } else { 1u8 },
        Option::None => 2u8,
    }
}
