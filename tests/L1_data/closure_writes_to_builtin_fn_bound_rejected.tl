//! A closure that writes a captured variable is `FnMut`, also against the built-in `Fn` bound
//! named without an import.
#![oracle(check_err("fn-mut"))]

use lang::int::{u8, u64};

fn call<F: Fn(u64)>(f: F) { f(1u64); }

pub fn main() -> u8 with trap {
    let mut n = 0u64;
    call(|v: u64| n = v);
    u8::truncate(n)
}
