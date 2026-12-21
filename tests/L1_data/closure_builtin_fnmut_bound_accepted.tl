//! `FnMut` needs no import to be the built-in bound: a closure that writes what it captured may be
//! passed to it.
#![oracle(unproved("calling a closure or function value is not supported"))]

use lang::int::{u8, u64};

fn call_mut<F: FnMut(u64)>(mut f: F) { f(1u64); }

pub fn main() -> u8 with trap {
    let mut n = 0u64;
    call_mut(|v: u64| n = v);
    u8::truncate(n)
}
