//! A bound that names no trait says nothing that could be checked.
#![oracle(check_err("unknown-bound"))]

fn f<T: Nonexistent>(x: &T) {}

pub fn main() -> u8 { 0u8 }
