//! A struct pattern of another struct read a `u64` field as a reference.
#![oracle(check_err("type-mismatch"))]

use lang::int::{u8, u64};

struct A { x: &u64 }
struct B { x: u64 }

fn f(b: B) -> u8 {
    let A { x } = b;
    if *x == 0u64 { 0u8 } else { 1u8 }
}

pub fn main() -> u8 { 0u8 }
