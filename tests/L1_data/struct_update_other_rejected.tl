//! `..base` of another struct filled a `u8` field from a `u64` one.
#![oracle(check_err("type-mismatch"))]

use lang::int::{u8, u64};

struct A { x: u8, y: u8 }
struct B { x: u64, y: u64 }

fn f(b: B) -> u8 {
    let a = A { x: 1u8, ..b };
    a.y
}

pub fn main() -> u8 { 0u8 }
