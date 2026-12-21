//! Elaboration does not take a parameter pattern apart, so a write through what it binds was lost:
//! this passed, and the x86_64 binary left `p.x == 1`.
#![oracle(unproved("a parameter pattern that binds names is not elaborated"))]

use lang::int::{u8, u64};

pub struct P { pub x: u64, pub y: u64 }

fn set(P { x, .. }: &mut P) { *x = 5u64; }

pub fn main() -> u8 {
    let mut p: P = P { x: 1u64, y: 2u64 };
    set(&mut p);
    u8::truncate(p.x)
}
