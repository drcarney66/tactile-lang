#![oracle(unproved("nothing checks it"))]
//! H3: a false `ensures` on a closure is checked by nothing, so the unit cannot pass.
use lang::int::{u8, u32};

pub fn outer() -> u32 {
    let f = |x: u32| -> (r: u32) ensures r == 1u32 { x };
    f(2u32)
}

pub fn main() -> u8 { 0u8 }
