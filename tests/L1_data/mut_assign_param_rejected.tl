//! A parameter not declared `mut` is not assigned.
#![oracle(check_err("assign-immutable"))]

use lang::int::{u8, u64};

fn bump(x: u64) -> u64
    requires x < 10u64
{
    x += 1u64;
    x
}

pub fn main() -> u8 {
    u8::truncate(bump(1u64))
}
