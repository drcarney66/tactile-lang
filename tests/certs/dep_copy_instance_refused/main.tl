//! The dependency makes only `W<u32>` `Copy`; a `W<Vec<u32>>` is moved.
#![oracle(check_err("use-after-move"))]

use dep::m::W;
use lang::int::u32;
use std::alloc::vec::Vec;

fn take(t: W<Vec<u32>>) {}

pub fn f(t: W<Vec<u32>>) { take(t); take(t); }

fn main() -> u8 { 0u8 }
