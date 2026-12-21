//! A raw pointer is an address, not its pointee: `*p` says nothing about it.
#![oracle(unproved("cast of a non-integer value"))]

use lang::int::{u64, usize};

pub law bad(p: *const u64) ensures ((*p) as usize) == (p as usize) {}

pub fn main() -> u8 { 0u8 }
