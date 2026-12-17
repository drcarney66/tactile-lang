//! known-answer execution test: `reserve` on a non-empty vector with a count whose byte size
//! exceeds `isize::MAX` stops with the out-of-memory exit; the vector is not grown (exit 137).
use lang::int::{u8, u64, usize};
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;

pub fn main() -> u8 with Alloc {
    let mut v: Vec<u64> = Vec::new();
    v.push(1u64);
    v.reserve(1152921504606846976usize);
    u8::truncate(v[0usize])
}
