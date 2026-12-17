//! known-answer execution test: `(2^61 + 1) * size_of::<u64>()` wraps to 8 bytes in `usize`.
//! `Vec::with_capacity` must stop with the out-of-memory exit rather than hand back an 8-byte
//! buffer that claims `2^61 + 1` slots (exit 137).
use lang::int::{u8, u64, usize};
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;

pub fn main() -> u8 with Alloc {
    let mut v: Vec<u64> = Vec::with_capacity(2305843009213693953usize);
    v.push(7u64);
    v.push(9u64);
    u8::truncate(v[1usize])
}
