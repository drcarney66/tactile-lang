//! known-answer execution test: `Vec::<u64>::with_capacity(usize::MAX)` asks for a size that
//! does not fit, so the program stops with the out-of-memory exit instead of returning (exit 137).
use lang::int::{u8, u64, usize};
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;

pub fn main() -> u8 with Alloc {
    let v: Vec<u64> = Vec::with_capacity(18446744073709551615usize);
    if v.capacity() == 0usize { 1u8 } else { 2u8 }
}
