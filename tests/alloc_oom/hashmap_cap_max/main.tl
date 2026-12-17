//! known-answer execution test: `HashMap::with_capacity(2^62)` needs a `2^62`-slot table,
//! which does not fit one allocation, and stops with the out-of-memory exit (exit 137).
use lang::int::{u8, u64, usize};
use std::alloc::alloc::Alloc;
use std::alloc::hashmap::HashMap;

pub fn main() -> u8 with Alloc {
    let m: HashMap<u64, u64> = HashMap::with_capacity(4611686018427387904usize);
    if m.capacity() == 0usize { 1u8 } else { 2u8 }
}
