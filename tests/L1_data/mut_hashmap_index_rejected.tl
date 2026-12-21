//! A `HashMap` has `Index` and no `IndexMut`, so it is not written by index.
#![oracle(check_err("assign-through-shared"))]

use lang::int::{u8, u64};
use std::alloc::alloc::Alloc;
use std::alloc::hashmap::HashMap;

pub fn main() -> u8 with Alloc {
    let mut m: HashMap<u64, u64> = HashMap::new();
    let _ = m.insert(1u64, 0u64);
    let k = 1u64;
    m[&k] = 5u64;
    0u8
}
