//! Writing a `HashMap` entry by index is refused, not lost.
#![oracle(check_err("assign-through-shared"))]

use lang::int::{u8, u64};
use lang::option::Option;
use std::alloc::alloc::Alloc;
use std::alloc::hashmap::HashMap;

pub fn main() -> u8 with Alloc {
    let mut m: HashMap<u64, u64> = HashMap::new();
    let _ = m.insert(1u64, 0u64);
    let k = 1u64;
    m[&k] = 5u64;
    match m.get(&k) {
        Option::Some(v) => if *v == 5u64 { 0u8 } else { 1u8 },
        Option::None => 2u8,
    }
}
