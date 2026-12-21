//! A cloned `HashMap` holds the same entries as its source.
#![oracle(faithful)]
#![run(0)]

use lang::int::{u8, u64};
use lang::option::Option;
use std::alloc::hashmap::HashMap;

pub fn main() -> u8 with Alloc {
    let mut m: HashMap<u64, u64> = HashMap::new();
    let _ = m.insert(1u64, 100u64);
    let _ = m.insert(2u64, 200u64);
    let c = m.clone();
    if c.len() != 2usize { return 1u8; }
    match c.get(&1u64) {
        Option::Some(v) => if *v != 100u64 { return 2u8; },
        Option::None => return 3u8,
    }
    match c.get(&2u64) {
        Option::Some(v) => if *v != 200u64 { return 4u8; },
        Option::None => return 5u8,
    }
    0u8
}
