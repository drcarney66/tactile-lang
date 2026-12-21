//! The `impl` adds a `requires` that the dependency's trait method does not have; the
//! dependency's generic function calls it with 1000000 and checks no such clause.
#![oracle(check_err("trait-requires"))]

use lang::int::{u8, u64, usize};
use dep::{ZzLookup, zz_generic_probe};

pub struct S { pub a: u64 }

impl ZzLookup for S {
    fn zz_lookup(&self, x: usize) -> u64
        requires x < 10usize
    {
        let arr = [0u64, 1u64, 2u64, 3u64, 4u64, 5u64, 6u64, 7u64, 8u64, 9u64];
        arr[x]
    }
}

pub fn main() -> u8 {
    let s = S { a: 0u64 };
    let v = zz_generic_probe(&s);
    if v == 0u64 { 0u8 } else { 1u8 }
}
