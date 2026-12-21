//! The `impl` restates the `requires` of the dependency's trait method with the same names.
#![oracle(pass)]

use lang::int::{u8, u64, usize};
use dep::{ZzSmall, ZZ_LIM};

pub struct S { pub a: u64 }

impl ZzSmall for S {
    fn zz_small(&self, x: usize) -> u64
        requires x < ZZ_LIM
    {
        x as u64
    }
}

pub fn main() -> u8 {
    let s = S { a: 0u64 };
    let _ = s.zz_small(3usize);
    0u8
}
