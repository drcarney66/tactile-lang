//! `for mut s in` a custom iterator of values is writable.
#![oracle(faithful)]
#![run(0)]

use lang::int::{u8, u64};
use lang::iter::Iterator;
use lang::option::Option;

pub struct S { pub n: u64 }

pub struct Gen { pub k: u64 }

impl Iterator for Gen {
    type Item = S;
    fn next(&mut self) -> Option<S> {
        if self.k == 0u64 { return Option::None; }
        self.k = self.k.wrapping_sub(1u64);
        Option::Some(S { n: self.k })
    }
}

pub fn main() -> u8 {
    let g = Gen { k: 1u64 };
    let mut t = 9u64;
    for mut s in g {
        s.n = s.n.wrapping_add(5u64);
        t = s.n;
    }
    if t == 5u64 { 0u8 } else { 1u8 }
}
