//! A by-value method whose body never says `self` dropped a linear `self`.
#![oracle(check_err("linear-leak"))]

use lang::int::{u32, u8};

linear struct Tok { n: u32 }

impl Tok {
    fn vanish_with(self, k: u32) -> u32 { k }
}

pub fn f() -> u32 {
    let t = Tok { n: 1u32 };
    t.vanish_with(1u32)
}

fn main() -> u8 { 0u8 }
