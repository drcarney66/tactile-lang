//! A call that fixes `S` checks the arguments written `S::Item` against what its `impl` gives.
#![oracle(check_err("type-mismatch"))]

use lang::int::{u8, u32};

pub trait Source {
    type Item;
}

pub struct One {}

impl Source for One {
    type Item = u32;
}

fn take<S: Source>(s: &S, x: &S::Item) -> u8 {
    0u8
}

pub fn main() -> u8 {
    let a = true;
    take(&One {}, &a)
}
