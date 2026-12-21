//! The associated type of a concrete type is the one its `impl` gives, wherever it is written.
#![oracle(check_err("type-mismatch"))]

use lang::int::{u8, u32};

pub trait Source {
    type Item;
}

pub struct One {}

impl Source for One {
    type Item = u32;
}

fn take(x: &<One as Source>::Item) -> u8 {
    0u8
}

pub fn main() -> u8 {
    let a = true;
    take(&a)
}
