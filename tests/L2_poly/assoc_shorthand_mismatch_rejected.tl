//! `T::Item` unified with every type, so a `u64` was returned as a `&u64`.
#![oracle(check_err("type-mismatch"))]

use lang::int::{u8, u64};

pub trait Src {
    type Item;
}

fn launder<T: Src>(x: T::Item) -> &u64 {
    x
}

pub fn main() -> u8 { 0u8 }
