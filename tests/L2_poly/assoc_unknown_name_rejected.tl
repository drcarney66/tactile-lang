//! A name no bound's trait declares named a type that unified with every type.
#![oracle(check_err("unknown-type"))]

use lang::int::{u8, u64};

pub trait Src {
    type Item;
}

fn f<T: Src>(x: T::Nope) -> u64 {
    x
}

pub fn main() -> u8 { 0u8 }
