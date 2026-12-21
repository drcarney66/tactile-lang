//! The arguments of a call through a type parameter were typed and never checked.
#![oracle(check_err("type-mismatch"))]

use lang::int::{u8, u64};

pub trait Make {
    fn make(x: u64) -> u64;
}

pub struct S {}

impl Make for S {
    fn make(x: u64) -> u64 { x }
}

fn g<T: Make>() -> u64 {
    T::make(true)
}

pub fn main() -> u8 {
    let v = g::<S>();
    if v == 1u64 { 1u8 } else { 0u8 }
}
