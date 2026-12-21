//! `impl<T> P<T, T>` is for two arguments of one type.
#![oracle(check_err("method-not-for-type"))]

use lang::int::{u8, u32};

pub struct P<A, B> {
    pub a: A,
    pub b: B,
}

impl<T> P<T, T> {
    pub fn one(&self) -> u8 {
        1u8
    }
}

pub fn main() -> u8 {
    let p = P::<u8, u32> { a: 1u8, b: 2u32 };
    p.one()
}
