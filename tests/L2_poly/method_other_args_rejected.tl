//! `get` is in an `impl` for `W<u8>`, and the back ends pick a method by the type's name: a call on
//! `W<u32>` would run it, reading the `u32` as a `u8`.
#![oracle(check_err("method-not-for-type"))]

use lang::int::{u8, u32};

pub struct W<T> {
    pub t: T,
}

impl W<u8> {
    pub fn get(&self) -> u8 {
        self.t
    }
}

pub fn main() -> u8 {
    let w = W::<u32> { t: 300u32 };
    let x: u8 = w.get();
    x
}
