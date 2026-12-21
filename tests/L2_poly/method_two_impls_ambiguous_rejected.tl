//! Both `impl`s take a `W<u32>`, so which `get` is meant is not clear.
#![oracle(check_err("ambiguous-method"))]

use lang::int::{u8, u32};

pub struct W<T> {
    pub t: T,
}

impl<T> W<T> {
    pub fn get(&self) -> u8 {
        1u8
    }
}

impl W<u32> {
    pub fn get(&self) -> u8 {
        2u8
    }
}

pub fn main() -> u8 {
    let w = W::<u32> { t: 3u32 };
    w.get()
}
