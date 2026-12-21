//! This `impl` makes `Held<T>` `Copy` for every `T`, so `Held<Box<u8>>` would be one too.
#![oracle(check_err("copy-field"))]

use lang::copy::Copy;
use lang::int::u8;

pub struct Held<T> { pub v: T }

impl<T> Copy for Held<T> {
    fn copy(&self) -> (r: Held<T>)
        ensures r == *self
    {
        *self
    }
}

pub fn main() -> u8 { 0u8 }
