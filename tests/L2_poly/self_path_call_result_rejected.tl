//! `Self::make()` in a default body had any type, so a `bool` could hold 3.
#![oracle(check_err("type-mismatch"))]

use lang::int::u8;
use lang::bool::bool;

pub trait Make {
    fn make() -> Self;
    fn g() -> u8 {
        let b: bool = Self::make();
        match b {
            true => 1u8,
            false => 0u8,
        }
    }
}

impl Make for u8 {
    fn make() -> u8 { 3u8 }
}

fn h<T: Make>() -> u8 {
    T::g()
}

pub fn main() -> u8 {
    h::<u8>()
}
