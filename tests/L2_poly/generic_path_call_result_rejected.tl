//! `Self` in the result of `T::make()` was left open, so a `bool` could hold 3.
#![oracle(check_err("type-mismatch"))]

use lang::int::u8;
use lang::bool::bool;

pub trait Make {
    fn make() -> Self;
}

impl Make for u8 {
    fn make() -> u8 { 3u8 }
}

fn g<T: Make>() -> u8 {
    let b: bool = T::make();
    match b {
        true => 1u8,
        false => 0u8,
    }
}

pub fn main() -> u8 {
    g::<u8>()
}
