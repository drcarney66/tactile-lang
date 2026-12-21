//! A clause word is never an attribute, even when an import binds it to one: `#[ensures(..)]`
//! would otherwise read as a contract that nothing checks.
#![oracle(check_err("unknown-attribute"))]

use derive::copy::derive as ensures;
use lang::int::u8;

#[ensures(Copy)]
struct S {
    a: u8,
}

pub fn main() -> u8 {
    0u8
}
