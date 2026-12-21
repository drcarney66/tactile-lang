//! Generic code of `std` is proven against `Clone::clone`'s `ensures c == *self`, so an `impl`
//! must restate it and have it proven. This one returns another value.
#![oracle(check_err("trait-ensures"))]

use std::clone::Clone;
use lang::int::u8;

pub struct W { pub v: u8 }

impl Clone for W {
    fn clone(&self) -> (c: W) { W { v: 9u8 } }
}

pub fn main() -> u8 { 0u8 }
