//! A restated `ensures` of `std`'s `Clone` is proven, and this body breaks it.
#![oracle(unproved("proof failed for law `clone__"))]

use std::clone::Clone;
use lang::int::u8;

pub struct W { pub v: u8 }

impl Clone for W {
    fn clone(&self) -> (p: W) ensures p == *self { W { v: 9u8 } }
}

pub fn main() -> u8 { 0u8 }
