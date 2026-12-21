//! The same, for a trait of `std`, whose declaration a single file reads from the library.
#![oracle(check_err("trait-signature"))]

use std::clone::Clone;
use lang::int::u8;

pub struct W { pub v: u8 }

impl Clone for W {
    fn clone(&mut self) -> (c: W) {
        self.v = 7u8;
        W { v: 0u8 }
    }
}

pub fn dup<T: Clone>(x: &T) -> T with T::E { x.clone() }

pub fn main() -> u8 {
    let w = W { v: 0u8 };
    let _d = dup(&w);
    assert w.v == 0u8;
    w.v
}
