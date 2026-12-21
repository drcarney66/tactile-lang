//! `Option::clone` is proven against `Clone::clone`, which has no `requires`, so it never checks
//! one an `impl` adds: `0u8 - self.v` would trap here.
#![oracle(check_err("trait-requires"))]

use std::clone::Clone;
use lang::option::Option;
use lang::int::u8;

pub struct W { pub v: u8 }

impl Clone for W {
    fn clone(&self) -> (c: W)
        requires self.v == 0u8
        ensures c == *self
    {
        W { v: 0u8 - self.v }
    }
}

pub fn main() -> u8 {
    let o: Option<W> = Option::Some(W { v: 2u8 });
    let _p = o.clone();
    0u8
}
