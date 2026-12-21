//! `Option::clone` calls `W::clone` back, so this recursion is unbounded and needs `div`, which an
//! `impl` of `Clone` cannot have.
#![oracle(check_err("undeclared-div"))]

use std::clone::Clone;
use lang::option::Option;
use lang::int::u8;

pub struct W { pub v: u8 }

impl Clone for W {
    fn clone(&self) -> (c: W)
        ensures c == *self
    {
        let o: Option<W> = Option::Some(W { v: self.v });
        let _p = o.clone();
        W { v: self.v }
    }
}

pub fn main() -> u8 { 0u8 }
