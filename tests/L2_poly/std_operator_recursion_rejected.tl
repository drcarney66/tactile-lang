//! `==` on two `Option<W>` calls `W::eq`, here from inside `W::eq`.
#![oracle(check_err("undeclared-div"))]

use lang::cmp::Eq;
use lang::int::{u8, u64};
use lang::option::Option;

pub struct W { pub v: u64 }

impl Eq for W {
    fn eq(&self, o: &W) -> bool {
        let a: Option<W> = Option::Some(W { v: self.v });
        let b: Option<W> = Option::Some(W { v: o.v });
        a == b
    }
}

pub fn main() -> u8 { 0u8 }
