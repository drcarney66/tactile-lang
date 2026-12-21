//! `std::cmp::max` takes `W` itself and calls `W::cmp` back.
#![oracle(check_err("undeclared-div"))]

use lang::cmp::{Eq, Ord};
use lang::int::{u8, u64};
use lang::ordering::Ordering;
use std::cmp::max;

pub struct W { pub v: u64 }

impl Eq for W {
    fn eq(&self, o: &W) -> bool { self.v == o.v }
}

impl Ord for W {
    fn cmp(&self, o: &W) -> Ordering {
        let _m = max(W { v: self.v }, W { v: o.v });
        Ordering::Equal
    }
}

pub fn main() -> u8 { 0u8 }
