//! `sort` calls `W::cmp` back, which calls it again, so `cmp` needs `div`, which an `impl` of
//! `Ord` cannot have.
#![oracle(check_err("undeclared-div"))]

use lang::cmp::{Eq, Ord};
use lang::int::{u8, u64};
use lang::ordering::Ordering;

pub struct W { pub v: u64 }

impl Eq for W {
    fn eq(&self, o: &W) -> bool { self.v == o.v }
}

impl Ord for W {
    fn cmp(&self, o: &W) -> Ordering {
        let mut s: [W; 2] = [W { v: self.v }, W { v: o.v }];
        let m: &mut [W] = &mut s;
        m.sort();
        Ordering::Equal
    }
}

pub fn main() -> u8 { 0u8 }
