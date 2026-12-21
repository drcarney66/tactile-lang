//! `cmp` gives `W` to `biggest`, whose type parameter goes on to `std::cmp::max`, which calls
//! `W::cmp` back.
#![oracle(check_err("undeclared-div"))]

use lang::cmp::{Eq, Ord};
use lang::int::{u8, u64};
use lang::ordering::Ordering;

pub struct W { pub v: u64 }

fn biggest<T: Ord>(a: T, b: T) -> T with T::Drop { std::cmp::max(a, b) }

impl Eq for W {
    fn eq(&self, o: &W) -> bool { self.v == o.v }
}

impl Ord for W {
    fn cmp(&self, o: &W) -> Ordering {
        let _m = biggest(W { v: self.v }, W { v: o.v });
        Ordering::Equal
    }
}

pub fn main() -> u8 { 0u8 }
