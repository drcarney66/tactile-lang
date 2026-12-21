//! `Option::eq` calls `W::eq` back, so the `impl` may not allocate where `Eq::eq` does not: `f`
//! would otherwise allocate without saying so.
#![oracle(check_err("row-outgrows-boundary"))]

use lang::cmp::{Eq, Ord};
use lang::int::{u8, u64};
use lang::option::Option;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;

pub struct W { pub v: u64 }

impl Eq for W {
    fn eq(&self, o: &W) -> bool with Alloc {
        let mut s: Vec<u8> = Vec::new();
        s.push(1u8);
        self.v == o.v
    }
}

fn f(a: &Option<W>, b: &Option<W>) -> bool { a.eq(b) }

pub fn main() -> u8 { 0u8 }
