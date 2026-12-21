//! A method of a generic `impl` drops what its parameter names, as a generic function does.
#![oracle(check_err("trait-bound-unsatisfied"))]

use lang::int::{u8, u64};

linear struct H { fd: u64 }

struct W<T> { x: T }

impl<T> W<T> {
    fn discard(self) {}
}

fn f(h: H) { W { x: h }.discard(); }

pub fn main() -> u8 { 0u8 }
