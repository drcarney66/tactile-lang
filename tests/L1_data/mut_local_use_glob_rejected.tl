//! A local glob `use` does not let a closure write through `&`.
#![oracle(check_err("assign-through-shared"))]

use lang::int::{u8, u64};
use Color::*;

pub enum Color { Red, Green }

pub struct S { pub n: u64 }

fn main2() {
    let a = S { n: 0u64 };
    let f = |p| p.n = 5u64;
    f(&a);
}

pub fn main() -> u8 {
    0u8
}
