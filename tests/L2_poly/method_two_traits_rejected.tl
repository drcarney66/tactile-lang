//! `S` has an `m` from two traits and only `A` is imported; which one `s.m()` meant followed from
//! the order of the `impl`s.
#![oracle(check_err("ambiguous-method"))]

use lang::int::{u8, u32};

pub mod ta {
    pub trait A {
        fn m(&self) -> u8;
    }
}

pub mod tb {
    pub trait B {
        fn m(&self) -> u32;
    }
}

use ta::A;

pub struct S {}

impl ta::A for S {
    fn m(&self) -> u8 {
        1u8
    }
}

impl tb::B for S {
    fn m(&self) -> u32 {
        2u32
    }
}

pub fn main() -> u8 {
    let s = S {};
    s.m()
}
