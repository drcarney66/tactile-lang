//! Under `T: A` the method is `A::m`, a `u8`: another trait's `m` of the same name left its type
//! open, so it passed for a `u32`.
#![oracle(check_err("type-mismatch"))]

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

fn f<T: A>(t: &T) -> u32 {
    t.m()
}

pub fn main() -> u8 {
    0u8
}
