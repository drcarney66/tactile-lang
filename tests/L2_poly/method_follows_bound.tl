//! Each generic call means the method of its bound's trait, whatever other trait has one of the
//! name.
#![oracle(pass)]
#![run(0)]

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

use tb::B;

pub struct S {}

impl tb::B for S {
    fn m(&self) -> u32 {
        2u32
    }
}

fn f<T: B>(t: &T) -> u32 {
    t.m()
}

fn g<T>(t: &T) -> u32
where
    T: B,
{
    t.m()
}

pub fn main() -> u8 {
    let s = S {};
    if f(&s) == 2u32 && g(&s) == 2u32 { 0u8 } else { 1u8 }
}
