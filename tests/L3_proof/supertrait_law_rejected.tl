//! `T: Good` gave generic code the law of its supertrait `Bad`, which no `impl` had proven.
#![oracle(check_err("supertrait-unsatisfied"))]

use lang::int::{u32, u8};

pub trait Bad {
    law bogus() ensures 1u32 == 2u32;
}
pub trait Good: Bad {}
impl Good for u32 {}

pub law lift<T: Good>() ensures 1u32 == 2u32 { T::bogus(); }

pub law absurd() ensures 1u32 == 2u32 { lift::<u32>(); }

fn main() -> u8 { 0u8 }
