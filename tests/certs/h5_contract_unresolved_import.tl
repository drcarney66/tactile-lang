//! Gate 5 regression (H5): a bare name in a contract means an item of this module or an enclosing
//! one. `zero` is imported from a crate that does not exist, so it must not be read as the
//! `other::zero` this crate happens to declare.
#![oracle(unproved("unexpressible ensures in f"))]

use lang::int::{u8, u64};
use nowhere::zero;

mod other {
    use lang::int::u64;

    pub fn zero(x: u64) -> u64 {
        0u64
    }
}

pub fn f(x: u64) -> (r: u64)
    ensures r == zero(x)
{
    0u64
}

pub fn main() -> u8 { 0u8 }
