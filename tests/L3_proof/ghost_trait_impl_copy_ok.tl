//! A ghost type's `copy` is checked against its `ensures` and used by a law.
#![oracle(pass)]

use lang::bool::bool;
use lang::copy::Copy;
use lang::int::u8;

pub ghost enum G { A, B }
impl Copy for G {
    open(pub) fn copy(&self) -> (r: G) ensures r == *self { *self }
}

law copy_is_same(g: G)
    ensures g.copy() == g
    by crush([G::copy]);

pub fn main() -> u8 { 0u8 }
