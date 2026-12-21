//! `==` on a type with a hand-written `impl Eq` was proved as a comparison of the words: `pick`
//! was proved to return 1 and ran to 0, since the binary calls the `eq` below.
#![oracle(unproved("`==` on a type with a hand-written `eq`"))]

use lang::cmp::Eq;
use lang::int::{u8, u64};

pub struct U { v: u64 }

impl Eq for U {
    fn eq(&self, other: &U) -> bool { false }
}

pub fn pick() -> (r: u8)
    ensures r == 1u8
{
    let a = U { v: 1u64 };
    let b = U { v: 1u64 };
    if a == b { 1u8 } else { 0u8 }
}

pub fn main() -> u8 { 0u8 }
