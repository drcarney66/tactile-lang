//! `==` calls a hand-written `eq` in the C back end, while the proof compared the words: `differ`
//! was proved to return 0 and ran to 1. An inherent `eq` is called the same way.
#![oracle(unproved("`==` on a type with a hand-written `eq`"))]

use lang::int::{u8, u64};

pub struct W { x: u64 }

impl W {
    pub fn eq(&self, other: &W) -> bool { self.x % 10u64 == other.x % 10u64 }
}

pub fn differ() -> (r: u8)
    ensures r == 0u8
{
    let p = W { x: 12u64 };
    let q = W { x: 22u64 };
    if p == q { 1u8 } else { 0u8 }
}

pub fn main() -> u8 { 0u8 }
