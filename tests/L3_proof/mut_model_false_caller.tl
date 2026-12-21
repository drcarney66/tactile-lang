//! A caller that claims a `&mut` call left the value as it was.
#![oracle(unproved("proof failed for law `keeps_safe_post_"))]

use lang::int::{u8, u32};

pub struct C { pub n: u32 }

impl C {
    pub open(pub) fn bump(&mut self) -> (r: u32)
        requires self.n <= 9u32
        ensures r == self.n
    {
        self.n += 1u32;
        self.n
    }
}

pub open(pub) fn keeps(a: u32) -> (r: u32)
    requires a <= 5u32
    ensures r == a
{
    let mut c = C { n: a };
    let _ = c.bump();
    c.n
}

pub fn main() -> u8 { if keeps(1u32) == 2u32 { 0u8 } else { 1u8 } }
