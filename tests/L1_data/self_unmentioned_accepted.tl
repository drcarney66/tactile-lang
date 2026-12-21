//! A by-value `self` that a body never mentions is its own local: it is not confused with the
//! parameters or the locals of the body.
#![oracle(faithful)]

use lang::int::{u32, u8};

linear struct Tok { n: u32 }

fn eat(t: Tok) -> u32 { let Tok { n } = t; n }

pub trait Source { fn pull(self) -> u32; }

pub struct Src {}

impl Source for Src {
    fn pull(self) -> u32 { 1u32 }
}

pub struct Keep {}

impl Keep {
    fn with(self, t: Tok) -> u32 { eat(t) }
}

pub fn main() -> (r: u8)
{
    let s = Src {};
    let k = Keep {};
    if s.pull().wrapping_add(k.with(Tok { n: 2u32 })) == 3u32 { 0u8 } else { 1u8 }
}
