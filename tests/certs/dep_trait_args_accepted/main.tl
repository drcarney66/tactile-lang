//! A dependency's bounds and supertraits with trait arguments, met by this crate's impls.
#![oracle(pass)]

use lang::int::{u32, u8};
use dep::m::{Eat, Feeds, Tok, go};

struct Mine;

impl Eat<Tok> for Mine {
    fn eat(&self, t: Tok) -> u32 { 0u32 }
}

impl Feeds<Tok> for Mine {}

fn fed<X: Feeds<Tok>>(x: &X) -> u32 {
    go(x)
}

fn main() -> u8 {
    let m = Mine;
    let _a = go(&m);
    let _b = fed(&m);
    0u8
}
