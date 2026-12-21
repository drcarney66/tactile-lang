//! Arguments and results written `S::Item` are what the `impl` of the type a call fixes `S` to
//! gives.
#![oracle(pass)]
#![run(0)]

use lang::int::{u8, u32};

pub trait Source {
    type Item;
}

pub struct One {}

impl Source for One {
    type Item = u32;
}

fn first<S: Source>(s: &S, x: &S::Item) -> &S::Item {
    x
}

pub fn main() -> u8 {
    let n = 3u32;
    let got: u32 = *first(&One {}, &n);
    if got == 3u32 { 0u8 } else { 1u8 }
}
