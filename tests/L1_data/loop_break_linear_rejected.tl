//! A linear value left a `loop` through `break` and was dropped with the loop's value.
#![oracle(check_err("linear-discard"))]

use lang::int::{u8, u32};

linear struct Tok {
    n: u32,
}

fn f(t: Tok) with div {
    loop {
        break t;
    };
}

pub fn main() -> u8 { 0u8 }
