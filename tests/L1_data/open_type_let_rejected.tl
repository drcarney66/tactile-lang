//! Nothing here fixes the payload type of `o`, so the C back end makes it a `u32` and the later
//! write is truncated. A `let` of such a value needs an annotation.
#![oracle(rejected)]

use lang::int::{u8, u64};
use lang::option::Option;

fn go(c: bool) -> u64 {
    let mut o = Option::None;
    if c {
        o = Option::Some(5000000000u64);
    }
    match o {
        Option::Some(v) => v,
        Option::None => 0u64,
    }
}

pub fn main() -> u8 { if go(true) == 5000000000u64 { 0u8 } else { 1u8 } }
