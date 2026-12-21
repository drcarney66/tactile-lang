//! Elements after `..` in a tuple pattern are not bound by position from the front. The compiler
//! does not lower them, so the unit is refused rather than compiled to read the wrong field.
#![oracle(rejected)]

use lang::int::{u8, u64};

fn last(p: (u64, u64, u64)) -> (r: u64)
    ensures r == p.2
{
    match p {
        (.., x) => x,
    }
}

pub fn main() -> u8 {
    if last((1u64, 2u64, 3u64)) != 3u64 { return 1u8; }
    0u8
}
