//! The C back end types the left side of a comparison first, so this literal made `a` compare as
//! an `i32`: the branch the proof took was not the one that ran.
#![oracle(rejected)]

use lang::int::u64;

fn go() -> (r: u64)
    ensures r == 5000000000u64
{
    let a = 5000000000u64;
    if 1000000000 < a { a } else { 0u64 }
}

pub fn main() -> u8 { 0u8 }
