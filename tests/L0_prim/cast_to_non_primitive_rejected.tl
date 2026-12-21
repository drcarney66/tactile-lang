//! `as` converts to primitives only: a name that is not one, even behind a glob import, is refused.
#![oracle(check_err("invalid-cast"))]

use lang::int::*;

pub fn main() -> (code: u8)
    ensures code == 3u8
{
    let v = 300u64 as Typo;
    3u8
}
