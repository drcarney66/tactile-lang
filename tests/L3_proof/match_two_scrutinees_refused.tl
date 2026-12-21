//! Each `match` in a contract keeps its own arms.
#![oracle(unproved("proof failed for law `f`"))]

use lang::int::u8;
use lang::option::Option;

pub fn f(x: u8, y: Option<u8>) -> (r: Option<u8>)
    ensures match r { Option::Some(v) => v == x, Option::None => true }
        && match y { Option::Some(w) => w == 77u8, Option::None => false }
{
    Option::Some(x)
}

pub fn main() -> u8 { 0u8 }
