//! A `match` arm the model cannot state is refused, never taken as true.
#![oracle(unproved("unexpressible ensures"))]

use lang::int::{i8, u8, u64};
use lang::option::Option;

pub fn f(x: i8) -> (r: Option<i8>)
    ensures match r { Option::Some(v) => v >= 0i8 && v < 0i8, Option::None => true }
{
    Option::Some(x)
}

pub fn main() -> u8 { 0u8 }
