//! A `?Discard` argument of an operation may be linear where the arm cannot see it, so an arm
//! could drop it.
#![oracle(check_err("linear-effect-arg"))]

use lang::int::u8;

effect Sink<T: ?Discard> { fn put(v: T); }

pub fn main() -> u8 { 0u8 }
