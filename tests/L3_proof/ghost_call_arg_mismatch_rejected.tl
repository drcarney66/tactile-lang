//! The arguments of a call of a ghost function value were not checked.
#![oracle(check_err("type-mismatch"))]

use lang::bool::bool;
use lang::int::u8;

ghost fn apply(f: ghost fn(u8) -> bool, x: bool) -> bool { f(x) }

pub fn main() -> u8 { 0u8 }
