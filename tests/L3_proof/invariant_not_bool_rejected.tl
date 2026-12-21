//! A struct invariant of a number was accepted and meant nothing.
#![oracle(check_err("type-mismatch"))]

use lang::int::u8;

struct S { x: u8 } invariant { self.x }

pub fn main() -> u8 { 0u8 }
