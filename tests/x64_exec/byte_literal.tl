//! x86_64 execution test: a byte literal is its byte.
//! expect: 48
use lang::int::u8;
pub fn main() -> u8 { let c: u8 = b'0'; c }
