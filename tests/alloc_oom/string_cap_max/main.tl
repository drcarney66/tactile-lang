//! known-answer execution test: `String::with_capacity(isize::MAX + 1)` asks for more bytes
//! than one allocation may hold and stops with the out-of-memory exit (exit 137).
use lang::int::{u8, usize};
use std::alloc::alloc::Alloc;
use std::alloc::string::String;

pub fn main() -> u8 with Alloc {
    let s: String = String::with_capacity(9223372036854775808usize);
    if s.capacity() == 0usize { 1u8 } else { 2u8 }
}
