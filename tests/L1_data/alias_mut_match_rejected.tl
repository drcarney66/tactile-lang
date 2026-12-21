//! A use of a place while a match binding borrows it mutably.
#![oracle(check_err("borrow-conflict"))]
use lang::int::{u8, u64, usize};
use lang::option::Option;
pub fn main() -> u8 { let mut o = Option::Some(5u8); match &mut o { Option::Some(v) => { let y = o; *v = 1u8; 0u8 }, Option::None => 1u8 } }
