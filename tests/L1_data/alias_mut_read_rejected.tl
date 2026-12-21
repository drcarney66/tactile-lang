//! A read of a place a live mutable reference holds.
#![oracle(check_err("borrow-conflict"))]
use lang::int::{u8, u64, usize};
pub fn main() -> u8 { let mut x = 5u8; let r = &mut x; let y = x; *r = 1u8; y }
