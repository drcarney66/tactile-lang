//! A write to a place a live mutable reference holds.
#![oracle(check_err("borrow-conflict"))]
use lang::int::{u8, u64, usize};
pub fn main() -> u8 { let mut x = 5u8; let r = &mut x; x = 3u8; *r }
