//! A write to the collection while it is being indexed.
#![oracle(check_err("borrow-conflict"))]
use lang::int::{u8, u64, usize};
pub fn main() -> u8 { let mut a = [1u8, 2u8]; let r = &mut a; a[{ *r = [9u8, 9u8]; 0usize }] }
