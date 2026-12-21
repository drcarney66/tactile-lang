//! A use of a place held through a reborrow.
#![oracle(check_err("borrow-conflict"))]
use lang::int::{u8, u64, usize};
pub fn main() -> u8 { let mut x = 5u8; let r = &mut x; let q = &mut *r; let y = *r; *q = 1u8; y }
