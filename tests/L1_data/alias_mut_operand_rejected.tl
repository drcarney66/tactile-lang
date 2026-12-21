//! An operand read before a later one writes through the live reference.
#![oracle(check_err("borrow-conflict"))]
use lang::int::{u8, u64, usize};
pub fn main() -> u8 { let mut x = 5u8; let r = &mut x; if x <= 100u8 { x + { *r = 250u8; 10u8 } } else { 0u8 } }
