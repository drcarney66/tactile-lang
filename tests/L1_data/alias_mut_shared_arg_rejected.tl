//! A shared argument held while a later argument writes through a mutable reference.
#![oracle(check_err("borrow-conflict"))]
use lang::int::{u8, u64, usize};
fn bump(p: &mut u8) -> u8 { *p = 100u8; 1u8 }
fn f(a: &u8, b: u8) -> u8 { *a }
pub fn main() -> u8 { let mut x = 5u8; let r = &mut x; f(&x, bump(r)) }
