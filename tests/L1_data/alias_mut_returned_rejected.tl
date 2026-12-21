//! A value borrowed through a mutable reference returned from the function.
#![oracle(check_err("escaping-local-loan"))]
use lang::int::{u8, u64, usize};
pub struct C { pub n: u8 }
fn get(c: &mut C) -> &u8 { &c.n }
pub fn main() -> u8 { let mut c = C { n: 1u8 }; let s = get(&mut c); c.n = 5u8; *s }
