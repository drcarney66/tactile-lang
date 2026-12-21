//! A closure that hands its parameter to a `&mut` function is not given a `&S`.
#![oracle(check_err("type-mismatch"))]

use lang::int::{u8, u64, usize};
pub struct S { pub n: u64 }
impl S { pub fn set(&mut self) { self.n = 5u64; } }
fn bump(s: &mut S) { s.n = 5u64; }
fn g(s: &S) { let h = |x| bump(x); h(s); }
pub fn main() -> u8 {
    let a = S { n: 0u64 };
    g(&a);
    if a.n == 0u64 { 0u8 } else { 1u8 }
}
