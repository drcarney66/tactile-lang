//! A `&mut` is not moved out from behind `&` and written through.
#![oracle(check_err("second-class-mut-ref"))]

use lang::int::{u8, u64, usize};
pub struct S { pub n: u64 }
impl S { pub fn set(&mut self) { self.n = 5u64; } }
fn bump(s: &mut S) { s.n = 5u64; }
fn g(s: &mut S) {
    let z = &s;
    let m = *z;
    m.n = 5u64;
}
pub fn main() -> u8 {
    let mut a = S { n: 0u64 };
    g(&mut a);
    if a.n == 0u64 { 0u8 } else { 1u8 }
}
