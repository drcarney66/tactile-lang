//! A `&mut` behind `&` is not passed on, so no postcondition is proven across the lost write.
#![oracle(check_err("second-class-mut-ref"))]

use lang::int::{u8, u64, usize};
pub struct S { pub n: u64 }
fn bump(s: &mut S)
    ensures s.n == 5u64
{ s.n = 5u64; }
fn g(s: &mut S)
    requires s.n == 0u64
    ensures s.n == 0u64
{
    let z = &s;
    bump(*z);
}
pub fn main() -> u8 {
    let mut a = S { n: 0u64 };
    g(&mut a);
    assert(a.n == 0u64);
    if a.n == 0u64 { 0u8 } else { 1u8 }
}
