//! A `&mut` borrowed with `&` is not passed on: the proof would lose the write made through it.
#![oracle(check_err("second-class-mut-ref"))]

use lang::int::{u8, u64, usize};
fn bump(x: &mut u64)
    ensures *x == 5u64
{ *x = 5u64; }
fn g(s: &mut u64)
    requires *s == 0u64
    ensures *s == 0u64
{
    let z = &s;
    bump(*z);
}
pub fn main() -> u8 {
    let mut a = 0u64;
    g(&mut a);
    assert(a == 0u64);
    if a == 0u64 { 0u8 } else { 1u8 }
}
