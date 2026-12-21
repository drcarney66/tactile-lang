//! A closure's `&mut` parameter stands for a place the loan check cannot name, so the closure cannot
//! store a borrow through it: `t` dies when the closure returns, and `h` would keep it.
#![oracle(check_err("escaping-local-loan"))]

use lang::int::{u8, u64, usize};
use lang::copy::Copy;

pub struct Holder<'a> { pub r: &'a [u64] }

fn head(s: &[u64]) -> u64 { if s.len() > 0usize { s[0usize] } else { 0u64 } }

fn apply<F: FnOnce(&mut Holder)>(h: &mut Holder, f: F) { f(h) }

pub fn main() -> u8 {
    let arr: [u64; 2usize] = [7u64, 7u64];
    let mut h: Holder = Holder { r: &arr };
    apply(&mut h, |x: &mut Holder| { let t: [u64; 2usize] = [1u64, 2u64]; x.r = &t; });
    let got: u64 = head(h.r);
    if got == 7u64 { 0u8 } else { 9u8 }
}
