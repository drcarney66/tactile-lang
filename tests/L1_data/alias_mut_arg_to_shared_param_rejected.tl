//! `&mut *x` given to a `&` parameter borrows `*x`: `x` cannot change while the result is live. A
//! `&mut` argument lent nothing, so this passed and read the new value through the result.
#![oracle(check_err("borrow-conflict"))]

use lang::int::{u8, u64, usize};
use lang::copy::Copy;

fn head(s: &[u64]) -> u64 { if s.len() > 0usize { s[0usize] } else { 0u64 } }

fn id<'a>(s: &'a [u64]) -> &'a [u64] { s }

fn go(x: &mut [u64]) -> u64 {
    let r: &[u64] = id(&mut *x);
    if x.len() > 0usize { x[0usize] = 7u64; }
    head(r)
}

pub fn main() -> u8 {
    let mut x: [u64; 2usize] = [2u64, 3u64];
    let got: u64 = go(&mut x);
    if got == 2u64 { 0u8 } else if got == 7u64 { 7u8 } else { 9u8 }
}
