//! `&(&mut x).a` borrows `x.a`: `x.a` cannot change while `s` is live. No borrow was recorded for a
//! place behind an inline `&mut`, so this passed.
#![oracle(check_err("borrow-conflict"))]

use lang::int::{u8, u64, usize};

pub struct S { pub a: [u64; 2usize], pub n: u64 }

fn head(s: &[u64]) -> u64 { if s.len() > 0usize { s[0usize] } else { 0u64 } }

pub fn main() -> u8 {
    let mut x: S = S { a: [2u64, 3u64], n: 0u64 };
    let s: &[u64] = &(&mut x).a;
    x.a = [7u64, 7u64];
    let got: u64 = head(s);
    if got == 2u64 { 0u8 } else if got == 7u64 { 7u8 } else { 9u8 }
}
