//! `put` stores into its `&mut` parameter through an inline borrow, so `make` leaves a pointer to
//! its dead local in the caller's slice. This passed, and the x86_64 binary read `clobber`'s frame.
#![oracle(check_err("escaping-local-loan"))]

use lang::int::{u8, u64, usize};
use lang::copy::Copy;

pub struct Holder<'a> { pub r: &'a [u64] }

impl<'a> Copy for Holder<'a> {}

fn head(s: &[u64]) -> u64 { if s.len() > 0usize { s[0usize] } else { 0u64 } }

fn put<'a>(h: &mut Holder<'a>, y: &'a [u64]) {
    (&mut *h).r = y;
}

fn set<'a>(d: &mut [Holder<'a>], y: &'a [u64]) {
    if d.len() > 0usize { put(&mut d[0usize], y); }
}

fn make<'a>(d: &mut [Holder<'a>]) {
    let t: [u64; 2usize] = [1u64, 2u64];
    let a: [&[u64]; 2usize] = [&t; 2usize];
    set(d, a[0usize]);
}

fn clobber() -> u64 {
    let u: [u64; 2usize] = [40u64, 41u64];
    head(&u)
}

pub fn main() -> u8 {
    let arr: [u64; 2usize] = [7u64, 7u64];
    let mut hs: [Holder; 1usize] = [Holder { r: &arr }];
    make(&mut hs);
    let h: Holder = hs[0usize];
    let c: u64 = clobber();
    let got: u64 = head(h.r);
    if c != 40u64 { 99u8 } else if got == 1u64 { 0u8 } else if got == 40u64 { 40u8 } else { 9u8 }
}
