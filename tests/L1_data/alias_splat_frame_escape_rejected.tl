//! `leak` stores a borrow of its local, held in a repeat array, into its caller's holder. This
//! passed: the loan check missed the store, and the x86_64 back end lost the frame pointer in `[x; N]`.
#![oracle(check_err("escaping-local-loan"))]

use lang::int::{u8, u64, usize};
use lang::copy::Copy;

pub struct Holder<'a> { pub r: &'a [u64] }

fn head(s: &[u64]) -> u64 { if s.len() > 0usize { s[0usize] } else { 0u64 } }

fn store<'a>(h: &mut Holder<'a>, y: &'a [u64]) {
    (&mut *h).r = y;
}

fn leak(h: &mut Holder) {
    let t: [u64; 2usize] = [1u64, 2u64];
    let a: [&[u64]; 2usize] = [&t; 2usize];
    store(h, a[0usize]);
}

fn clobber() -> u64 {
    let u: [u64; 2usize] = [40u64, 41u64];
    head(&u)
}

fn inner(h: &mut Holder) -> u64 {
    let orig: &[u64] = h.r;
    leak(h);
    let c: u64 = clobber();
    let res: u64 = head(h.r);
    *h = Holder { r: orig };
    if c == 40u64 { res } else { 0u64 }
}

fn mid(m: &mut [u64]) -> u64 {
    let mut h: Holder = Holder { r: &*m };
    inner(&mut h)
}

pub fn main() -> u8 {
    let mut arr: [u64; 2usize] = [7u64, 7u64];
    let got: u64 = mid(&mut arr);
    if got == 1u64 { 0u8 } else if got == 40u64 { 40u8 } else { 9u8 }
}
