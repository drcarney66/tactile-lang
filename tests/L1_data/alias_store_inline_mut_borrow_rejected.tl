//! `(&mut *h).r = y` stores into `*h` like `h.r = y`. The loan check found no place in it and let
//! `set_if` keep a borrow of another parameter, so the caller's `h.r` pointed into a dead loop slot
//! and the verified x86_64 binary read a later iteration's array (it exited 3, not 0).
#![oracle(check_err("escaping-local-loan"))]

use lang::int::{u8, u64, usize};
use lang::copy::Copy;

pub struct Holder<'a> { pub r: &'a [u64] }

fn head(s: &[u64]) -> u64 { if s.len() > 0usize { s[0usize] } else { 0u64 } }

fn set_if<'a>(h: &mut Holder<'a>, y: &'a [u64], c: bool) {
    if c { (&mut *h).r = y; }
}

fn inner(h: &mut Holder) -> u64 with div {
    let orig: &[u64] = h.r;
    let mut i: u64 = 0u64;
    while i < 3u64 {
        let t: [u64; 2usize] = [i.wrapping_add(1u64), i];
        set_if(h, &t, i == 0u64);
        i = i.wrapping_add(1u64);
    }
    // Value semantics: `h.r` is the `t` of the first iteration, `[1, 0]`.
    let res: u64 = head(h.r);
    *h = Holder { r: orig };
    res
}

fn mid(m: &mut [u64]) -> u64 with div {
    let mut h: Holder = Holder { r: &*m };
    inner(&mut h)
}

pub fn main() -> u8 with div {
    let mut arr: [u64; 2usize] = [7u64, 7u64];
    let got: u64 = mid(&mut arr);
    if got == 1u64 { 0u8 } else if got == 3u64 { 3u8 } else { 9u8 }
}
