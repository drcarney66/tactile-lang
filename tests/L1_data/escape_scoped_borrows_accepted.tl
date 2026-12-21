//! Borrows that stay within the scope of what they borrow: locals and temporaries of an iteration
//! used in it, references to outer data kept across iterations, `&[]`, and array constants.
#![oracle(pass)]

use lang::int::{u8, u64, usize};

const PAIR: [u64; 2usize] = [3u64, 4u64];

fn first(x: &[u64]) -> u64 {
    if x.len() > 0usize { x[0usize] } else { 0u64 }
}

fn f(n: u64, v: &[u64]) -> u64 with div + trap {
    let mut best: &[u64] = v;
    let mut fixed: &[u64] = &PAIR;
    let mut acc = 0u64;
    let mut i = 0u64;
    while i < n decreases n - i {
        let t = [i, i];
        let s: &[u64] = &t;
        let u: &[u64] = &[i];
        acc = acc ^ first(s) ^ first(u) ^ first(&[i, i]);
        best = if i < 3u64 { v } else { &[] };
        fixed = &PAIR;
        {
            let w: &[u64] = best;
            acc = acc ^ first(w);
        }
        i += 1u64;
    }
    acc ^ first(best) ^ first(fixed) ^ first(&[])
}

pub fn main() -> u8 { 0u8 }
