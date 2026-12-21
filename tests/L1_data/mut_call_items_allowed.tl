//! Function items are passed to `Fn` bounds that pass what they take.
#![oracle(faithful)]

use lang::int::{u8, u64};

pub struct S { pub n: u64 }

fn bump(s: &mut S) { s.n = 5u64; }

fn get(s: &S) -> u64 { s.n }

fn apply<F: Fn(&mut S)>(x: &mut S, f: F) { f(x); }

fn look<F: Fn(&S) -> u64>(x: &S, f: F) -> u64 { f(x) }

pub fn use_items(a: &mut S) -> u64 {
    apply(a, bump);
    let v = look(a, get);
    let w = look(a, get);
    v.wrapping_add(w)
}
