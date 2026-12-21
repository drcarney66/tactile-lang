//! What a closure value returns may be what it captured: `q` borrows `x`. A call of a closure
//! value carried nothing.
#![oracle(check_err("borrow-conflict"))]

use lang::int::{u8, u64};

pub struct C { pub n: u64 }

fn view(c: &C) -> (n: u64)
    ensures n == c.n
{
    c.n
}

fn run() -> (r: bool)
    ensures r
{
    let mut x = C { n: 5u64 };
    let g = || &x;
    let q = g();
    let a = view(q);
    x.n = 7u64;
    let b = view(q);
    a == b
}

pub fn main() -> u8 {
    if run() { 1u8 } else { 0u8 }
}
