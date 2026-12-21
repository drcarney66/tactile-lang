//! A `where` clause bounds a parameter by `FnMut` as an inline bound does: a closure that writes
//! what it captured may be passed to it.
#![oracle(unproved("calling a closure or function value is not supported"))]

use lang::fnops::FnMut;
use lang::int::{u8, u64};

fn each<F>(n: u64, mut f: F) where F: FnMut(u64) {
    f(n);
}

pub fn main() -> u8 with trap {
    let mut n = 0u64;
    each(3u64, |x| n += x);
    u8::truncate(n)
}
