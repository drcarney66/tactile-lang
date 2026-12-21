//! A `let`-bound closure that writes a captured variable stays `FnMut` when passed on.
#![oracle(check_err("fn-mut"))]

use lang::fnops::Fn;
use lang::int::{u8, u64};

fn once<effect E, F: Fn() with E>(f: F) with E { f(); }

pub fn main() -> u8 with trap {
    let mut n = 0u64;
    let g = || n += 1u64;
    let h = g;
    once(h);
    u8::truncate(n)
}
