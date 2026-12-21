//! One closure runs a `let`-bound closure that writes `a`, which the other reads.
#![oracle(check_err("borrow-conflict"))]

use lang::fnops::FnOnce;
use lang::int::{u8, u64};

fn join<effect E, F: FnOnce() with E, G: FnOnce() with E>(f: F, g: G) with E { f(); g(); }

pub fn main() -> u8 with trap {
    let mut a = 1u64;
    let mut inc = || a += 1u64;
    join(|| inc(), || { let x = a; });
    0u8
}
