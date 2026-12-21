//! Two closures passed to one call that both write one variable: the callee may run either while
//! it holds the other.
#![oracle(check_err("borrow-conflict"))]

use lang::fnops::FnOnce;
use lang::int::{u8, u64};

fn join<effect E, F: FnOnce() with E, G: FnOnce() with E>(f: F, g: G) with E { f(); g(); }

pub fn main() -> u8 with trap {
    let mut a = 0u64;
    join(|| a += 1u64, || a += 1u64);
    u8::truncate(a)
}
