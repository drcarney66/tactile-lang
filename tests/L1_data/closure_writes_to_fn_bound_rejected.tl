//! A closure that writes a captured variable is `FnMut`: an `Fn` parameter may call it through
//! shared references, so it is refused there.
#![oracle(check_err("fn-mut"))]

use lang::fnops::Fn;
use lang::int::{u8, u64};

fn once<effect E, F: Fn() with E>(f: F) with E { f(); }

pub fn main() -> u8 with trap {
    let mut n = 0u64;
    once(|| n += 1u64);
    u8::truncate(n)
}
