//! A closure passed directly to a function keeps its captures borrowed while the result, which
//! holds it, is live.
#![oracle(check_err("borrow-conflict"))]

use lang::fnops::Fn;
use lang::int::{u8, u64};

pub struct C { pub n: u64 }
pub struct H<F> { pub f: F }

fn hold<F: Fn(u64) -> u64>(f: F) -> H<F> {
    H { f }
}

pub fn main() -> u8 {
    let mut x = C { n: 5u64 };
    let h = hold(|y: u64| -> u64 { x.n });
    x.n = 7u64;
    let kept = h;
    0u8
}
