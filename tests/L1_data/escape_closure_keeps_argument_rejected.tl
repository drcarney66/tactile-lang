//! What a closure's argument borrows may end with the call, so the body may not put it in a
//! variable it captured.
#![oracle(check_err("escaping-local-loan"))]

use lang::int::{u8, u64, usize};

fn f(n: u64) -> u64 {
    let start = [0u64];
    let mut out: &[u64] = &start;
    let mut keep = |x: &[u64]| { out = x; };
    for i in 0u64..n {
        let a = [i];
        keep(&a);
    }
    out[0usize]
}

pub fn main() -> u8 { 0u8 }
