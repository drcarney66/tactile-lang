//! A tuple made with an array reference in it, used as a tuple holding a slice.
#![oracle(check_err("array-slice-mismatch"))]

use lang::int::u64;

fn len(t: (&[u64], u64)) -> u64 {
    if t.0.len() == 2usize { t.1 } else { 0u64 }
}

pub fn made() -> u64 {
    let a: [u64; 2] = [1u64, 2u64];
    let t = (&a, 1u64);
    len(t)
}
