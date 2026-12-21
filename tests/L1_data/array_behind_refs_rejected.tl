//! `&&[u64; 2]` used as `&&[u64]`: the array is behind a second reference.
#![oracle(check_err("array-slice-mismatch"))]

use lang::int::u64;

fn len(s: &&[u64]) -> u64 {
    if (*s).len() == 2usize { 1u64 } else { 0u64 }
}

pub fn behind() -> u64 {
    let a: [u64; 2] = [1u64, 2u64];
    let r: &[u64; 2] = &a;
    len(&r)
}
