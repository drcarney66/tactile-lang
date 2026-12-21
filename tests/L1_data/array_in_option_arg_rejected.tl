//! An `Option<&[u64; 2]>` passed where an `Option<&[u64]>` is taken.
#![oracle(check_err("array-slice-mismatch"))]

use lang::int::u64;
use lang::option::Option;

fn first(o: Option<&[u64]>) -> u64 {
    match o {
        Option::Some(s) => if s.len() > 0usize { s[0usize] } else { 0u64 },
        Option::None => 0u64,
    }
}

pub fn pass() -> u64 {
    let a: [u64; 2] = [1u64, 2u64];
    let p: Option<&[u64; 2]> = Option::Some(&a);
    first(p)
}
