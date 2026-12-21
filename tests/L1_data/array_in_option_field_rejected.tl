//! An `Option<&[u64; 2]>` stored as an `Option<&[u64]>`: only the array reference itself converts,
//! so the field would be read with the wrong layout.
#![oracle(check_err("array-slice-mismatch"))]

use lang::int::u64;
use lang::option::Option;

pub struct Holder<'a> {
    pub f: Option<&'a [u64]>,
}

pub fn read(h: Holder) -> u64 {
    match h.f {
        Option::Some(s) => if s.len() > 1usize { s[1usize] } else { 0u64 },
        Option::None => 0u64,
    }
}

pub fn store() -> u64 {
    let a: [u64; 2] = [1u64, 2u64];
    let inner: Option<&[u64; 2]> = Option::Some(&a);
    let h = Holder { f: inner };
    read(h)
}
