//! `N` in the law is its `const` parameter, not the global of that name.
#![oracle(unproved("a generic parameter of a law or ghost function is named like an item: N"))]

pub const N: usize = 100usize;

pub law n_is_100<const N: usize>()
    ensures N == 100usize
    by crush([]);

pub fn main() -> u8 { 0u8 }
