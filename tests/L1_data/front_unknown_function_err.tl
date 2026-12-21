//! Front-end negative oracle: a call must name a declared function; the object would otherwise
//! call an undefined symbol, or a C library function the proof knows nothing about.
#![oracle(check_err("unknown-name"))]

use lang::int::u32;

pub fn main() -> (r: u32) {
    exit(3u32)
}
