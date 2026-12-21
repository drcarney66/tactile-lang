//! A `&mut` local may not be re-pointed at what a loop iteration declares.
#![oracle(check_err("escaping-local-loan"))]

use lang::int::{u8, u64, usize};

fn f(n: u64) -> u64 with div + trap {
    let mut a: [u64; 2usize] = [7u64, 7u64];
    let mut r: &mut [u64] = &mut a;
    let mut i: u64 = 0u64;
    while i < n decreases n - i {
        let mut t: [u64; 2usize] = [i, i];
        r = &mut t;
        i += 1u64;
    }
    r[0usize]
}

pub fn main() -> u8 with div + trap {
    u8::truncate(f(3u64) % 251u64)
}
