//! Elements an array pattern binds under `&mut` are written through, in the program the C back end builds.
#![oracle(faithful)]
#![run(0)]

use lang::int::{u8, u64, usize};

fn f(s: &mut [u64; 2]) {
    match s {
        [a, _] => *a = 5u64,
    }
}

pub fn main() -> u8 {
    let mut x = [0u64; 2];
    f(&mut x);
    if x[0usize] == 5u64 { 0u8 } else { 1u8 }
}
