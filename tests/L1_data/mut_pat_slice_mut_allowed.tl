//! Slice and array patterns under `&mut` bind `&mut` elements.
#![oracle(faithful)]
#![run(0)]

use lang::int::{u8, u64, usize};
use lang::option::Option;

fn f(s: &mut [u64]) {
    match s {
        [first, ..] => *first = 1u64,
        [] => {}
    }
}
fn g(s: &mut Option<[u64; 2]>) {
    match s {
        Option::Some([a, b]) => { *a += *b; }
        Option::None => {}
    }
}
fn h(s: &mut [u64; 2]) {
    let [a, b] = s;
    *b = *a;
}

pub fn main() -> u8 {
    0u8
}
