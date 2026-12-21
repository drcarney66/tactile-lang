//! `for` items are the elements of an array, slice or vector, references to them behind a
//! reference, or what `IntoIter` gives; reading them is as the program the C back end builds.
#![oracle(faithful)]
#![run(0)]

use lang::int::{u8, u64, usize};
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;

pub struct S { pub n: u64 }

fn total(v: &Vec<u64>) -> u64 {
    let mut sum = 0u64;
    for x in v.iter() {
        let y: &u64 = x;
        sum = sum.wrapping_add(*y);
    }
    sum
}

pub fn main() -> u8 with Alloc {
    let mut v: Vec<u64> = Vec::new();
    v.push(3u64);
    v.push(4u64);
    let mut sum = total(&v);
    let a = [S { n: 5u64 }];
    for s in &a {
        sum = sum.wrapping_add(s.n);
    }
    for mut s in a {
        s.n = 1u64;
        sum = sum.wrapping_add(s.n);
    }
    for i in 0u64..3u64 {
        sum = sum.wrapping_add(i);
    }
    if sum == 16u64 { 0u8 } else { 1u8 }
}
