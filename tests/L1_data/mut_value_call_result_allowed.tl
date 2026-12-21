//! An owned value out of a closure may be written.
#![oracle(faithful)]
#![run(0)]

use lang::int::{u8, u64};
use lang::option::Option;

pub struct S { pub n: u64 }

pub fn main() -> u8 {
    let o = Option::Some(S { n: 0u64 });
    let mut y = o.map(|x| x).unwrap();
    y.n = 5u64;
    if y.n == 5u64 { 0u8 } else { 1u8 }
}
