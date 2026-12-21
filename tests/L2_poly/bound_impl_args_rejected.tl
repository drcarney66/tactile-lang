//! An `impl` for some arguments of a type says nothing of the others: `S<Vec<u32>>` is not `Copy`
//! because `S<Option<T>>` is.
#![oracle(check_err("trait-bound-unsatisfied"))]

use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;

pub struct S<T> { pub v: T }
impl<T: Copy> Copy for S<Option<T>> {}

fn dup<T: Copy>(x: T) -> (T, T) { (x, x) }

pub fn main() -> u8 with Alloc {
    let mut v: Vec<u32> = Vec::new();
    v.push(1u32);
    let p = dup(S { v });
    0u8
}
