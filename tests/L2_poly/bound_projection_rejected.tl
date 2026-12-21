//! An associated type nothing bounds meets no bound: copying `S::Item` would copy a `Vec`.
#![oracle(check_err("trait-bound-unsatisfied"))]

use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;

pub trait Source {
    type Item;
    fn get(self) -> Self::Item;
}
pub struct One { pub v: Vec<u32> }
impl Source for One {
    type Item = Vec<u32>;
    fn get(self) -> Vec<u32> { self.v }
}

fn dup<T: Copy>(x: T) -> (T, T) { (x, x) }
fn dup_item<S: Source>(s: S) -> (S::Item, S::Item) { dup(s.get()) }

pub fn main() -> u8 with Alloc {
    let mut v: Vec<u32> = Vec::new();
    v.push(1u32);
    let p = dup_item(One { v });
    0u8
}
