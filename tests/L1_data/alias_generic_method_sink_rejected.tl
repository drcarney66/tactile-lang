//! A generic method writes `x` into the `T` field of a struct that also holds a concrete reference.
//! `put`'s caller did not track that store, so `keep` left a pointer to its local in `*h`.
#![oracle(check_err("escaping-local-loan"))]

use lang::int::{u8, u64, usize};
use lang::copy::Copy;

pub struct Slot<T> { pub v: T }
pub struct Both<'a, T> { pub r: &'a u64, pub t: Slot<T> }

impl<T: Copy> Slot<T> {
    fn set(&mut self, x: T) { self.v = x; }
}

fn put<T: Copy>(b: &mut Both<T>, x: T) {
    b.t.set(x);
}

fn keep(h: &mut Both<&u64>) {
    let local: u64 = 3u64;
    put(h, &local);
}

pub fn main() -> u8 { 0u8 }
