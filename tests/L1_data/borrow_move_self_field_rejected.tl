//! A method taking `self` called on a field reached through `&self` moved the field out from behind
//! the reference.
#![oracle(check_err("move-out-of-ref"))]

use lang::int::{u32, u8};
use std::alloc::vec::Vec;

struct Inner { v: Vec<u32> }

impl Inner {
    fn done(self) {}
}

struct S { a: Inner }

impl S {
    pub fn f(&self) {
        self.a.done();
    }
}

fn main() -> u8 { 0u8 }
