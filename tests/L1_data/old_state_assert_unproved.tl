//! `old(x)` in a body is the entry value, never the current one.
#![oracle(unproved("proof failed for law `f_safe_assert_0`"))]
use lang::int::{u32, usize};
use std::alloc::vec::Vec;

pub struct Counter {
    pub n: u32,
    pub items: Vec<u32>,
}

impl Counter {
    pub fn f(&mut self) {
        self.n = 5u32;
        assert(self.n == old(self).n);
    }
}
