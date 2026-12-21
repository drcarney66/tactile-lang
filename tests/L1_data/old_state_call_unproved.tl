//! What a callee changed is not the entry value of the caller.
#![oracle(unproved("proof failed for law `f_safe_post_0`"))]
use lang::int::{u32, usize};
use std::alloc::vec::Vec;

pub struct Counter {
    pub n: u32,
    pub items: Vec<u32>,
}

impl Counter {
    pub fn set(&mut self)
        ensures self.n == 7u32
    {
        self.n = 7u32;
    }

    pub fn f(&mut self)
        ensures self.n == old(self).n
    {
        self.set();
    }
}
