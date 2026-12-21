//! A write through a borrow of a field is seen by the post state.
#![oracle(unproved("proof failed for law `f_safe_post_0`"))]
use lang::int::{u32, usize};
use std::alloc::vec::Vec;

pub struct Counter {
    pub n: u32,
    pub items: Vec<u32>,
}

impl Counter {
    pub fn f(&mut self)
        ensures self.n == old(self).n
    {
        let r = &mut self.n;
        *r = 5u32;
    }
}
