//! An element write changes the view of the vector.
#![oracle(unproved("proof failed for law `f_safe_post_1`"))]
use lang::int::{u32, usize};
use std::alloc::vec::Vec;

pub struct Counter {
    pub n: u32,
    pub items: Vec<u32>,
}

impl Counter {
    pub fn f(&mut self)
        requires self.items.len() > 0usize
        ensures self.items.view() == old(self).items.view()
    {
        self.items[0usize] = 5u32;
    }
}
