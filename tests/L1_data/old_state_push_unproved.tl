//! A pushed vector does not have its entry view.
#![oracle(unproved("proof failed for law `f_safe_post_0`"))]
use lang::int::{u32, usize};
use std::alloc::vec::Vec;

pub struct Counter {
    pub n: u32,
    pub items: Vec<u32>,
}

impl Counter {
    pub fn f(&mut self) with Alloc
        ensures self.items.view() == old(self).items.view()
    {
        self.items.push(1u32);
    }
}
