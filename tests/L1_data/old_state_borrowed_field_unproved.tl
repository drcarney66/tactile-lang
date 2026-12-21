//! A `&mut` borrow of one field forgets that field, however deep.
#![oracle(unproved("proof failed for law `f_safe_post_0`"))]
use lang::int::{u32, usize};
use std::alloc::vec::Vec;

pub struct Inner {
    pub items: Vec<u32>,
}

pub struct Outer {
    pub inner: Inner,
    pub n: u32,
}

impl Outer {
    pub fn f(&mut self) with Alloc
        ensures self.inner.items.len() == old(self).inner.items.len()
    {
        self.inner.items.push(1u32);
    }
}
