//! Like `old_state_push_arg_unproved`, through a field: the value read before the argument is stale.
#![oracle(unproved("proof failed for law `add_safe_post_0`"))]
use lang::int::{u32, usize};
use std::alloc::vec::Vec;

pub struct C {
    pub items: Vec<u32>,
}

impl C {
    pub fn add(&mut self) with Alloc
        requires self.items.len() < 5usize
        ensures self.items.len() == old(self).items.len() + 1usize
    {
        self.items.push({ self.items.push(5u32); 1u32 });
    }
}
