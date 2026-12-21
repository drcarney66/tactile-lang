//! Two-state contracts on `&mut` parameters: `old(x)` is the entry value, `x` the value at return.
#![oracle(pass)]
use lang::int::{u32, usize};
use std::alloc::vec::Vec;

pub struct Counter {
    pub n: u32,
    pub items: Vec<u32>,
}

impl Counter {
    pub fn bump(&mut self)
        requires self.n < 9u32
        ensures self.n == old(self).n + 1u32
    {
        self.n += 1u32;
    }

    pub fn bump_twice(&mut self)
        requires self.n == 1u32
        ensures self.n == old(self).n + 2u32
    {
        self.bump();
        self.bump();
    }

    pub fn set_item(&mut self)
        requires self.items.len() > 0usize
        ensures self.n == old(self).n && self.items.len() == old(self).items.len()
    {
        self.items[0usize] = 5u32;
    }

    pub fn set_n(&mut self)
        ensures self.items.view() == old(self).items.view()
    {
        self.n = 5u32;
    }

    pub fn add(&mut self, x: u32) with Alloc
        requires self.items.len() < 9usize
        ensures self.n == old(self).n
        ensures self.items.len() == old(self).items.len() + 1usize
    {
        self.items.push(x);
    }

    /// An argument that only reads the receiver leaves the push fact standing.
    pub fn add_len(&mut self) with Alloc
        requires self.items.len() < 9usize
        ensures self.n == old(self).n
        ensures self.items.len() == old(self).items.len() + 1usize
    {
        self.items.push(u32::truncate(self.items.len()));
    }

    pub fn count(&mut self)
        requires self.n == 0u32
    {
        let mut i = 0u32;
        while i < 3u32
            invariant old(self).n == 0u32 && self.n == i && i <= 3u32
            decreases 3u32 - i
        {
            i += 1u32;
            self.n = i;
        }
        assert(old(self).n == 0u32 && self.n == 3u32);
    }
}

pub fn bump_ref(x: &mut u32)
    requires *x < 9u32
    ensures *x == *old(x) + 1u32
{
    *x += 1u32;
}
