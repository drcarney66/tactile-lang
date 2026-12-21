//! The index of an element write writes the array it indexes. The model updated the array as it
//! was before the index ran, losing that write.
#![oracle(unproved("an index that writes the place it indexes"))]

use lang::int::{u8, u64, usize};

pub struct S { pub items: [u64; 4] }

impl S {
    pub open(pub) fn first(&mut self) -> (r: usize)
        ensures r == 1usize
    {
        self.items[0usize] = 9u64;
        1usize
    }
}

pub open(pub) fn put(s: &mut S)
    ensures s.items[0] == old(s).items[0]
{
    s.items[s.first()] = 5u64;
}

pub fn main() -> u8 {
    0u8
}
