//! An argument writes the index of a `&mut self` receiver. The model wrote the receiver back at
//! the new index, and its bounds check gave `i < 2`; the machine leaves `i == 100`.
#![oracle(unproved("an index of a place passed by `&mut` changes before it is written back"))]

use lang::int::{u8, u64, usize};

pub struct P { pub x: u64 }

impl P {
    fn put(&mut self, v: u64) {
        self.x = v;
    }
}

pub fn run() with trap {
    let mut a = [P { x: 1u64 }, P { x: 1u64 }];
    let mut i = 0usize;
    a[i].put({ i = 100usize; 0u64 });
    assert i < 2usize;
}

pub fn main() -> u8 {
    0u8
}
