#![oracle(unproved("`Vec::new` is modelled as std's"))]
//! H5: `Vec` is another crate's here, so `Vec::new` may not return an empty vector.
use lang::int::{u8, usize};
use elsewhere::Vec;

pub fn f() -> (r: usize)
    ensures r == 0usize
{
    let v = Vec::new();
    v.len()
}

pub fn main() -> u8 { 0u8 }
