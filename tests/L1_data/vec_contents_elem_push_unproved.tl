//! A `push` through an element of a vector changes what the vector holds.
#![oracle(unproved("proof failed for law `f_safe_post_2`"))]
use lang::int::{u32, usize};
use std::alloc::vec::Vec;

pub fn f(v: &mut Vec<Vec<u32>>, w: Vec<u32>) with Alloc
    requires w.len() == 0usize
    ensures v.view().index_at(v.view().len() - 1usize).len() == 0usize
{
    v.push(w);
    let n = v.len();
    v[n - 1usize].push(1u32);
}
