//! An element lent to a function by `&mut` may come back changed.
#![oracle(unproved("proof failed for law `f_safe_post_4`"))]
use lang::int::{u32, usize};
use std::alloc::vec::Vec;

pub fn grow(w: &mut Vec<u32>) with Alloc { w.push(1u32); }
pub fn f(v: &mut Vec<Vec<u32>>, w: Vec<u32>) with Alloc
    requires w.len() == 0usize
    ensures v.view().index_at(v.view().len() - 1usize).len() == 0usize
{
    v.push(w);
    let n = v.len();
    grow(&mut v[n - 1usize]);
}
