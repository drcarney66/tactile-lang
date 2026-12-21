//! `swap` moves the pushed element away from the end.
#![oracle(unproved("proof failed for law `f_safe_post_3`"))]
use lang::int::{u32, usize};
use std::alloc::vec::Vec;

pub fn f(v: &mut Vec<u32>, x: u32, y: u32) with Alloc
    ensures v.view().index_at(v.view().len() - 1usize) == x
{
    v.push(y);
    v.push(x);
    let n = v.len();
    if n >= 2usize && n - 1usize < v.len() { v.swap(n - 1usize, n - 2usize); }
}
