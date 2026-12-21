//! A push through a reborrow changes the same vector.
#![oracle(unproved("proof failed for law `f_safe_post_0`"))]
use lang::int::{u32, usize};
use std::alloc::vec::Vec;

pub fn f(v: &mut Vec<u32>, x: u32) with Alloc
    ensures v.view().index_at(v.view().len() - 1usize) == x
{
    v.push(x);
    let p = &mut *v;
    p.push(7u32);
}
