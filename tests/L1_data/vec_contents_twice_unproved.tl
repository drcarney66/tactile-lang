//! Two pushes append two elements, not one.
#![oracle(unproved("proof failed for law `f_safe_post_0`"))]
use lang::int::{u32, usize};
use std::alloc::vec::Vec;

pub fn f(v: &mut Vec<u32>, x: u32, y: u32) with Alloc
    ensures v.view() == old(v).view().push(x)
{
    v.push(x);
    v.push(y);
}
