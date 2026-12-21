//! The argument calls `pw` too, so the vector grows by two and holds `5` before `1`.
#![oracle(unproved("proof failed for law `g_safe_post_0`"))]
use lang::int::{u32, usize};
use std::alloc::vec::Vec;

pub fn pw(v: &mut Vec<u32>, x: u32) with Alloc
    ensures v.view() == old(v).view().push(x)
{
    v.push(x);
}

pub fn g(v: &mut Vec<u32>) with Alloc
    ensures v.view() == old(v).view().push(1u32)
{
    pw(v, { pw(v, 5u32); 1u32 });
}
