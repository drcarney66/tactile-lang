//! A push in the argument of a push: the old contents are not those before the outer one.
#![oracle(unproved("proof failed for law `f_safe_post_0`"))]
use lang::int::{u32, usize};
use std::alloc::vec::Vec;

pub fn f(v: &mut Vec<u32>) with Alloc
    ensures v.view() == old(v).view().push(1u32)
{
    v.push({ v.push(5u32); 1u32 });
}
