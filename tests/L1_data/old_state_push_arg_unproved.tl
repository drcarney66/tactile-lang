//! A push in the argument of a push to the same vector: the length grows by two, not one.
#![oracle(unproved("proof failed for law `f_safe_post_0`"))]
use lang::int::{u32, usize};
use std::alloc::vec::Vec;

pub fn f(v: &mut Vec<u32>) with Alloc
    requires v.len() < 5usize
    ensures v.len() == old(v).len() + 1usize
{
    v.push({ v.push(5u32); 1u32 });
}
