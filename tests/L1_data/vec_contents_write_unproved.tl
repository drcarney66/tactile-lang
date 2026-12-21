//! A write after the push replaces the last element.
#![oracle(unproved("proof failed for law `f_safe_post_2`"))]
use lang::int::{u32, usize};
use std::alloc::vec::Vec;

pub fn f(v: &mut Vec<u32>, x: u32, y: u32) with Alloc
    ensures v.view().index_at(v.view().len() - 1usize) == x
{
    v.push(x);
    let n = v.len();
    v[n - 1usize] = y;
}
