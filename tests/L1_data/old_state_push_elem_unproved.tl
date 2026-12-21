//! `v[0].push(x)` forgets `v`; it does not make `v` one longer than the old `v[0]`.
#![oracle(unproved("proof failed for law `f_safe_post_2`"))]
use lang::int::{u32, usize};
use std::alloc::vec::Vec;

pub fn f(v: &mut Vec<Vec<u32>>) -> (n: usize) with Alloc
    requires v.len() == 3usize && v[0usize].len() < 5usize
    ensures v.len() == n + 1usize
{
    let k = v[0usize].len();
    v[0usize].push(7u32);
    k
}
