//! A field written through an index changes the element.
#![oracle(unproved("proof failed for law `f_safe_post_4`"))]
use lang::int::{u32, usize};
use std::alloc::vec::Vec;

pub struct S { pub a: u32 }
pub fn f(v: &mut Vec<S>, x: u32, y: u32) with Alloc
    ensures v.view().index_at(v.view().len() - 1usize).a == x
{
    v.push(S { a: x });
    let n = v.len();
    v[n - 1usize].a = y;
}
