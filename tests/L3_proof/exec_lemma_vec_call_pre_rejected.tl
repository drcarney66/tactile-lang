//! A lemma call whose `requires` is false owes it, though the `assert` holds without the lemma.
#![oracle(unproved("call_pre"))]

use lang::int::{u8, usize};
use lang::seq::Seq;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::cmp::View;

law pushed_len(s: Seq<u8>, t: Seq<u8>)
    requires t == s.push(2u8)
    ensures t.len() == s.len() + 1
{ }

fn add_one(v: Vec<u8>) -> (out: Vec<u8>) with Alloc
    requires v.len() < 100usize
    ensures out.view().len() == v.view().len() + 1
{
    let ghost s0 = v.view();
    let mut out = v;
    out.push(1u8);
    assert(out.view().len() == s0.len() + 1) by { pushed_len(s0, out.view()); by crush };
    out
}
pub fn main() -> u8 { 0u8 }
