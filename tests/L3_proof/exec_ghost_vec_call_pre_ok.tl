//! A ghost call's `requires` over a chain of `Vec::push`es, which the function model proves when the
//! safety walk cannot.
#![oracle(pass)]

use lang::int::{u8, usize};
use lang::seq::Seq;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::cmp::View;

ghost fn eight(s: Seq<u8>, t: Seq<u8>) -> (r: Seq<u8>)
    requires t == s.push(1u8).push(2u8).push(3u8).push(4u8).push(5u8).push(6u8).push(7u8).push(8u8)
    ensures r == t
{ t }

fn add_eight(v: Vec<u8>) -> (out: Vec<u8>) with Alloc
    requires v.len() < 100usize
    ensures v.len() < 100usize
{
    let ghost s0 = v.view();
    let mut out = v;
    out.push(1u8);
    out.push(2u8);
    out.push(3u8);
    out.push(4u8);
    out.push(5u8);
    out.push(6u8);
    out.push(7u8);
    out.push(8u8);
    let ghost y = eight(s0, out.view());
    out
}
pub fn main() -> u8 { 0u8 }
