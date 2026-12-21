//! A std `Vec` pushed to while a shared borrow of it is live, in a single file. The file alone does
//! not say that `push` takes `&mut self`, and this proved `pass`: `f` returns 1.
#![oracle(check_err("borrow-conflict"))]

use lang::int::{u8, u32, usize};
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;

pub fn idr(x: &Vec<u32>) -> (r: &Vec<u32>)
    ensures r.view() == x.view()
{ x }

pub fn peek(v: &Vec<u32>) -> (n: usize)
    ensures n == v.len()
{ v.len() }

pub fn f() -> (n: usize) with Alloc
    ensures n == 0usize
{
    let mut v: Vec<u32> = Vec::new();
    let z = peek(&v);
    let r = idr(&v);
    v.push(1u32);
    if z == 0usize { peek(r) } else { 0usize }
}

fn main() -> u8 with Alloc {
    if f() == 0usize { 0u8 } else { 1u8 }
}
