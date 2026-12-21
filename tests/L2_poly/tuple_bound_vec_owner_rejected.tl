//! A tuple `impl`'s `T: Copy` was not checked, so a `Vec` was given two owners.
#![oracle(check_err("trait-bound-unsatisfied"))]

use lang::int::{u32, u8, usize};
use lang::copy::Copy;
use std::alloc::vec::Vec;

pub trait Dup<R> { fn dup(self) -> R; }
impl<T: Copy> Dup<(T, T)> for (T,) { fn dup(self) -> (T, T) { let (a,) = self; (a, a) } }
fn go<S: Dup<(Vec<u32>, Vec<u32>)>>(s: S) -> (Vec<u32>, Vec<u32>) { s.dup() }

fn set5(mut a: Vec<u32>) {
    if a.len() > 0usize { a[0usize] = 5u32; }
}

fn peek(b: &Vec<u32>) -> (r: u32)
    requires b.len() > 0usize
    ensures r == b[0usize]
{
    b[0usize]
}

// Proven: `requires` holds at the only call site, so `ensures r` holds.
fn same(x: u32, y: u32) -> (r: bool)
    requires x == y
    ensures r == true
{
    x == y
}

// `a` and `b` are two separate owners here, so writing `a` leaves `b` alone.
fn step(a: Vec<u32>, b: Vec<u32>) -> u8 {
    if b.len() > 0usize {
        let x = peek(&b);
        set5(a);
        let y = peek(&b);
        if same(x, y) { 0u8 } else { 42u8 }
    } else {
        0u8
    }
}

pub fn run() -> u8 with Alloc {
    let mut v: Vec<u32> = Vec::new();
    v.push(1u32);
    let p = go((v,));
    let (a, b) = p;
    step(a, b)
}

fn main() -> u8 with Alloc { run() }
