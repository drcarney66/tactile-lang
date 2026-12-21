//! A `Vec` met `Copy` through a supertrait no `impl` gave it, and got two owners.
#![oracle(check_err("supertrait-unsatisfied"))]

use lang::int::{u32, u8, usize};
use lang::copy::Copy;
use std::alloc::vec::Vec;

pub trait Dupable: Copy {}
impl Dupable for Vec<u32> {}
fn two<T: Dupable + ?Discard>(x: T) -> (T, T) { (x, x) }

fn set5(mut a: Vec<u32>) {
    if a.len() > 0usize { a[0usize] = 5u32; }
}

fn peek(b: &Vec<u32>) -> (r: u32)
    requires b.len() > 0usize
    ensures r == b[0usize]
{
    b[0usize]
}

fn same(x: u32, y: u32) -> (r: bool)
    requires x == y
    ensures r == true
{
    x == y
}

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
    let p = two(v);
    let (a, b) = p;
    step(a, b)
}

fn main() -> u8 with Alloc { run() }
