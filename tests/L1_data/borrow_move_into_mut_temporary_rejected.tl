//! `&mut` of a value that is not a place was never evaluated, so what it moved stayed usable.
#![oracle(check_err("use-after-move"))]

use lang::int::{u32, u8};
use std::alloc::vec::Vec;

struct W { v: Vec<u32> }

fn wrap(v: Vec<u32>) -> W { W { v } }
fn bump(w: &mut W) {}
fn take(v: Vec<u32>) {}

pub fn f(v: Vec<u32>) {
    bump(&mut wrap(v));
    take(v);
}

fn main() -> u8 { 0u8 }
