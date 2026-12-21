//! `std::default::default` calls `W::default` back though `W` is only its result, so an `impl` of a
//! library trait may declare no effect the trait's method does not: here `f` would reach `World`.
#![oracle(check_err("row-outgrows-boundary"))]

use lang::int::{u8, u64};
use lang::world::World;
use std::default::Default;

#[syscall("getpid")]
fn getpid() -> u64 with World;

pub struct W { pub v: u64 }

impl Default for W {
    fn default() -> W with World { W { v: getpid() } }
}

fn f() -> u64 with () { let w: W = std::default::default(); w.v }

pub fn main() -> u8 { 0u8 }
