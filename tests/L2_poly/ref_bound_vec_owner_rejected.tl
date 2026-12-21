//! `&W` met `Take`, whose method takes `self` by value, so a `Vec` was given two owners.
#![oracle(check_err("trait-bound-unsatisfied"))]

use lang::int::{u32, u8, usize};

linear struct Tok { n: u32 }
fn mk() -> Tok { Tok { n: 1u32 } }
fn eat(t: Tok) -> u32 { let Tok { n } = t; n }
use std::alloc::vec::Vec;
pub struct W { v: Vec<u32> }
pub trait Take { fn take(self) -> Vec<u32>; }
impl Take for W { fn take(self) -> Vec<u32> { self.v } }
fn go<S: Take>(s: S) -> Vec<u32> { s.take() }
pub fn f(w: W) -> (Vec<u32>, W) { let a = go(&w); (a, w) }
fn main() -> u8 { 0u8 }
