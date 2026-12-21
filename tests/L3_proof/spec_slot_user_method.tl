//! A user method named like a built-in sequence method checks nothing for its caller.
#![oracle(unproved("value may not fit its machine integer type"))]

use lang::int::{u64, u8};
use lang::seq::Seq;

pub struct S { pub n: u64 }
impl S {
    pub open(pub) ghost fn map(&self) -> Seq<u64> { Seq::singleton(self.n) }
}
pub open(pub) ghost fn inv(v: Seq<u8>) -> u8 requires v.len() > 0 { !(v.index_at(0)) }

pub law p(x: S) requires x.n == 1000u64 ensures Seq::singleton(x).fold(0u8, |acc: u8, s| inv(s.map())) == 0u8 by crush([inv]);

pub fn main() -> u8 { 0u8 }
