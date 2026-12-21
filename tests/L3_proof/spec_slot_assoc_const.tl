//! An associated constant cannot pass for a value of its declared type unchecked: a law cannot
//! name it at all (it once bound to the global `C` of the same name).
#![oracle(unproved("unresolved path: S::C"))]

use lang::int::{u64, u8};
use lang::seq::Seq;

pub open(pub) ghost fn inv(v: Seq<u8>) -> u8 requires v.len() > 0 { !(v.index_at(0)) }
pub struct S { pub z: u8 }
pub const C: u64 = 1000;
impl S { pub const C: u8 = 1u8; }

pub law p() ensures inv(Seq::singleton(S::C)) == 0u8 by crush([inv]);

pub fn main() -> u8 { 0u8 }
