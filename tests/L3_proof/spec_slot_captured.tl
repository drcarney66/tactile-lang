//! A captured value is typed by the binding the closure saw, not a later one.
#![oracle(unproved("value may not fit its machine integer type"))]

use lang::int::{u64, u8};
use lang::seq::Seq;

pub open(pub) ghost fn inv(v: Seq<u8>) -> u8 requires v.len() > 0 { !(v.index_at(0)) }

pub law p() ensures { let y = 1000u64; let f = |z: u8| y; let y = 5u8; inv(Seq::singleton(0u8).map(f)) } == 0u8 by crush([inv]);

pub fn main() -> u8 { 0u8 }
