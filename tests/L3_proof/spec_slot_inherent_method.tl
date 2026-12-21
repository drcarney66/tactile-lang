//! An inherent method, not a trait method of the same name, types its argument.
#![oracle(unproved("value may not fit its machine integer type"))]

use lang::ghost_num::Nat;
use lang::int::{u64, u8};

pub struct S { pub z: u8 }
pub trait M { fn k(x: u64) -> u64; }
impl M for S { fn k(x: u64) -> u64 { 0u64 } }
impl S { pub open(pub) ghost fn k(x: u8) -> u8 { !x } }

pub law p() ensures S::k((200u8 as Nat) + 100) == 18446744073709551315u64 by crush([]);

pub fn main() -> u8 { 0u8 }
