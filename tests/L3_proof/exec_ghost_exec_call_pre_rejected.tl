//! A call of an `exec` fn in ghost code owes its `requires` too.
#![oracle(unproved("call_pre"))]

use lang::int::{u8, u64};

ghost fn small(x: u64) -> (r: u64)
    requires x < 10u64
    ensures r == x
{ x }

fn need(x: u64) -> (r: u64)
    requires x < 10u64
    ensures r == x
{ x }

fn g(ghost x: u64) { }
fn f() { g(ghost need(100u64)); }
pub fn main() -> u8 { 0u8 }
