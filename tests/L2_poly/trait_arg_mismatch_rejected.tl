//! `impl Give<bool>` met `X: Give<u32>`: a bool was returned as a u32.
#![oracle(check_err("trait-bound-unsatisfied"))]

use lang::int::{u32, u8};
use lang::bool::bool;

struct S;
trait Give<R> { fn give(&self) -> R; }
impl Give<bool> for S { fn give(&self) -> bool { true } }
fn go<X: Give<u32>>(x: &X) -> u32 { x.give() }
pub fn f() -> (r: u32) ensures r <= 4294967295u32 { let s = S; go(&s) }

fn main() -> u8 { 0u8 }
