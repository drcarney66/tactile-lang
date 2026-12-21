//! `Feeds<T>: Eat<T>` let an `impl Feeds<u32>` stand with only `Eat<bool>`.
#![oracle(check_err("supertrait-unsatisfied"))]

use lang::int::{u32, u8};
use lang::bool::bool;

trait Eat<T> { fn eat(&self, t: T) -> u32; }
trait Feeds<T>: Eat<T> {}

struct S;
impl Eat<bool> for S { fn eat(&self, t: bool) -> u32 { 0u32 } }
impl Feeds<u32> for S {}

fn main() -> u8 { 0u8 }
