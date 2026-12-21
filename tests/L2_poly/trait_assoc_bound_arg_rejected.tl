//! `type Item: Eat<u32>` was met by an `Item` that is only `Eat<bool>`.
#![oracle(check_err("trait-bound-unsatisfied"))]

use lang::int::{u32, u8};
use lang::bool::bool;

trait Eat<T> { fn eat(&self, t: T) -> u32; }
struct B;
impl Eat<bool> for B { fn eat(&self, t: bool) -> u32 { 0u32 } }
trait Source { type Item: Eat<u32>; fn get(&self) -> Self::Item; }
struct S;
impl Source for S { type Item = B; fn get(&self) -> B { B } }
fn use_source<X: Source>(x: &X) -> u32 { x.get().eat(1u32) }

fn main() -> u8 { let s = S; let a = use_source(&s); 0u8 }
