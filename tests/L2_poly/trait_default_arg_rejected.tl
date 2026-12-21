//! `impl Same<u32>` met `X: Same`, which is `Same<X>`.
#![oracle(check_err("trait-bound-unsatisfied"))]

use lang::int::{u32, u8};
use lang::bool::bool;

trait Same<Rhs = Self> { fn same(&self, r: &Rhs) -> bool; }
struct Tok { n: u32 }
impl Same<u32> for Tok { fn same(&self, r: &u32) -> bool { self.n == *r } }
fn use_same<X: Same>(a: &X, b: &X) -> bool { a.same(b) }

fn main() -> u8 { let t = Tok { n: 3u32 }; let d = use_same(&t, &t); 0u8 }
