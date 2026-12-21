//! A blanket `impl` whose bound binds an associated type took a type that binds another.
#![oracle(check_err("trait-bound-unsatisfied"))]

use lang::int::{u32, u8, usize};

pub struct S {}
pub trait Give { type Out; fn give(&self) -> Self::Out; }
impl Give for S { type Out = bool; fn give(&self) -> bool { true } }
trait Get { fn get(&self) -> u64; }
impl<I: Give<Out = u64>> Get for I { fn get(&self) -> u64 { self.give() } }
pub fn f() -> (r: u64) with div { let s = S {}; s.get() }
fn main() -> u8 with div { if f() == 1u64 { 0u8 } else { 1u8 } }
