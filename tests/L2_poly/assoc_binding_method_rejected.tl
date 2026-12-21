//! `X: Give<Out = u64>` was not checked at a call: a `bool` was returned as a `u64`.
#![oracle(check_err("type-mismatch"))]

use lang::int::{u32, u8, usize};

pub struct S {}
pub trait Give { type Out; fn give(&self) -> Self::Out; }
impl Give for S { type Out = bool; fn give(&self) -> bool { true } }
struct W { n: u8 }
impl W { fn go<X: Give<Out = u64>>(&self, x: &X) -> u64 { x.give() } }
pub fn f() -> (r: u64) with div { let s = S {}; let w = W { n: 0u8 }; w.go(&s) }
fn main() -> u8 with div { if f() == 1u64 { 0u8 } else { 1u8 } }
