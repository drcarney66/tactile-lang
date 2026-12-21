//! `type Item: Give<Out = u64>` was not checked at an `impl`, though generic callers are typed
//! by it.
#![oracle(check_err("type-mismatch"))]

use lang::int::{u32, u8, usize};

pub struct S {}
pub trait Give { type Out; fn give(&self) -> Self::Out; }
impl Give for S { type Out = bool; fn give(&self) -> bool { true } }
trait Hold { type Item: Give<Out = u64>; fn item(&self) -> Self::Item; }
struct K {}
impl Hold for K { type Item = S; fn item(&self) -> S { S {} } }
fn go<H: Hold>(h: &H) -> u64 { h.item().give() }
pub fn f() -> (r: u64) with div { let k = K {}; go(&k) }
fn main() -> u8 with div { if f() == 1u64 { 0u8 } else { 1u8 } }
