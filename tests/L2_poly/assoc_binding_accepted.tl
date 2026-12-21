//! Calls whose types meet each associated-type binding of the callee verify.
#![oracle(pass)]

use lang::int::{u32, u8, usize};

pub struct S {}
pub trait Give { type Out; fn give(&self) -> Self::Out; }
impl Give for S { type Out = u64; fn give(&self) -> u64 { 7u64 } }
fn go<X: Give<Out = u64>>(x: &X) -> u64 { x.give() }
fn relay<Y: Give<Out = u64>>(y: &Y) -> u64 { go(y) }
struct W { n: u8 }
impl W { fn run<X: Give<Out = u64>>(&self, x: &X) -> u64 { x.give() } }
struct V<X> { x: X }
impl<X: Give<Out = u64>> V<X> { fn get(&self) -> u64 { go(&self.x) } }
trait Hold { type Item: Give<Out = u64>; fn item(&self) -> Self::Item; }
struct K {}
impl Hold for K { type Item = S; fn item(&self) -> S { S {} } }
struct G<I> { i: I }
impl<I: Give<Out = u64> + Copy> Hold for G<I> { type Item = I; fn item(&self) -> I { self.i } }
fn held<H: Hold>(h: &H) -> u64 { h.item().give() }
pub fn f() -> bool with div {
    let s = S {};
    let w = W { n: 0u8 };
    let v = V { x: S {} };
    let k = K {};
    go(&s) == 7u64 && relay(&s) == 7u64 && w.run(&s) == 7u64 && v.get() == 7u64 && held(&k) == 7u64
}
fn main() -> u8 with div { if f() { 0u8 } else { 1u8 } }
