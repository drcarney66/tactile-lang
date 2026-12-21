//! A tuple meets a trait through its `impl`, under the `impl`'s bounds; `&W` meets a trait whose
//! methods take `&self`, as `W` does.
#![oracle(pass)]

use lang::int::{u32, u8};
use lang::copy::Copy;

pub trait Dup<R> { fn dup(self) -> R; }
impl<T: Copy> Dup<(T, T)> for (T,) { fn dup(self) -> (T, T) { let (a,) = self; (a, a) } }
fn go<S: Dup<(u32, u32)>>(s: S) -> (u32, u32) { s.dup() }

pub trait Peek { fn peek(&self) -> u32; }
struct W { n: u32 }
impl Peek for W { fn peek(&self) -> u32 { self.n } }
fn look<S: Peek>(s: S) -> u32 { s.peek() }

pub fn f() -> u32 { let w = W { n: 1u32 }; let a = look(&w); let (b, c) = go((a,)); b }

fn main() -> u8 { 0u8 }
