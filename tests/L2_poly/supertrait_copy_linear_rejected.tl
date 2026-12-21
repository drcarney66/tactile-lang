//! A linear type met `Copy` through a supertrait no `impl` gave it, and was consumed twice.
#![oracle(check_err("supertrait-unsatisfied"))]

use lang::int::{u32, u8, usize};
use lang::copy::Copy;
use lang::marker::Discard;

linear struct Tok { n: u32 }
fn mk() -> Tok { Tok { n: 1u32 } }
fn eat(t: Tok) -> u32 { let Tok { n } = t; n }
fn dropit<T>(t: T) {}

pub trait M: Copy {}
impl M for Tok {}
fn two<T: M + ?Discard>(x: T) -> (T, T) { (x, x) }
pub fn dup() -> u32 { let (a, b) = two(mk()); let p = eat(a); let q = eat(b); 0u32 }

fn main() -> u8 { 0u8 }
