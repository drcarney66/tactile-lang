//! A supertrait was never asked of an `impl`: a linear type met `Discard` through one, and was
//! dropped.
#![oracle(check_err("supertrait-unsatisfied"))]

use lang::int::{u32, u8, usize};
use lang::copy::Copy;
use lang::marker::Discard;

linear struct Tok { n: u32 }
fn mk() -> Tok { Tok { n: 1u32 } }
fn eat(t: Tok) -> u32 { let Tok { n } = t; n }
fn dropit<T>(t: T) {}

pub trait M: Discard {}
impl M for Tok {}
fn f<T: M + ?Discard>(x: T) { dropit(x) }
pub fn drops() { f(mk()) }

fn main() -> u8 { 0u8 }
