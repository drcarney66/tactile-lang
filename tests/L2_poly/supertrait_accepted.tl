//! An `impl` of a subtrait whose supertraits the type has, one through a bound of the `impl`.
#![oracle(pass)]

use lang::int::{u32, u8};
use lang::cmp::Eq;

pub trait Named { fn name_len(&self) -> u32; }
pub trait Labelled: Named { fn label_len(&self) -> u32; }

struct W { n: u32 }
impl Named for W { fn name_len(&self) -> u32 { self.n } }
impl Labelled for W { fn label_len(&self) -> u32 { self.n } }

struct P<T> { x: T }
impl<T: Named> Named for P<T> { fn name_len(&self) -> u32 { self.x.name_len() } }
impl<T: Labelled> Labelled for P<T> { fn label_len(&self) -> u32 { self.x.label_len() } }

fn both<T: Labelled>(t: &T) -> u32 { let a = t.name_len(); t.label_len() }

pub fn f() -> u32 { both(&P { x: W { n: 1u32 } }) }

fn main() -> u8 { 0u8 }
