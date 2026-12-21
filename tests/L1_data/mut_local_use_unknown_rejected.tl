//! A local `use` does not hide that what is written is not known.
#![oracle(check_err("unknown-mutability"))]

use lang::int::{u8, u64};
use Color::Red;

pub enum Color { Red, Green }

pub struct S { pub n: u64 }

pub trait Get { type Out; fn get(self) -> Self::Out; }
pub struct H<'a> { pub s: &'a S }
impl<'a> Get for H<'a> { type Out = &'a S; fn get(self) -> &'a S { self.s } }

fn take<'b, G: Get<Out = &'b S>>(g: G) {
    let mut r = g.get();
    r.n = 5u64;
}

pub fn main() -> u8 {
    let a = S { n: 0u64 };
    take(H { s: &a });
    assert(a.n == 0u64);
    if a.n == 0u64 { 0u8 } else { 1u8 }
}
