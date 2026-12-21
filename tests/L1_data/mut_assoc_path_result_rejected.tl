//! The result of `<H as Get>::get` is not written when its type is not known.
#![oracle(check_err("unknown-mutability"))]

use lang::int::{u8, u64};

pub struct S { pub n: u64 }
impl S { fn set(&mut self) { self.n = 5u64; } }

pub trait Get { type Out; fn get(self) -> Self::Out; }
pub struct H<'a> { pub s: &'a S }
impl<'a> Get for H<'a> { type Out = &'a S; fn get(self) -> &'a S { self.s } }

fn take(h: H<'_>) {
    let mut r = <H<'_> as Get>::get(h);
    r.n = 5u64;
}

pub fn main() -> u8 {
    let a = S { n: 0u64 };
    take(H { s: &a });
    if a.n == 5u64 { 0u8 } else { 1u8 }
}
