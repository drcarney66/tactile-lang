//! The trait passes a `u64`; an `impl` taking `&mut u64` would write to that address.
#![oracle(check_err("trait-signature"))]

use lang::int::{u8, u64};

pub trait Get { fn get(&self, x: u64) -> u8; }
pub struct W { pub v: u8 }

impl Get for W {
    fn get(&self, x: &mut u64) -> u8 {
        *x = 7u64;
        1u8
    }
}

pub fn peek<T: Get>(t: &T, x: u64) -> u8 { t.get(x) }

pub fn main() -> u8 {
    let w = W { v: 2u8 };
    peek(&w, 4096u64)
}
