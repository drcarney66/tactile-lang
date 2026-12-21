//! A user method named like a builtin is a call. Modelled by its name, `m.as_slice()` returned `m`,
//! though it returns `M { v: 0 }`.
#![oracle(rejected)]

use lang::int::{u64, u8};

pub trait Reset {
    fn as_slice(self) -> Self;
}

#[derive(Copy)]
pub struct M { v: u64 }

impl Reset for M {
    fn as_slice(self) -> M { M { v: 0u64 } }
}

fn g<T: Reset + Copy>(m: T) -> (r: T) {
    let r = m.as_slice();
    assert(r == m);
    r
}

pub fn main() -> u8 {
    let r = g::<M>(M { v: 5u64 });
    if r.v == 5u64 { 0u8 } else { 1u8 }
}
