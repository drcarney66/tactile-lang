//! `f` means the blanket `ans`, but the back ends would run the inherent one of `S`, which gives
//! another value.
#![oracle(check_err("impl-shadowed"))]

use lang::int::u8;

pub trait Answer {
    fn ans(&self) -> u8;
}

pub struct S {}

impl<T> Answer for T {
    fn ans(&self) -> u8 {
        0u8
    }
}

impl S {
    fn ans(&self) -> u8 {
        1u8
    }
}

fn f<T: Answer>(t: &T) -> u8 {
    t.ans()
}

pub fn main() -> u8 {
    let s = S {};
    f(&s)
}
