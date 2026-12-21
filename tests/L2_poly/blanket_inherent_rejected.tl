//! The blanket `ans` is the only one `S<T>` has in `f`, and the back ends would run the inherent
//! `ans` of `S<u8>` there, truncating its `u32` result. The `impl` is refused too (`impl-shadowed`).
#![oracle(check_err("method-not-for-type"))]

use lang::int::{u8, u32};

pub trait Answer {
    fn ans(&self) -> u8;
}

pub struct S<T> {
    pub t: T,
}

impl<T> Answer for T {
    fn ans(&self) -> u8 {
        0u8
    }
}

impl S<u8> {
    pub fn ans(&self) -> (r: u32)
        ensures r == 300u32
    {
        300u32
    }
}

fn f<T>(w: &S<T>) -> u32 {
    let r: u8 = w.ans();
    let x = r as u32;
    assert x >= 256u32;
    x
}

pub fn main() -> u8 {
    let w = S::<u8> { t: 1u8 };
    let a = f(&w);
    if a >= 256u32 { 0u8 } else { 1u8 }
}
