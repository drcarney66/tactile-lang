use crate::a::Step;

#[derive(Copy)]
pub struct S {
    pub v: u8,
}

pub fn go(n: u64) -> u64 {
    let s = S { v: 0u8 };
    s.step(n)
}
