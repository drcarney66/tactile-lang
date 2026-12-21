//! A second `impl` of a trait does not drop the conditions of the first.
#![oracle(check_err("trait-bound-unsatisfied"))]

pub struct S<T> { pub v: T }
pub struct K {}
pub struct N {}
pub trait Tag {}
impl<T: Copy> Tag for S<T> {}
impl Tag for S<K> {}

fn need<T: Tag>(x: &T) -> u8 { 0u8 }

pub fn main() -> u8 {
    need(&S { v: N {} })
}
