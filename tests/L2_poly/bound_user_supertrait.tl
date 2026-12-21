//! A bound on a program's own trait gives its supertraits, whatever they are named.
#![oracle(pass)]

pub trait Eq {}
pub trait Tagged: Eq {}
pub struct S {}
impl Eq for S {}
impl Tagged for S {}

fn need_eq<T: Eq>(x: &T) -> u8 { 0u8 }
fn through<T: Tagged>(x: &T) -> u8 { need_eq(x) }

pub fn main() -> u8 {
    through(&S {})
}
