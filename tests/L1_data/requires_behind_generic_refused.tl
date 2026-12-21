//! `Arena` here is the type parameter, not `lang`'s type of that name: `Arena::m` may be any
//! `impl`'s `m`, so their `requires` are not to be skipped.
#![oracle(unproved("the `requires` of a function outside this unit is not checked: `<Arena>::m`"))]

pub trait Tr { fn m(x: u64) -> u64; }
pub struct S {}

impl Tr for S { fn m(x: u64) -> u64 requires x != 0u64 { 100u64 / x } }
fn g<Arena: Tr>() -> u64 { Arena::m(0u64) }
pub fn main() -> u8 { if g::<S>() == 0u64 { 0u8 } else { 7u8 } }
