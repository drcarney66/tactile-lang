//! A generic receiver may be of any type that has the method, and `S`'s `copy` returns another
//! value, so no law reads `x.copy()` as `x` for every `T: Copy`.
#![oracle(unproved("unresolved method call: copy"))]

use lang::int::u8;

pub struct S { pub v: u8 }

impl Copy for S { fn copy(&self) -> S { S { v: 9u8 } } }

law copy_is_same<T: Copy>(x: T)
    ensures x.copy() == x
    by crush;

pub fn main() -> u8 { 0u8 }
