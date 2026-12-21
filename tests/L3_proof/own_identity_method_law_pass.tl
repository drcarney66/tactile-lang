//! A law reads a method of the program's own named like an identity one as the receiver where it
//! returns the receiver, and elsewhere as what an inherent one does.
#![oracle(pass)]

use lang::int::u8;

struct S { x: u8 }

impl S { fn clone(&self) -> S { S { x: 0u8 } } }

struct C { x: u8 }

impl Copy for C { fn copy(&self) -> C { *self } }

law clone_of_s(s: S)
    ensures s.clone().x == 0u8
{}

law copy_of_c(c: C)
    ensures c.copy().x == c.x
{}

law generic_copy<T: Copy>(x: T)
    ensures x.copy() == x
    by crush;

pub fn main() -> u8 { 0u8 }
