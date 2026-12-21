//! A `Box` field is erased in the model, so the range of a bound value reaches through it.
#![oracle(pass)]

use lang::int::u8;
use std::alloc::box::Box;

pub struct W { pub b: Box<u8> }

pub enum L { Nil, Cons(u8, Box<L>) }

pub fn boxed() -> (r: u8)
    ensures forall w: W { w.b == w.b }
    ensures forall l: L { true }
{
    0u8
}
