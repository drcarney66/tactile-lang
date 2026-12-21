//! `S::Out::g` is `W`'s `g`, not the global `Out`'s.
#![oracle(unproved("unsupported path in a specification: S::Out::g"))]

pub struct Out { pub v: u8 }
impl Out { pub ghost fn g() -> u8 { 1u8 } }
pub struct W { pub v: u8 }
impl W { pub ghost fn g() -> u8 { 2u8 } }
pub trait Tr { type Out; }
pub struct S { pub v: u8 }
impl Tr for S { type Out = W; }

pub law bad() ensures S::Out::g() == 1u8 {}

pub fn main() -> u8 { 0u8 }
