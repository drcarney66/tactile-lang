//! A law reads `x.view()` as `x` only where no method of the program's own gives something else.
#![oracle(unproved("unresolved method call: view"))]

use lang::int::u8;

struct S { x: u8 }

trait Norm { fn view(&self) -> S; }
impl Norm for S { fn view(&self) -> S { S { x: 0u8 } } }

law l(s: S)
    ensures s.view().x == s.x
{}

pub fn main() -> u8 { 0u8 }
