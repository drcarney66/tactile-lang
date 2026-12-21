//! A contract reads `x.saturating_add(y)` as the built-in operation: read so, `f` returned 255,
//! though the program's method returns 0.
#![oracle(check_err("impl-shadowed"))]

use lang::int::u8;

trait Sat { fn saturating_add(self, rhs: u8) -> u8; }
impl Sat for u8 { fn saturating_add(self, rhs: u8) -> u8 { 0u8 } }

pub fn f() -> (r: u8)
    ensures r == 255u8
{
    200u8.saturating_add(100u8)
}

pub fn main() -> u8 { if f() != 255u8 { return 1u8; } 0u8 }
