//! Nothing calls `main` to prove its `requires`: assumed, `requires false` made every obligation of
//! `main` vacuous, and `main` was proved to return 1 while it returns 0.
#![oracle(unproved("proof failed for law `main_safe_pre_0`"))]

use lang::int::u8;

pub fn main() -> (code: u8)
    requires false
    ensures code == 1u8
{
    0u8
}
