//! `S::mk::<U>()` performs `S`'s `E`, which is `World`; `f`'s row names only `U::E`.
#![oracle(check_err("row-outgrows-boundary"))]

use dep::{Act, Mk, Quiet, S};
use lang::int::u8;

fn f<U: Act>() with U::E { S::mk::<U>() }

fn quiet() { f::<Quiet>() }

pub fn main() -> u8 { quiet(); 0u8 }
