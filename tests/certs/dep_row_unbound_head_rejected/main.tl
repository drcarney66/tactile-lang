//! `HasRun::run` takes `&[T; 1]`, so a generic receiver cannot tell what `T` is: it is not
//! the caller's own `E`.
#![oracle(check_err("row-outgrows-boundary"))]

use dep::{go, Nothing};
use lang::int::u8;

fn quiet() {
    let n = Nothing {};
    go(&n);
}

pub fn main() -> u8 { quiet(); 0u8 }
