//! An `FnMut` parameter may be given a closure that writes what it captured, so it cannot be
//! passed on where `Fn` is required.
#![oracle(check_err("fn-mut"))]

use lang::fnops::{Fn, FnMut};
use lang::int::u8;

fn once<effect E, F: Fn() with E>(f: F) with E { f(); }
fn forward<effect E, G: FnMut() with E>(g: G) with E { once(g); }

pub fn main() -> u8 { 0u8 }
