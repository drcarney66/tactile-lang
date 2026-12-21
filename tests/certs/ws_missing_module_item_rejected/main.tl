//! An import of an item a module does not have was accepted when another item had the module's
//! name. A single file does not load `helper.tl`, so there nothing may import from it.
//! alone: check_err unknown-name
#![oracle(check_err("use-unresolved"))]

use crate::helper::Missing;
use lang::int::u8;

mod helper;

fn f(x: Missing) {}

pub fn main() -> u8 { 0u8 }
