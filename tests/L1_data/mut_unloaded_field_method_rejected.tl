//! What is reached through `&` stays frozen where its own type is not known, as for a field of a
//! struct of a crate that the checks on a single file do not load.
#![oracle(check_err("borrow-mut-through-shared"))]

use ir::dialect::CoreOp;
use ir::fun::Block;
use lang::int::u8;

pub fn f(b: &Block<CoreOp>) -> u8 {
    b.params.clear();
    0u8
}
