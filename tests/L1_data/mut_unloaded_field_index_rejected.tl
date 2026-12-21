//! An element of a field reached through `&` stays frozen where the field's type is not known.
#![oracle(check_err("assign-through-shared"))]

use ir::dialect::CoreOp;
use ir::fun::Block;
use lang::int::{u64, u8, usize};

pub fn f(b: &Block<CoreOp>) -> u8 {
    b.params[0usize] = 1u64;
    0u8
}
