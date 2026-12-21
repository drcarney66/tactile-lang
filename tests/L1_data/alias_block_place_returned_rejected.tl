//! `{ x }.a` is a field of a local, so a borrow of it cannot be returned. The loan check found no
//! place in it and accepted the return.
#![oracle(check_err("escaping-local-loan"))]

use lang::int::{u8, u64};

pub struct S { pub a: u64 }

fn f() -> &u64 {
    let x = S { a: 1u64 };
    &{ x }.a
}

pub fn main() -> u8 { 0u8 }
