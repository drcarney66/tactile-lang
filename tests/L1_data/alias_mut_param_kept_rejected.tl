//! A callee may not keep a borrow of one `&mut` parameter in another: its caller would not see it.
#![oracle(check_err("escaping-local-loan"))]

use lang::int::u32;
use lang::option::Option;
pub struct C { pub n: u32, pub m: u32 }
fn evil(slot: &mut Option<&u32>, c: &mut C) {
    *slot = Option::Some(&c.n);
}
