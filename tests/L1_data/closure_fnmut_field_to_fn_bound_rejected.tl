//! An `FnMut` parameter kept in a field reads back as `FnMut`.
#![oracle(check_err("fn-mut"))]

use lang::fnops::{Fn, FnMut};
use lang::int::u8;

struct Holder<F> { f: F }

fn once<F: Fn()>(f: F) { f(); }
fn forward<G: FnMut()>(g: G) {
    let h = Holder { f: g };
    once(h.f);
}

pub fn main() -> u8 { 0u8 }
