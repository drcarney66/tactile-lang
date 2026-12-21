//! The result of an imported `fn` does not borrow its `&mut` argument.
#![oracle(unproved("the `requires` of a function outside this unit is not checked"))]

use std::alloc::alloc::Alloc;
use term::arena::{TermArena, TermId};
use term::hashcons::intern_bvar;

pub fn f(arena: &mut TermArena) -> (r: TermId) with Alloc {
    let p = intern_bvar(arena, 1u32);
    let _b = intern_bvar(arena, 0u32);
    p
}
