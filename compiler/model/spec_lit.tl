//! Comparisons of `Nat` literal terms of any size (`compiler/model/spec_lit.tl`).
//!
//! The elaborator's prover (`spec_elab`) and the definedness solver (`spec_ob`) both need them; the
//! module depends only on the term arena so neither has to import the other.

use lang::bool::bool;
use lang::int::{u64, usize};
use lang::option::Option;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use term::arena::{NatLitData, TermArena, TermId, TermNode};

/// Little-endian limbs of a literal term.
pub fn lit_digits(arena: &TermArena, t: TermId) -> Option<Vec<u64>> with Alloc {
    let mut out = Vec::<u64>::new();
    match arena.term_node(t) {
        TermNode::NatLit(NatLitData::Small(v)) => out.push(v),
        TermNode::NatLit(NatLitData::Big(r)) => {
            let limbs = arena.nat_limbs(r);
            for i in 0usize..limbs.len() {
                out.push(limbs[i]);
            }
        }
        _ => return Option::None,
    }
    Option::Some(out)
}

/// Decides `a <= b` (`a < b` when `strict`) for two literal terms; `false` when either is not a
/// literal. The kernel re-evaluates the `Nat.ble` proof emitted from a `true` answer.
pub fn big_lit_le(arena: &TermArena, a: TermId, b: TermId, strict: bool) -> bool with Alloc + div {
    let la = match lit_digits(arena, a) { Option::Some(v) => v, Option::None => return false };
    let lb = match lit_digits(arena, b) { Option::Some(v) => v, Option::None => return false };
    if la.len() != lb.len() {
        return la.len() < lb.len();
    }
    let mut i = la.len();
    while i > 0usize decreases i {
        i -= 1usize;
        if la[i] != lb[i] {
            return la[i] < lb[i];
        }
    }
    !strict
}
