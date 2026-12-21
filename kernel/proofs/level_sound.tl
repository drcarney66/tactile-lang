//! Executable-to-spec soundness proofs for hash-consed universe levels (`kernel/proofs/level_sound.tl`).
//!
//! Connects the canonical normalized atom representation and arena operations in `crate::level`
//! (`LevelArena`, `LevelNode`, `merge_atoms`, `atoms_eq`, `atoms_leq_fast`, `is_leq`, `is_eq`)
//! to the declarative `lean4lean` specification in `crate::spec::level` (`VLevel`, `nat_max`,
//! `VLevel::eval`, `VLevel::LE`, `VLevel::equiv`).
//!
//! 100% ghost-only: zero executable items and zero upward crate dependencies.

use crate::level::{LVL_ZERO, LevelArena, LevelNode};
use crate::spec::level::{
    VLevel, level_equiv_antisymm, level_imax_eq_max, level_imax_zero, level_zero_imax, nat_imax, nat_max,
};
use lang::ghost_num::{Nat, Prop};
use lang::int::u32;
use lang::seq::Seq;
use std::alloc::vec::Vec;
use std::cmp::View;
use tactics_api::attrs::simp;

// ---- LevelArena Well-Formedness & Denotation --------------------------------------------------------

/// Acyclicity predicate for a single `LevelNode` at index `id` (`LVL_ZERO` (`0`) must be `Zero`).
pub open(pub) ghost fn level_node_acyclic_at(nd: LevelNode, id: Nat) -> Prop {
    match nd {
        LevelNode::Zero => true,
        LevelNode::Succ(a) => id > 0 && (a as Nat) < id,
        LevelNode::Max(a, b) => id > 0 && (a as Nat) < id && (b as Nat) < id,
        LevelNode::IMax(a, b) => id > 0 && (a as Nat) < id && (b as Nat) < id,
        LevelNode::Param(_) => id > 0,
    }
}

/// Every child index of `nodes[id]` is strictly `< id`, and `LVL_ZERO` (`0`) is `LevelNode::Zero`.
pub open(pub) ghost fn level_node_acyclic(nodes: Seq<LevelNode>, id: Nat) -> Prop {
    id < nodes.len() && level_node_acyclic_at(nodes.index_at(id), id)
}

/// Canonical sorted atom invariant: every `base < bound`, `base` IDs are strictly increasing,
/// and any constant `(0, c)` is subsumed if a non-zero base carries `offset >= c`.
pub open(pub) ghost fn atoms_sorted_canon(atoms: Seq<(u32, u32)>, bound: Nat) -> Prop {
    (forall i: Nat { i < atoms.len() ==> (atoms.index_at(i).0 as Nat) < bound })
        && (forall i: Nat, j: Nat {
            i < j && j < atoms.len() ==> atoms.index_at(i).0 < atoms.index_at(j).0
        })
        && (forall i: Nat, j: Nat {
            i < atoms.len() && j < atoms.len()
                && atoms.index_at(i).0 == LVL_ZERO
                && atoms.index_at(j).0 != LVL_ZERO
                ==> atoms.index_at(j).1 < atoms.index_at(i).1
        })
}

/// Fuel-bounded structural DAG denotation of `LevelNode` (`decreases fuel`).
pub open(pub) ghost fn denote_level_fuel(fuel: Nat, nodes: Seq<LevelNode>, id: Nat) -> VLevel
    decreases fuel
{
    if fuel == 0 {
        VLevel::zero
    } else if id >= nodes.len() {
        VLevel::zero
    } else {
        match nodes.index_at(id) {
            LevelNode::Zero => VLevel::zero,
            LevelNode::Succ(a) => VLevel::succ(denote_level_fuel(fuel - 1, nodes, a as Nat)),
            LevelNode::Max(a, b) =>
                VLevel::max(
                    denote_level_fuel(fuel - 1, nodes, a as Nat),
                    denote_level_fuel(fuel - 1, nodes, b as Nat),
                ),
            LevelNode::IMax(a, b) =>
                VLevel::imax(
                    denote_level_fuel(fuel - 1, nodes, a as Nat),
                    denote_level_fuel(fuel - 1, nodes, b as Nat),
                ),
            LevelNode::Param(nid) => VLevel::param(nid as Nat),
        }
    }
}

/// Denotes an arena node `id` as a declarative `VLevel`, terminating via `1 + id` fuel on acyclic indices.
pub open(pub) ghost fn denote_level(nodes: Seq<LevelNode>, id: Nat) -> VLevel {
    denote_level_fuel(1 + id, nodes, id)
}

/// Evaluates a single normalized atom `(base, offset)` under assignment `ls`.
pub open(pub) ghost fn eval_atom(atom: (u32, u32), nodes: Seq<LevelNode>, ls: Seq<Nat>) -> Nat {
    if atom.0 == LVL_ZERO { atom.1 as Nat }
    else { denote_level(nodes, atom.0 as Nat).eval(ls) + (atom.1 as Nat) }
}

/// Evaluates a sequence of normalized atoms by structural `nat_max` fold.
pub open(pub) ghost fn eval_atoms(atoms: Seq<(u32, u32)>, nodes: Seq<LevelNode>, ls: Seq<Nat>) -> Nat
    decreases atoms.len()
{
    if atoms.len() == 0 {
        0
    } else {
        nat_max(
            eval_atom(atoms.index_at(0), nodes, ls),
            eval_atoms(atoms.subrange(1, atoms.len()), nodes, ls),
        )
    }
}

/// Global well-formedness invariant of `LevelArena`: non-empty with `nodes[0] == Zero`,
/// parallel `norm_atoms`, acyclic nodes, canonical sorted atoms, and semantic agreement with `denote_level`.
pub open(pub) ghost fn level_arena_wf(arena: LevelArena) -> Prop {
    ((arena.nodes.view().len() > 0
        && arena.nodes.view().index_at(0) == LevelNode::Zero)
        && (arena.norm_atoms.view().len() == arena.nodes.view().len()
            && (forall id: Nat {
                id < arena.nodes.view().len() ==> level_node_acyclic(arena.nodes.view(), id)
            })))
        && (((forall id: Nat, i: Nat {
            id < arena.nodes.view().len()
                && i < arena.norm_atoms.view().index_at(id).view().len()
                ==> (arena.norm_atoms.view().index_at(id).view().index_at(i).0 as Nat) < id + 1
        })
            && (forall id: Nat, i: Nat, j: Nat {
                id < arena.nodes.view().len()
                    && i < j
                    && j < arena.norm_atoms.view().index_at(id).view().len()
                    ==> arena.norm_atoms.view().index_at(id).view().index_at(i).0
                        < arena.norm_atoms.view().index_at(id).view().index_at(j).0
            }))
            && ((forall id: Nat, i: Nat, j: Nat {
                id < arena.nodes.view().len()
                    && i < arena.norm_atoms.view().index_at(id).view().len()
                    && j < arena.norm_atoms.view().index_at(id).view().len()
                    && arena.norm_atoms.view().index_at(id).view().index_at(i).0 == LVL_ZERO
                    && arena.norm_atoms.view().index_at(id).view().index_at(j).0 != LVL_ZERO
                    ==> arena.norm_atoms.view().index_at(id).view().index_at(j).1
                        < arena.norm_atoms.view().index_at(id).view().index_at(i).1
            })
                && (forall id: Nat, ls: Seq<Nat> {
                    id < arena.nodes.view().len() ==>
                        eval_atoms(arena.norm_atoms.view().index_at(id).view(), arena.nodes.view(), ls)
                            == denote_level(arena.nodes.view(), id).eval(ls)
                })))
}

// ---- Pure Functional Specifications of `crate::level` Atom & Arena Operations -----------------------

/// Structural equality on normalized atom sequences (mirrors `crate::level::atoms_eq`).
pub open(pub) ghost fn atoms_eq_spec(a: Seq<(u32, u32)>, b: Seq<(u32, u32)>) -> Prop {
    a.len() == b.len()
        && (forall i: Nat { i < a.len() ==> a.index_at(i).0 == b.index_at(i).0 })
        && (forall i: Nat { i < a.len() ==> a.index_at(i).1 == b.index_at(i).1 })
}

/// Single-atom domination predicate (mirrors inner loop of `crate::level::atoms_leq_fast`).
pub open(pub) ghost fn atom_dominated_by(atom: (u32, u32), b: Seq<(u32, u32)>) -> Prop {
    exists j: Nat {
        j < b.len()
            && (if atom.0 == LVL_ZERO {
                atom.1 <= b.index_at(j).1
            } else {
                b.index_at(j).0 == atom.0 && atom.1 <= b.index_at(j).1
            })
    }
}

/// Fast normalized atom inequality decision predicate (mirrors `crate::level::atoms_leq_fast`).
pub open(pub) ghost fn atoms_leq_fast_spec(a: Seq<(u32, u32)>, b: Seq<(u32, u32)>) -> Prop {
    forall i: Nat { i < a.len() ==> atom_dominated_by(a.index_at(i), b) }
}

/// Inserts a single atom `(base, off)` into a sorted atom sequence, taking `max` offset on shared bases.
pub open(pub) ghost fn merge_atom_into(atom: (u32, u32), b: Seq<(u32, u32)>) -> Seq<(u32, u32)>
    decreases b.len()
{
    if b.len() == 0 {
        Seq::singleton(atom)
    } else {
        let hd: (u32, u32) = b.index_at(0);
        let tl: Seq<(u32, u32)> = b.subrange(1, b.len());
        if atom.0 < hd.0 {
            Seq::cons(atom, b)
        } else if atom.0 == hd.0 {
            Seq::cons((atom.0, if atom.1 >= hd.1 { atom.1 } else { hd.1 }), tl)
        } else {
            Seq::cons(hd, merge_atom_into(atom, tl))
        }
    }
}

/// Sorted merge of two normalized atom sequences (mirrors `crate::level::merge_atoms`).
pub open(pub) ghost fn merge_atoms_spec(a: Seq<(u32, u32)>, b: Seq<(u32, u32)>) -> Seq<(u32, u32)>
    decreases a.len()
{
    if a.len() == 0 {
        b
    } else {
        merge_atom_into(a.index_at(0), merge_atoms_spec(a.subrange(1, a.len()), b))
    }
}

/// Zero-level check on `LevelArena` (mirrors `LevelArena::is_zero`).
pub open(pub) ghost fn arena_is_zero_spec(arena: LevelArena, id: u32) -> Prop {
    if (id as Nat) >= arena.norm_atoms.view().len() {
        true
    } else {
        arena.norm_atoms.view().index_at(id as Nat).view().len() == 1
            && arena.norm_atoms.view().index_at(id as Nat).view().index_at(0).0 == LVL_ZERO
            && arena.norm_atoms.view().index_at(id as Nat).view().index_at(0).1 == 0u32
    }
}

/// Non-zero level check on `LevelArena` (mirrors `LevelArena::is_nonzero`).
pub open(pub) ghost fn arena_is_nonzero_spec(arena: LevelArena, id: u32) -> Prop {
    (id as Nat) < arena.norm_atoms.view().len()
        && exists i: Nat {
            i < arena.norm_atoms.view().index_at(id as Nat).view().len()
                && arena.norm_atoms.view().index_at(id as Nat).view().index_at(i).1 > 0u32
        }
}

/// Increments every atom's offset by `1` (mirrors `LevelArena::mk_succ` atom bumping).
pub open(pub) ghost fn bump_atoms_spec(atoms: Seq<(u32, u32)>) -> Seq<(u32, u32)>
    decreases atoms.len()
{
    if atoms.len() == 0 {
        Seq::empty()
    } else {
        let hd: (u32, u32) = atoms.index_at(0);
        let bhd: (u32, u32) = (hd.0, hd.1.saturating_add(1u32));
        Seq::cons(bhd, bump_atoms_spec(atoms.subrange(1, atoms.len())))
    }
}

/// Strictly sorted bounded atom invariant (first two conjuncts of `atoms_sorted_canon`).
pub open(pub) ghost fn atoms_sorted_strict(atoms: Seq<(u32, u32)>, bound: Nat) -> Prop {
    (forall i: Nat { i < atoms.len() ==> (atoms.index_at(i).0 as Nat) < bound })
        && (forall i: Nat, j: Nat {
            i < j && j < atoms.len() ==> atoms.index_at(i).0 < atoms.index_at(j).0
        })
}

/// Maximum offset carried by any atom in `atoms` (`0` if empty).
pub open(pub) ghost fn max_offset_spec(atoms: Seq<(u32, u32)>) -> Nat
    decreases atoms.len()
{
    if atoms.len() == 0 {
        0
    } else {
        nat_max(atoms.index_at(0).1 as Nat, max_offset_spec(atoms.subrange(1, atoms.len())))
    }
}

/// Drops a leading constant atom `(0, c)` whenever some non-zero atom carries offset `>= c`.
pub open(pub) ghost fn canon_atoms_spec(atoms: Seq<(u32, u32)>) -> Seq<(u32, u32)> {
    if atoms.len() > 1 {
        if atoms.index_at(0).0 == LVL_ZERO {
            if (atoms.index_at(0).1 as Nat) <= max_offset_spec(atoms.subrange(1, atoms.len())) {
                atoms.subrange(1, atoms.len())
            } else {
                atoms
            }
        } else {
            atoms
        }
    } else {
        atoms
    }
}

/// Canonical sorted merge of two atom sequences (sorted merge followed by constant subsumption).
pub open(pub) ghost fn canon_merge_atoms_spec(a: Seq<(u32, u32)>, b: Seq<(u32, u32)>) -> Seq<(u32, u32)> {
    canon_atoms_spec(merge_atoms_spec(a, b))
}

/// Every atom in `r` is either `(0, 0)` or dominated by `a` or `b`.
pub open(pub) ghost fn atoms_covered_by_pair(
    r: Seq<(u32, u32)>,
    a: Seq<(u32, u32)>,
    b: Seq<(u32, u32)>,
) -> Prop {
    forall k: Nat {
        k < r.len() ==>
            (r.index_at(k).0 == LVL_ZERO && r.index_at(k).1 == 0u32)
                || atom_dominated_by(r.index_at(k), a)
                || atom_dominated_by(r.index_at(k), b)
    }
}

/// Level inequality fast path on `LevelArena` (mirrors `LevelArena::is_leq`).
pub open(pub) ghost fn arena_is_leq_spec(arena: LevelArena, u: u32, v: u32) -> Prop {
    u == v
        || arena_is_zero_spec(arena, u)
        || atoms_leq_fast_spec(
            arena.norm_atoms.view().index_at(u as Nat).view(),
            arena.norm_atoms.view().index_at(v as Nat).view(),
        )
}

/// Level equivalence decision predicate on `LevelArena` (mirrors `LevelArena::is_eq`).
pub open(pub) ghost fn arena_is_eq_spec(arena: LevelArena, u: u32, v: u32) -> Prop {
    u == v
        || atoms_eq_spec(
            arena.norm_atoms.view().index_at(u as Nat).view(),
            arena.norm_atoms.view().index_at(v as Nat).view(),
        )
        || (arena_is_leq_spec(arena, u, v) && arena_is_leq_spec(arena, v, u))
}

/// Pass-2 `List.rec` bridge: pushing an atom at the back of `atoms` folds with `nat_max`.
pub open(pub) ghost fn eval_atoms_snoc_bridge(
    atoms: Seq<(u32, u32)>,
    x: (u32, u32),
) -> (r: Nat)
    ensures r == 0
        && (forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
            eval_atoms(atoms.push(x), nodes, ls)
                == nat_max(eval_atoms(atoms, nodes, ls), eval_atom(x, nodes, ls))
        })
    decreases atoms.len()
{
    if atoms.len() == 0 {
        0
    } else {
        eval_atoms_snoc_bridge(atoms.subrange(1, atoms.len()), x)
    }
}

/// Pass-2 `List.rec` bridge: pushing an atom at the back of `atoms` is monotone and dominates `x.1`.
pub open(pub) ghost fn eval_atoms_snoc_le_bridge(
    atoms: Seq<(u32, u32)>,
    x: (u32, u32),
) -> (r: Nat)
    ensures r == 0
        && (forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
            eval_atoms(atoms, nodes, ls) <= eval_atoms(atoms.push(x), nodes, ls)
        })
        && (forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
            (x.1 as Nat) <= eval_atoms(atoms.push(x), nodes, ls)
        })
    decreases atoms.len()
{
    if atoms.len() == 0 {
        0
    } else {
        eval_atoms_snoc_le_bridge(atoms.subrange(1, atoms.len()), x)
    }
}

/// Suffix evaluation `eval_atoms(atoms[i..])`, recursing on `i` via `Nat.rec` so `0` and `succ k`
/// reduce by pure WHNF with zero `ite`s.
pub open(pub) ghost fn eval_atoms_from(
    i: Nat,
    atoms: Seq<(u32, u32)>,
    nodes: Seq<LevelNode>,
    ls: Seq<Nat>,
) -> Nat
    decreases i
{
    if i == 0 {
        eval_atoms(atoms, nodes, ls)
    } else {
        eval_atoms_from(i - 1, atoms.subrange(1, atoms.len()), nodes, ls)
    }
}

/// Pass-2 `List.rec` bridge for `eval_atoms_from` boundary & step identities (`i = 0`, `i = len`, `i -> i + 1`).
pub open(pub) ghost fn eval_atoms_from_bridge(atoms: Seq<(u32, u32)>) -> (r: Nat)
    ensures r == 0
        && (forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
            eval_atoms_from(0, atoms, nodes, ls) == eval_atoms(atoms, nodes, ls)
        })
        && (forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
            eval_atoms_from(atoms.len(), atoms, nodes, ls) == 0
        })
        && (forall i: Nat {
            i < atoms.len() ==>
                forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
                    eval_atoms_from(i, atoms, nodes, ls)
                        == nat_max(eval_atom(atoms.index_at(i), nodes, ls), eval_atoms_from(i + 1, atoms, nodes, ls))
                }
        })
    decreases atoms.len()
{
    if atoms.len() == 0 {
        0
    } else {
        eval_atoms_from_bridge(atoms.subrange(1, atoms.len()))
    }
}

/// Pass-2 bridge: evaluating a singleton `LVL_ZERO` atom yields its offset `off`.
pub open(pub) ghost fn eval_atoms_singleton_bridge(off: u32) -> (r: Nat)
    ensures r == 0
        && (forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
            eval_atoms(Seq::singleton((LVL_ZERO, off)), nodes, ls) == (off as Nat)
        })
{
    0
}

/// Pass-2 algebraic bridge for `eval_atom` lower bound (`x.1 <= eval_atom(x)`).
pub open(pub) ghost fn eval_atom_ge_off_bridge(x: (u32, u32)) -> (r: Nat)
    ensures r == 0
        && (forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
            (x.1 as Nat) <= eval_atom(x, nodes, ls)
        })
{
    0
}

/// Pass-2 bridge: `(LVL_ZERO, k)` evaluates to `k`.
pub open(pub) ghost fn eval_atom_zero_bridge(x: (u32, u32)) -> (r: Nat)
    ensures r == 0
        && (x.0 == LVL_ZERO ==>
            forall nodes: Seq<LevelNode>, ls: Seq<Nat> {
                eval_atom(x, nodes, ls) == (x.1 as Nat)
            })
{
    if x.0 == LVL_ZERO { 0 } else { 0 }
}

/// Pass-2 bridge for same-base atoms; their monotonicity is the law `eval_atom_mono`.
pub open(pub) ghost fn eval_atom_mono_bridge(base: u32, kx: u32, ky: u32) -> (r: Nat)
    ensures r == 0
{
    0
}

/// Same-base atoms are monotone in their offset.
pub law eval_atom_mono(base: u32, kx: u32, ky: u32, nodes: Seq<LevelNode>, ls: Seq<Nat>)
    requires kx <= ky
    ensures eval_atom((base, kx), nodes, ls) <= eval_atom((base, ky), nodes, ls)
    by crush([eval_atom]);

/// Pass-2 algebraic bridge for `nat_max` 3-variable identities (used to derive acyclic 4-variable
/// merge identities inside `nat_max_alg_hint`).
pub open(pub) ghost fn nat_max_alg_bridge() -> (r: Nat)
    ensures ((r == 0
        && (forall a: Nat, b: Nat, c: Nat { nat_max(nat_max(a, b), c) == nat_max(a, nat_max(b, c)) }))
        && ((forall a: Nat, b: Nat, c: Nat { nat_max(a, nat_max(b, c)) == nat_max(nat_max(a, b), c) })
            && (forall a: Nat, b: Nat, c: Nat { nat_max(a, nat_max(b, c)) == nat_max(b, nat_max(a, c)) })))
        && (((forall a: Nat { nat_max(a, 0) == a })
            && (forall a: Nat { nat_max(0, a) == a }))
            && ((forall a: Nat, b: Nat { a <= b ==> nat_max(a, b) == b })
                && ((forall a: Nat, b: Nat { b <= a ==> nat_max(a, b) == a })
                    && (forall a: Nat, b: Nat, c: Nat, d: Nat { a <= c && b <= d ==> nat_max(a, b) <= nat_max(c, d) }))))
{
    0
}

// ---- Atom Evaluation Helper Lemmas ------------------------------------------------------------------

/// Evaluating the empty atom sequence yields `0`.
#[simp]
pub law eval_atoms_empty(nodes: Seq<LevelNode>, ls: Seq<Nat>)
    ensures eval_atoms(Seq::empty(), nodes, ls) == 0
    by crush([eval_atoms, Seq::empty]);

/// Prepending an atom folds with `nat_max` on the left.
pub law eval_atoms_cons(hd: (u32, u32), tl: Seq<(u32, u32)>, nodes: Seq<LevelNode>, ls: Seq<Nat>)
    ensures eval_atoms(Seq::cons(hd, tl), nodes, ls) == nat_max(eval_atom(hd, nodes, ls), eval_atoms(tl, nodes, ls))
    by crush([eval_atoms, Seq::cons, Seq::subrange]);

/// Evaluating a singleton atom sequence `[atom]` equals `eval_atom(atom, nodes, ls)`.
#[simp]
pub law eval_atoms_single(atom: (u32, u32), nodes: Seq<LevelNode>, ls: Seq<Nat>)
    ensures eval_atoms(Seq::singleton(atom), nodes, ls) == eval_atom(atom, nodes, ls)
{
    eval_atoms_empty(nodes, ls);
    by crush([eval_atoms, nat_max, Seq::singleton, Seq::push])
}

/// Pushing an atom at the back folds with `nat_max` on the right.
pub law eval_atoms_push(atoms: Seq<(u32, u32)>, atom: (u32, u32), nodes: Seq<LevelNode>, ls: Seq<Nat>)
    ensures eval_atoms(atoms.push(atom), nodes, ls) == nat_max(eval_atoms(atoms, nodes, ls), eval_atom(atom, nodes, ls))
    decreases atoms.len()
{
    if atoms.len() == 0 {
        eval_atoms_empty(nodes, ls);
        eval_atoms_single(atom, nodes, ls);
        by crush([nat_max, Seq::push, Seq::singleton])
    } else {
        let tl: Seq<(u32, u32)> = atoms.subrange(1, atoms.len());
        eval_atoms_push(tl, atom, nodes, ls);
        by crush([eval_atoms, nat_max, Seq::push, Seq::subrange])
    }
}

/// Every atom in `atoms` is a lower bound on `eval_atoms(atoms, nodes, ls)`.
pub law eval_atoms_max_lower_bound(atoms: Seq<(u32, u32)>, i: Nat, nodes: Seq<LevelNode>, ls: Seq<Nat>)
    requires i < atoms.len()
    ensures eval_atom(atoms.index_at(i), nodes, ls) <= eval_atoms(atoms, nodes, ls)
    decreases atoms.len()
{
    if atoms.len() == 0 {
        by crush
    } else {
        if i == 0 {
            by crush([eval_atoms, nat_max])
        } else {
            let tl: Seq<(u32, u32)> = atoms.subrange(1, atoms.len());
            eval_atoms_max_lower_bound(tl, i - 1, nodes, ls);
            by crush([eval_atoms, nat_max, Seq::subrange])
        }
    }
}

/// If every atom in `atoms` evaluates to at most `bound`, then `eval_atoms(atoms, nodes, ls) <= bound`.
pub law eval_atoms_upper_bound(atoms: Seq<(u32, u32)>, bound: Nat, nodes: Seq<LevelNode>, ls: Seq<Nat>)
    requires forall i: Nat { i < atoms.len() ==> eval_atom(atoms.index_at(i), nodes, ls) <= bound }
    ensures eval_atoms(atoms, nodes, ls) <= bound
    decreases atoms.len()
{
    if atoms.len() == 0 {
        eval_atoms_empty(nodes, ls);
        by crush
    } else {
        let tl: Seq<(u32, u32)> = atoms.subrange(1, atoms.len());
        eval_atoms_cons(atoms.index_at(0), tl, nodes, ls);
        assert(eval_atom(atoms.index_at(0), nodes, ls) <= bound);
        assert(forall j: Nat { j < tl.len() ==> eval_atom(tl.index_at(j), nodes, ls) <= bound });
        eval_atoms_upper_bound(tl, bound, nodes, ls);
        by crush([nat_max])
    }
}

/// Every atom evaluates to at least its offset (`atom.1 <= eval_atom(atom, nodes, ls)`).
pub law eval_atom_ge_offset(atom: (u32, u32), nodes: Seq<LevelNode>, ls: Seq<Nat>)
    ensures (atom.1 as Nat) <= eval_atom(atom, nodes, ls)
    by crush([eval_atom]);

/// Dropping a leading constant atom `(0, c)` when a non-zero atom in `rest` has `offset >= c`
/// preserves `eval_atoms` exactly.
pub law eval_atoms_subsumed_const(
    c: u32,
    rest: Seq<(u32, u32)>,
    idx: Nat,
    nodes: Seq<LevelNode>,
    ls: Seq<Nat>,
)
    requires idx < rest.len() && rest.index_at(idx).0 != LVL_ZERO && rest.index_at(idx).1 >= c
    ensures eval_atoms(Seq::cons((LVL_ZERO, c), rest), nodes, ls) == eval_atoms(rest, nodes, ls)
{
    eval_atoms_cons((LVL_ZERO, c), rest, nodes, ls);
    eval_atom_ge_offset(rest.index_at(idx), nodes, ls);
    eval_atoms_max_lower_bound(rest, idx, nodes, ls);
    by crush([eval_atom, nat_max])
}

/// Two atoms sharing a base merge by taking the `max` of their offsets.
pub law eval_atom_shared_base_max(base: u32, ka: u32, kb: u32, nodes: Seq<LevelNode>, ls: Seq<Nat>)
    ensures eval_atom((base, if ka >= kb { ka } else { kb }), nodes, ls)
        == nat_max(eval_atom((base, ka), nodes, ls), eval_atom((base, kb), nodes, ls))
{
    if base == LVL_ZERO {
        if ka >= kb { by crush([eval_atom, nat_max]) } else { by crush([eval_atom, nat_max]) }
    } else {
        if ka >= kb { by crush([eval_atom, nat_max]) } else { by crush([eval_atom, nat_max]) }
    }
}

// ---- Soundness Laws (`kernel/level.tl` <-> `kernel/spec/level.tl`) ----------------------------

/// Two atoms with equal base and offset evaluate identically.
pub law eval_atom_eq_of_parts(x: (u32, u32), y: (u32, u32), nodes: Seq<LevelNode>, ls: Seq<Nat>)
    requires x.0 == y.0 && x.1 == y.1
    ensures eval_atom(x, nodes, ls) == eval_atom(y, nodes, ls)
{
    if x.0 == LVL_ZERO {
        by crush([eval_atom])
    } else {
        by crush([eval_atom])
    }
}

/// `atoms_eq_spec(a, b)` implies identical evaluation under every assignment `ls`.
pub law atoms_eq_sound(a: Seq<(u32, u32)>, b: Seq<(u32, u32)>, nodes: Seq<LevelNode>, ls: Seq<Nat>)
    requires atoms_eq_spec(a, b)
    ensures eval_atoms(a, nodes, ls) == eval_atoms(b, nodes, ls)
    decreases a.len()
{
    if a.len() == 0 {
        if b.len() == 0 {
            by crush([eval_atoms, atoms_eq_spec])
        } else {
            by crush([atoms_eq_spec])
        }
    } else {
        if b.len() == 0 {
            by crush([atoms_eq_spec])
        } else {
            let ta: Seq<(u32, u32)> = a.subrange(1, a.len());
            let tb: Seq<(u32, u32)> = b.subrange(1, b.len());
            assert(a.index_at(0).0 == b.index_at(0).0 && a.index_at(0).1 == b.index_at(0).1) by crush([atoms_eq_spec]);
            eval_atom_eq_of_parts(a.index_at(0), b.index_at(0), nodes, ls);
            assert(ta.len() == tb.len()) by crush([atoms_eq_spec]);
            assert(forall j: Nat { j < ta.len() ==> ta.index_at(j).0 == tb.index_at(j).0 }) by crush([atoms_eq_spec]);
            assert(forall j: Nat { j < ta.len() ==> ta.index_at(j).1 == tb.index_at(j).1 }) by crush([atoms_eq_spec]);
            assert(atoms_eq_spec(ta, tb)) by crush([atoms_eq_spec]);
            atoms_eq_sound(ta, tb, nodes, ls);
            by crush([eval_atoms, atoms_eq_spec])
        }
    }
}

/// Two atoms with equal base and `a.1 <= b.1` satisfy `eval_atom(a) <= eval_atom(b)`.
pub law eval_atom_le_of_base_eq(a: (u32, u32), b: (u32, u32), nodes: Seq<LevelNode>, ls: Seq<Nat>)
    requires a.0 == b.0 && a.1 <= b.1
    ensures eval_atom(a, nodes, ls) <= eval_atom(b, nodes, ls)
{
    if a.0 == LVL_ZERO {
        by crush([eval_atom])
    } else {
        by crush([eval_atom])
    }
}

/// A single dominated atom evaluates to at most `eval_atoms(b, nodes, ls)`.
pub law atom_dominated_sound(atom: (u32, u32), b: Seq<(u32, u32)>, nodes: Seq<LevelNode>, ls: Seq<Nat>)
    requires atom_dominated_by(atom, b)
    ensures eval_atom(atom, nodes, ls) <= eval_atoms(b, nodes, ls)
{
    assert(forall j: Nat { j < b.len() ==> (b.index_at(j).1 as Nat) <= eval_atom(b.index_at(j), nodes, ls) }) by {
        forall j: Nat {
            eval_atom_ge_offset(b.index_at(j), nodes, ls);
            by crush
        }
    };
    assert(forall j: Nat { j < b.len() ==> eval_atom(b.index_at(j), nodes, ls) <= eval_atoms(b, nodes, ls) }) by {
        forall j: Nat {
            eval_atoms_max_lower_bound(b, j, nodes, ls);
            by crush
        }
    };
    assert(forall j: Nat {
        (b.index_at(j).0 == atom.0 && atom.1 <= b.index_at(j).1)
            ==> eval_atom(atom, nodes, ls) <= eval_atom(b.index_at(j), nodes, ls)
    }) by {
        forall j: Nat {
            eval_atom_le_of_base_eq(atom, b.index_at(j), nodes, ls);
            by crush
        }
    };
    if atom.0 == LVL_ZERO {
        by crush([atom_dominated_by, eval_atom])
    } else {
        by crush([atom_dominated_by, eval_atom])
    }
}

/// `atoms_leq_fast_spec(a, b)` implies `eval_atoms(a) <= eval_atoms(b)` under every assignment `ls`.
pub law atoms_leq_fast_sound(a: Seq<(u32, u32)>, b: Seq<(u32, u32)>, nodes: Seq<LevelNode>, ls: Seq<Nat>)
    requires atoms_leq_fast_spec(a, b)
    ensures eval_atoms(a, nodes, ls) <= eval_atoms(b, nodes, ls)
{
    assert(forall i: Nat { i < a.len() ==> eval_atom(a.index_at(i), nodes, ls) <= eval_atoms(b, nodes, ls) }) by {
        forall i: Nat {
            atom_dominated_sound(a.index_at(i), b, nodes, ls);
            by crush([atoms_leq_fast_spec])
        }
    };
    eval_atoms_upper_bound(a, eval_atoms(b, nodes, ls), nodes, ls);
    by crush
}

/// Inserting one atom via `merge_atom_into` preserves exact semantic `nat_max`.
pub law merge_atom_into_sound(
    atom: (u32, u32),
    b: Seq<(u32, u32)>,
    nodes: Seq<LevelNode>,
    ls: Seq<Nat>,
)
    ensures eval_atoms(merge_atom_into(atom, b), nodes, ls)
        == nat_max(eval_atom(atom, nodes, ls), eval_atoms(b, nodes, ls))
    decreases b.len()
{
    if b.len() == 0 {
        eval_atoms_empty(nodes, ls);
        eval_atoms_single(atom, nodes, ls);
        by crush([merge_atom_into, nat_max])
    } else {
        let hd: (u32, u32) = b.index_at(0);
        let tl: Seq<(u32, u32)> = b.subrange(1, b.len());
        if atom.0 < hd.0 {
            assert(merge_atom_into(atom, b) == Seq::cons(atom, b));
            eval_atoms_cons(atom, b, nodes, ls);
            by crush
        } else if atom.0 == hd.0 {
            let mx: u32 = if atom.1 >= hd.1 { atom.1 } else { hd.1 };
            eval_atom_shared_base_max(atom.0, atom.1, hd.1, nodes, ls);
            assert(eval_atom((atom.0, mx), nodes, ls)
                == nat_max(eval_atom(atom, nodes, ls), eval_atom(hd, nodes, ls)));
            assert(eval_atoms(merge_atom_into(atom, b), nodes, ls)
                == nat_max(eval_atom((atom.0, mx), nodes, ls), eval_atoms(tl, nodes, ls)));
            assert(eval_atoms(b, nodes, ls) == nat_max(eval_atom(hd, nodes, ls), eval_atoms(tl, nodes, ls)));
            by crush([nat_max])
        } else {
            merge_atom_into_sound(atom, tl, nodes, ls);
            assert(eval_atoms(merge_atom_into(atom, b), nodes, ls)
                == nat_max(eval_atom(hd, nodes, ls), eval_atoms(merge_atom_into(atom, tl), nodes, ls)));
            assert(eval_atoms(b, nodes, ls) == nat_max(eval_atom(hd, nodes, ls), eval_atoms(tl, nodes, ls)));
            by crush([nat_max])
        }
    }
}

/// `merge_atoms_spec(a, b)` computes exact semantic `nat_max` of its two normalized atom sequences.
pub law merge_atoms_sound(
    a: Seq<(u32, u32)>,
    b: Seq<(u32, u32)>,
    nodes: Seq<LevelNode>,
    ls: Seq<Nat>,
)
    ensures eval_atoms(merge_atoms_spec(a, b), nodes, ls)
        == nat_max(eval_atoms(a, nodes, ls), eval_atoms(b, nodes, ls))
    decreases a.len()
{
    if a.len() == 0 {
        eval_atoms_empty(nodes, ls);
        by crush([merge_atoms_spec, nat_max])
    } else {
        let ta: Seq<(u32, u32)> = a.subrange(1, a.len());
        merge_atoms_sound(ta, b, nodes, ls);
        merge_atom_into_sound(a.index_at(0), merge_atoms_spec(ta, b), nodes, ls);
        by crush([merge_atoms_spec, eval_atoms, nat_max])
    }
}

/// Every well-formed arena entry `norm_atoms[id]` evaluates identically to `denote_level(nodes, id)`.
pub law norm_atoms_sound(arena: LevelArena, id: Nat, ls: Seq<Nat>)
    requires level_arena_wf(arena) && id < arena.nodes.view().len()
    ensures eval_atoms(arena.norm_atoms.view().index_at(id).view(), arena.nodes.view(), ls)
        == denote_level(arena.nodes.view(), id).eval(ls)
    by crush([level_arena_wf]);

/// A single zero-constant atom `[(0, 0)]` evaluates to `0`.
pub law eval_atoms_zero_single(atoms: Seq<(u32, u32)>, nodes: Seq<LevelNode>, ls: Seq<Nat>)
    requires atoms.len() == 1 && atoms.index_at(0).0 == LVL_ZERO && atoms.index_at(0).1 == 0u32
    ensures eval_atoms(atoms, nodes, ls) == 0
{
    if atoms.len() == 0 {
        by crush
    } else {
        let tl: Seq<(u32, u32)> = atoms.subrange(1, atoms.len());
        if tl.len() == 0 {
            by crush([eval_atoms, eval_atom, nat_max])
        } else {
            by crush
        }
    }
}

/// `arena_is_zero_spec(arena, u)` implies `denote_level(u).eval(ls) == 0` for every assignment `ls`.
pub law arena_is_zero_sound(arena: LevelArena, u: u32, ls: Seq<Nat>)
    requires level_arena_wf(arena) && (u as Nat) < arena.nodes.view().len() && arena_is_zero_spec(arena, u)
    ensures denote_level(arena.nodes.view(), u as Nat).eval(ls) == 0
{
    norm_atoms_sound(arena, u as Nat, ls);
    assert((u as Nat) < arena.norm_atoms.view().len());
    assert(!((u as Nat) >= arena.norm_atoms.view().len()));
    assert(arena.norm_atoms.view().index_at(u as Nat).view().len() == 1
        && arena.norm_atoms.view().index_at(u as Nat).view().index_at(0).0 == LVL_ZERO
        && arena.norm_atoms.view().index_at(u as Nat).view().index_at(0).1 == 0u32);
    eval_atoms_zero_single(arena.norm_atoms.view().index_at(u as Nat).view(), arena.nodes.view(), ls);
    by crush
}

/// `arena_is_leq_spec(arena, u, v)` implies semantic level inequality `denote(u) <= denote(v)`.
pub law exec_level_leq_sound(arena: LevelArena, u: u32, v: u32)
    requires level_arena_wf(arena)
        && (u as Nat) < arena.nodes.view().len()
        && (v as Nat) < arena.nodes.view().len()
        && arena_is_leq_spec(arena, u, v)
    ensures denote_level(arena.nodes.view(), u as Nat).LE(denote_level(arena.nodes.view(), v as Nat))
{
    forall ls: Seq<Nat> {
        norm_atoms_sound(arena, u as Nat, ls);
        norm_atoms_sound(arena, v as Nat, ls);
        assert(denote_level(arena.nodes.view(), u as Nat).eval(ls)
            == eval_atoms(arena.norm_atoms.view().index_at(u as Nat).view(), arena.nodes.view(), ls));
        assert(denote_level(arena.nodes.view(), v as Nat).eval(ls)
            == eval_atoms(arena.norm_atoms.view().index_at(v as Nat).view(), arena.nodes.view(), ls));
        assert((u == v) ==> denote_level(arena.nodes.view(), u as Nat).eval(ls) <= denote_level(arena.nodes.view(), v as Nat).eval(ls));
        assert(arena_is_zero_spec(arena, u) ==> denote_level(arena.nodes.view(), u as Nat).eval(ls) <= denote_level(arena.nodes.view(), v as Nat).eval(ls)) by {
            arena_is_zero_sound(arena, u, ls);
            by crush
        };
        assert(atoms_leq_fast_spec(
            arena.norm_atoms.view().index_at(u as Nat).view(),
            arena.norm_atoms.view().index_at(v as Nat).view(),
        ) ==> denote_level(arena.nodes.view(), u as Nat).eval(ls) <= denote_level(arena.nodes.view(), v as Nat).eval(ls)) by {
            atoms_leq_fast_sound(
                arena.norm_atoms.view().index_at(u as Nat).view(),
                arena.norm_atoms.view().index_at(v as Nat).view(),
                arena.nodes.view(),
                ls,
            );
            by crush
        };
        by crush([arena_is_leq_spec])
    }
}

/// `arena_is_eq_spec(arena, u, v)` implies semantic level equivalence `denote(u) ≈ denote(v)`.
pub law exec_level_eq_sound(arena: LevelArena, u: u32, v: u32)
    requires level_arena_wf(arena)
        && (u as Nat) < arena.nodes.view().len()
        && (v as Nat) < arena.nodes.view().len()
        && arena_is_eq_spec(arena, u, v)
    ensures denote_level(arena.nodes.view(), u as Nat).Equiv(denote_level(arena.nodes.view(), v as Nat))
{
    assert((u == v) ==> denote_level(arena.nodes.view(), u as Nat).Equiv(denote_level(arena.nodes.view(), v as Nat))) by {
        by crush([VLevel::Equiv])
    };
    assert(atoms_eq_spec(
        arena.norm_atoms.view().index_at(u as Nat).view(),
        arena.norm_atoms.view().index_at(v as Nat).view(),
    ) ==> denote_level(arena.nodes.view(), u as Nat).Equiv(denote_level(arena.nodes.view(), v as Nat))) by {
        forall ls: Seq<Nat> {
            norm_atoms_sound(arena, u as Nat, ls);
            norm_atoms_sound(arena, v as Nat, ls);
            assert(denote_level(arena.nodes.view(), u as Nat).eval(ls)
                == eval_atoms(arena.norm_atoms.view().index_at(u as Nat).view(), arena.nodes.view(), ls));
            assert(denote_level(arena.nodes.view(), v as Nat).eval(ls)
                == eval_atoms(arena.norm_atoms.view().index_at(v as Nat).view(), arena.nodes.view(), ls));
            atoms_eq_sound(
                arena.norm_atoms.view().index_at(u as Nat).view(),
                arena.norm_atoms.view().index_at(v as Nat).view(),
                arena.nodes.view(),
                ls,
            );
            by crush
        }
    };
    assert((arena_is_leq_spec(arena, u, v) && arena_is_leq_spec(arena, v, u))
        ==> denote_level(arena.nodes.view(), u as Nat).Equiv(denote_level(arena.nodes.view(), v as Nat))) by {
        exec_level_leq_sound(arena, u, v);
        exec_level_leq_sound(arena, v, u);
        level_equiv_antisymm(
            denote_level(arena.nodes.view(), u as Nat),
            denote_level(arena.nodes.view(), v as Nat),
        );
        by crush
    };
    by crush([arena_is_eq_spec])
}

// ---- Arena Extension Monotonicity & Canonical Atom Helper Lemmas ------------------------------------

/// Every node in `nodes` satisfies `level_node_acyclic_at`.
pub open(pub) ghost fn level_nodes_acyclic(nodes: Seq<LevelNode>) -> Prop {
    forall id: Nat { id < nodes.len() ==> level_node_acyclic_at(nodes.index_at(id), id) }
}

/// Instantiates `level_nodes_acyclic(nodes)` at a valid index `id`.
pub law level_nodes_acyclic_at(nodes: Seq<LevelNode>, id: Nat)
    requires level_nodes_acyclic(nodes) && id < nodes.len()
    ensures level_node_acyclic_at(nodes.index_at(id), id)
    by crush([level_nodes_acyclic]);

/// Congruence rewrite for `level_node_acyclic_at`.
pub law level_node_acyclic_at_rw(n1: LevelNode, n2: LevelNode, id: Nat)
    requires n1 == n2 && level_node_acyclic_at(n1, id)
    ensures level_node_acyclic_at(n2, id)
    by crush;

/// Acyclicity child bound for `LevelNode::Succ(a)`.
pub law level_acyclic_succ(nodes: Seq<LevelNode>, id: Nat, a: u32)
    requires level_nodes_acyclic(nodes) && id < nodes.len() && nodes.index_at(id) == LevelNode::Succ(a)
    ensures (a as Nat) < id && (a as Nat) < nodes.len()
{
    level_nodes_acyclic_at(nodes, id);
    level_node_acyclic_at_rw(nodes.index_at(id), LevelNode::Succ(a), id);
    assert((a as Nat) < id) by crush([level_node_acyclic_at]);
    by crush
}

/// Acyclicity child bounds for `LevelNode::Max(a, b)`.
pub law level_acyclic_max(nodes: Seq<LevelNode>, id: Nat, a: u32, b: u32)
    requires level_nodes_acyclic(nodes) && id < nodes.len() && nodes.index_at(id) == LevelNode::Max(a, b)
    ensures (a as Nat) < id && (b as Nat) < id && (a as Nat) < nodes.len() && (b as Nat) < nodes.len()
{
    level_nodes_acyclic_at(nodes, id);
    level_node_acyclic_at_rw(nodes.index_at(id), LevelNode::Max(a, b), id);
    assert((a as Nat) < id && (b as Nat) < id) by crush([level_node_acyclic_at]);
    by crush
}

/// Acyclicity child bounds for `LevelNode::IMax(a, b)`.
pub law level_acyclic_imax(nodes: Seq<LevelNode>, id: Nat, a: u32, b: u32)
    requires level_nodes_acyclic(nodes) && id < nodes.len() && nodes.index_at(id) == LevelNode::IMax(a, b)
    ensures (a as Nat) < id && (b as Nat) < id && (a as Nat) < nodes.len() && (b as Nat) < nodes.len()
{
    level_nodes_acyclic_at(nodes, id);
    level_node_acyclic_at_rw(nodes.index_at(id), LevelNode::IMax(a, b), id);
    assert((a as Nat) < id && (b as Nat) < id) by crush([level_node_acyclic_at]);
    by crush
}

/// Rewrites the RHS of a strict `Nat` inequality along an equality.
pub law nat_lt_rw_r(a: Nat, b: Nat, c: Nat)
    requires a < b && b == c
    ensures a < c
    by crush;

/// From `a < b + 1` and `!(a < b)`, deduces `a == b`.
pub law nat_eq_of_lt_succ_not_lt(a: Nat, b: Nat)
    requires a < b + 1 && !(a < b)
    ensures a == b
    by crush;

/// Congruence rewrite for `level_node_acyclic_at` on both node and index.
pub law level_node_acyclic_at_rw_id(n1: LevelNode, n2: LevelNode, i1: Nat, i2: Nat)
    requires n1 == n2 && i1 == i2 && level_node_acyclic_at(n1, i1)
    ensures level_node_acyclic_at(n2, i2)
    by crush;

/// Pushing an acyclic node onto acyclic `nodes` preserves `level_nodes_acyclic`.
pub law level_nodes_acyclic_push(nodes: Seq<LevelNode>, extra: LevelNode)
    requires level_nodes_acyclic(nodes) && level_node_acyclic_at(extra, nodes.len())
    ensures level_nodes_acyclic(nodes.push(extra))
{
    let n: Nat = nodes.len();
    let ext: Seq<LevelNode> = nodes.push(extra);
    assert(ext.len() == n + 1) by crush([Seq::push]);
    forall id: Nat {
        if id < n {
            assert(ext.index_at(id) == nodes.index_at(id)) by crush([Seq::push]);
            level_nodes_acyclic_at(nodes, id);
            level_node_acyclic_at_rw(nodes.index_at(id), ext.index_at(id), id);
            by crush
        } else if id < ext.len() {
            nat_lt_rw_r(id, ext.len(), n + 1);
            nat_eq_of_lt_succ_not_lt(id, n);
            assert(ext.index_at(n) == extra) by crush([Seq::push]);
            assert(ext.index_at(id) == extra);
            level_node_acyclic_at_rw_id(extra, ext.index_at(id), n, id);
            by crush
        } else {
            by crush
        }
    }
}

/// Extracts `level_nodes_acyclic(arena.nodes.view())` from `level_arena_wf(arena)`.
pub law level_arena_nodes_acyclic(arena: LevelArena)
    requires level_arena_wf(arena)
    ensures level_nodes_acyclic(arena.nodes.view())
{
    forall id: Nat {
        assert(id < arena.nodes.view().len() ==> level_node_acyclic(arena.nodes.view(), id))
            by crush([level_arena_wf]);
        by crush([level_node_acyclic])
    }
}

/// One-step unfolding of `denote_level_fuel` on `LevelNode::Zero`.
pub law denote_level_fuel_zero(f: Nat, nodes: Seq<LevelNode>, id: Nat)
    requires id < nodes.len() && nodes.index_at(id) == LevelNode::Zero
    ensures denote_level_fuel(f + 1, nodes, id) == VLevel::zero
    by crush([denote_level_fuel]);

/// One-step unfolding of `denote_level_fuel` on `LevelNode::Param(nid)`.
pub law denote_level_fuel_param(f: Nat, nodes: Seq<LevelNode>, id: Nat, nid: u32)
    requires id < nodes.len() && nodes.index_at(id) == LevelNode::Param(nid)
    ensures denote_level_fuel(f + 1, nodes, id) == VLevel::param(nid as Nat)
    by crush([denote_level_fuel]);

/// One-step unfolding of `denote_level_fuel` on `LevelNode::Succ(a)`.
pub law denote_level_fuel_succ(f: Nat, nodes: Seq<LevelNode>, id: Nat, a: u32)
    requires id < nodes.len() && nodes.index_at(id) == LevelNode::Succ(a)
    ensures denote_level_fuel(f + 1, nodes, id) == VLevel::succ(denote_level_fuel(f, nodes, a as Nat))
    by crush([denote_level_fuel]);

/// One-step unfolding of `denote_level_fuel` on `LevelNode::Max(a, b)`.
pub law denote_level_fuel_max(f: Nat, nodes: Seq<LevelNode>, id: Nat, a: u32, b: u32)
    requires id < nodes.len() && nodes.index_at(id) == LevelNode::Max(a, b)
    ensures denote_level_fuel(f + 1, nodes, id)
        == VLevel::max(denote_level_fuel(f, nodes, a as Nat), denote_level_fuel(f, nodes, b as Nat))
    by crush([denote_level_fuel]);

/// One-step unfolding of `denote_level_fuel` on `LevelNode::IMax(a, b)`.
pub law denote_level_fuel_imax(f: Nat, nodes: Seq<LevelNode>, id: Nat, a: u32, b: u32)
    requires id < nodes.len() && nodes.index_at(id) == LevelNode::IMax(a, b)
    ensures denote_level_fuel(f + 1, nodes, id)
        == VLevel::imax(denote_level_fuel(f, nodes, a as Nat), denote_level_fuel(f, nodes, b as Nat))
    by crush([denote_level_fuel]);

/// Fuel irrelevance for `denote_level_fuel`: on acyclic `nodes`, any `fuel1, fuel2 > id` yield identical `VLevel`s.
pub law denote_level_fuel_ge(fuel1: Nat, fuel2: Nat, nodes: Seq<LevelNode>, id: Nat)
    requires level_nodes_acyclic(nodes) && id < nodes.len() && id < fuel1 && id < fuel2
    ensures denote_level_fuel(fuel1, nodes, id) == denote_level_fuel(fuel2, nodes, id)
    decreases fuel1
{
    if fuel1 == 0 {
        by crush
    } else if fuel2 == 0 {
        by crush
    } else {
        match nodes.index_at(id) {
            LevelNode::Zero => {
                denote_level_fuel_zero(fuel1 - 1, nodes, id);
                denote_level_fuel_zero(fuel2 - 1, nodes, id);
                by crush
            }
            LevelNode::Param(nid) => {
                denote_level_fuel_param(fuel1 - 1, nodes, id, nid);
                denote_level_fuel_param(fuel2 - 1, nodes, id, nid);
                by crush
            }
            LevelNode::Succ(a) => {
                level_acyclic_succ(nodes, id, a);
                assert((a as Nat) < fuel1 - 1 && (a as Nat) < fuel2 - 1);
                denote_level_fuel_ge(fuel1 - 1, fuel2 - 1, nodes, a as Nat);
                denote_level_fuel_succ(fuel1 - 1, nodes, id, a);
                denote_level_fuel_succ(fuel2 - 1, nodes, id, a);
                by crush
            }
            LevelNode::Max(a, b) => {
                level_acyclic_max(nodes, id, a, b);
                assert((a as Nat) < fuel1 - 1 && (a as Nat) < fuel2 - 1);
                assert((b as Nat) < fuel1 - 1 && (b as Nat) < fuel2 - 1);
                denote_level_fuel_ge(fuel1 - 1, fuel2 - 1, nodes, a as Nat);
                denote_level_fuel_ge(fuel1 - 1, fuel2 - 1, nodes, b as Nat);
                denote_level_fuel_max(fuel1 - 1, nodes, id, a, b);
                denote_level_fuel_max(fuel2 - 1, nodes, id, a, b);
                by crush
            }
            LevelNode::IMax(a, b) => {
                level_acyclic_imax(nodes, id, a, b);
                assert((a as Nat) < fuel1 - 1 && (a as Nat) < fuel2 - 1);
                assert((b as Nat) < fuel1 - 1 && (b as Nat) < fuel2 - 1);
                denote_level_fuel_ge(fuel1 - 1, fuel2 - 1, nodes, a as Nat);
                denote_level_fuel_ge(fuel1 - 1, fuel2 - 1, nodes, b as Nat);
                denote_level_fuel_imax(fuel1 - 1, nodes, id, a, b);
                denote_level_fuel_imax(fuel2 - 1, nodes, id, a, b);
                by crush
            }
        }
    }
}

/// Unfolding law for `denote_level` on `LevelNode::Zero`.
pub law denote_level_zero(nodes: Seq<LevelNode>, id: Nat)
    requires level_nodes_acyclic(nodes) && id < nodes.len() && nodes.index_at(id) == LevelNode::Zero
    ensures denote_level(nodes, id) == VLevel::zero
{
    denote_level_fuel_ge(1 + id, id + 1, nodes, id);
    denote_level_fuel_zero(id, nodes, id);
    by crush([denote_level])
}

/// Unfolding law for `denote_level` on `LevelNode::Param(nid)`.
pub law denote_level_param(nodes: Seq<LevelNode>, id: Nat, nid: u32)
    requires level_nodes_acyclic(nodes) && id < nodes.len() && nodes.index_at(id) == LevelNode::Param(nid)
    ensures denote_level(nodes, id) == VLevel::param(nid as Nat)
{
    denote_level_fuel_ge(1 + id, id + 1, nodes, id);
    denote_level_fuel_param(id, nodes, id, nid);
    by crush([denote_level])
}

/// Unfolding law for `denote_level` on `LevelNode::Succ(a)`.
pub law denote_level_succ(nodes: Seq<LevelNode>, id: Nat, a: u32)
    requires level_nodes_acyclic(nodes) && id < nodes.len() && nodes.index_at(id) == LevelNode::Succ(a)
    ensures denote_level(nodes, id) == VLevel::succ(denote_level(nodes, a as Nat))
{
    level_acyclic_succ(nodes, id, a);
    denote_level_fuel_ge(1 + id, id + 1, nodes, id);
    denote_level_fuel_succ(id, nodes, id, a);
    denote_level_fuel_ge(id, 1 + (a as Nat), nodes, a as Nat);
    by crush([denote_level])
}

/// Unfolding law for `denote_level` on `LevelNode::Max(a, b)`.
pub law denote_level_max(nodes: Seq<LevelNode>, id: Nat, a: u32, b: u32)
    requires level_nodes_acyclic(nodes) && id < nodes.len() && nodes.index_at(id) == LevelNode::Max(a, b)
    ensures denote_level(nodes, id) == VLevel::max(denote_level(nodes, a as Nat), denote_level(nodes, b as Nat))
{
    level_acyclic_max(nodes, id, a, b);
    denote_level_fuel_ge(1 + id, id + 1, nodes, id);
    denote_level_fuel_max(id, nodes, id, a, b);
    denote_level_fuel_ge(id, 1 + (a as Nat), nodes, a as Nat);
    denote_level_fuel_ge(id, 1 + (b as Nat), nodes, b as Nat);
    by crush([denote_level])
}

/// Unfolding law for `denote_level` on `LevelNode::IMax(a, b)`.
pub law denote_level_imax(nodes: Seq<LevelNode>, id: Nat, a: u32, b: u32)
    requires level_nodes_acyclic(nodes) && id < nodes.len() && nodes.index_at(id) == LevelNode::IMax(a, b)
    ensures denote_level(nodes, id) == VLevel::imax(denote_level(nodes, a as Nat), denote_level(nodes, b as Nat))
{
    level_acyclic_imax(nodes, id, a, b);
    denote_level_fuel_ge(1 + id, id + 1, nodes, id);
    denote_level_fuel_imax(id, nodes, id, a, b);
    denote_level_fuel_ge(id, 1 + (a as Nat), nodes, a as Nat);
    denote_level_fuel_ge(id, 1 + (b as Nat), nodes, b as Nat);
    by crush([denote_level])
}

/// Fuel-indexed extension monotonicity for `denote_level_fuel` on acyclic `nodes`.
pub law denote_level_fuel_extend(fuel: Nat, nodes: Seq<LevelNode>, extra: LevelNode, id: Nat)
    requires level_nodes_acyclic(nodes) && id < nodes.len()
    ensures denote_level_fuel(fuel, nodes.push(extra), id) == denote_level_fuel(fuel, nodes, id)
    decreases fuel
{
    if fuel == 0 {
        by crush([denote_level_fuel])
    } else {
        let ext: Seq<LevelNode> = nodes.push(extra);
        assert(ext.len() == nodes.len() + 1);
        assert(id < ext.len());
        assert(ext.index_at(id) == nodes.index_at(id));
        match nodes.index_at(id) {
            LevelNode::Zero => {
                denote_level_fuel_zero(fuel - 1, nodes, id);
                denote_level_fuel_zero(fuel - 1, ext, id);
                by crush
            }
            LevelNode::Param(nid) => {
                denote_level_fuel_param(fuel - 1, nodes, id, nid);
                denote_level_fuel_param(fuel - 1, ext, id, nid);
                by crush
            }
            LevelNode::Succ(a) => {
                level_acyclic_succ(nodes, id, a);
                denote_level_fuel_extend(fuel - 1, nodes, extra, a as Nat);
                denote_level_fuel_succ(fuel - 1, nodes, id, a);
                denote_level_fuel_succ(fuel - 1, ext, id, a);
                by crush
            }
            LevelNode::Max(a, b) => {
                level_acyclic_max(nodes, id, a, b);
                denote_level_fuel_extend(fuel - 1, nodes, extra, a as Nat);
                denote_level_fuel_extend(fuel - 1, nodes, extra, b as Nat);
                denote_level_fuel_max(fuel - 1, nodes, id, a, b);
                denote_level_fuel_max(fuel - 1, ext, id, a, b);
                by crush
            }
            LevelNode::IMax(a, b) => {
                level_acyclic_imax(nodes, id, a, b);
                denote_level_fuel_extend(fuel - 1, nodes, extra, a as Nat);
                denote_level_fuel_extend(fuel - 1, nodes, extra, b as Nat);
                denote_level_fuel_imax(fuel - 1, nodes, id, a, b);
                denote_level_fuel_imax(fuel - 1, ext, id, a, b);
                by crush
            }
        }
    }
}

/// Pushing any `LevelNode` onto acyclic `nodes` preserves `denote_level(nodes, id)` for all `id < nodes.len()`.
pub law denote_level_extend(nodes: Seq<LevelNode>, extra: LevelNode, id: Nat)
    requires level_nodes_acyclic(nodes) && id < nodes.len()
    ensures denote_level(nodes.push(extra), id) == denote_level(nodes, id)
{
    denote_level_fuel_extend(1 + id, nodes, extra, id);
    by crush([denote_level])
}

/// Pushing any `LevelNode` onto acyclic `nodes` preserves `eval_atom` whenever `atom.0 < nodes.len()`.
pub law eval_atom_extend(atom: (u32, u32), nodes: Seq<LevelNode>, extra: LevelNode, ls: Seq<Nat>)
    requires level_nodes_acyclic(nodes) && (atom.0 as Nat) < nodes.len()
    ensures eval_atom(atom, nodes.push(extra), ls) == eval_atom(atom, nodes, ls)
{
    if atom.0 == LVL_ZERO {
        by crush([eval_atom])
    } else {
        denote_level_extend(nodes, extra, atom.0 as Nat);
        by crush([eval_atom])
    }
}

/// Pushing any `LevelNode` onto acyclic `nodes` preserves `eval_atoms` whenever every atom base is `< nodes.len()`.
pub law eval_atoms_extend(
    atoms: Seq<(u32, u32)>,
    nodes: Seq<LevelNode>,
    extra: LevelNode,
    ls: Seq<Nat>,
)
    requires level_nodes_acyclic(nodes)
        && (forall i: Nat { i < atoms.len() ==> (atoms.index_at(i).0 as Nat) < nodes.len() })
    ensures eval_atoms(atoms, nodes.push(extra), ls) == eval_atoms(atoms, nodes, ls)
    decreases atoms.len()
{
    if atoms.len() == 0 {
        by crush([eval_atoms])
    } else {
        let tl: Seq<(u32, u32)> = atoms.subrange(1, atoms.len());
        assert((atoms.index_at(0).0 as Nat) < nodes.len());
        eval_atom_extend(atoms.index_at(0), nodes, extra, ls);
        assert(forall j: Nat { j < tl.len() ==> (tl.index_at(j).0 as Nat) < nodes.len() });
        eval_atoms_extend(tl, nodes, extra, ls);
        by crush([eval_atoms])
    }
}

/// `arena_is_nonzero_spec(arena, id)` implies `denote_level(id).eval(ls) > 0` under every `ls`.
pub law arena_is_nonzero_sound(arena: LevelArena, id: u32, ls: Seq<Nat>)
    requires level_arena_wf(arena) && arena_is_nonzero_spec(arena, id)
    ensures denote_level(arena.nodes.view(), id as Nat).eval(ls) > 0
{
    assert((id as Nat) < arena.nodes.view().len()) by crush([level_arena_wf, arena_is_nonzero_spec]);
    norm_atoms_sound(arena, id as Nat, ls);
    let atoms: Seq<(u32, u32)> = arena.norm_atoms.view().index_at(id as Nat).view();
    assert(forall i: Nat {
        i < atoms.len() ==> (atoms.index_at(i).1 as Nat) <= eval_atoms(atoms, arena.nodes.view(), ls)
    }) by {
        forall i: Nat {
            eval_atom_ge_offset(atoms.index_at(i), arena.nodes.view(), ls);
            eval_atoms_max_lower_bound(atoms, i, arena.nodes.view(), ls);
            by crush
        }
    };
    by crush([arena_is_nonzero_spec])
}

/// Every atom offset is bounded above by `max_offset_spec`.
pub law max_offset_upper(atoms: Seq<(u32, u32)>, j: Nat)
    requires j < atoms.len()
    ensures (atoms.index_at(j).1 as Nat) <= max_offset_spec(atoms)
    decreases atoms.len()
{
    if atoms.len() == 0 {
        by crush
    } else {
        if j == 0 {
            by crush([max_offset_spec, nat_max])
        } else {
            let tl: Seq<(u32, u32)> = atoms.subrange(1, atoms.len());
            max_offset_upper(tl, j - 1);
            by crush([max_offset_spec, nat_max, Seq::subrange])
        }
    }
}

/// `bump_atoms_spec` preserves sequence length.
pub law bump_atoms_len(atoms: Seq<(u32, u32)>)
    ensures bump_atoms_spec(atoms).len() == atoms.len()
    decreases atoms.len()
{
    if atoms.len() == 0 {
        by crush([bump_atoms_spec, Seq::empty])
    } else {
        let tl: Seq<(u32, u32)> = atoms.subrange(1, atoms.len());
        bump_atoms_len(tl);
        by crush([bump_atoms_spec, Seq::cons, Seq::subrange])
    }
}

/// `bump_atoms_spec` preserves base and increments offset at every valid index `i` whose offset
/// is below `u32::MAX` (the executable `mk_succ` traps on overflow).
pub law bump_atoms_index(atoms: Seq<(u32, u32)>, i: Nat)
    requires i < atoms.len() && atoms.index_at(i).1 < u32::MAX
    ensures bump_atoms_spec(atoms).index_at(i).0 == atoms.index_at(i).0
        && bump_atoms_spec(atoms).index_at(i).1 == atoms.index_at(i).1 + 1u32
    decreases atoms.len()
{
    if atoms.len() == 0 {
        by crush
    } else {
        if i == 0 {
            by crush([bump_atoms_spec, Seq::cons])
        } else {
            let tl: Seq<(u32, u32)> = atoms.subrange(1, atoms.len());
            bump_atoms_index(tl, i - 1);
            by crush([bump_atoms_spec, Seq::cons, Seq::subrange])
        }
    }
}

/// Bumping a single atom's offset adds `1` to `eval_atom`.
pub law eval_atom_bump(atom: (u32, u32), nodes: Seq<LevelNode>, ls: Seq<Nat>)
    requires atom.1 < u32::MAX
    ensures eval_atom((atom.0, atom.1 + 1u32), nodes, ls) == eval_atom(atom, nodes, ls) + 1
{
    if atom.0 == LVL_ZERO {
        by crush([eval_atom])
    } else {
        by crush([eval_atom])
    }
}

/// `nat_max` distributes over `+ 1` on both arguments.
pub law nat_max_succ_succ(x: Nat, y: Nat)
    ensures nat_max(x + 1, y + 1) == nat_max(x, y) + 1
{
    if x <= y { by crush([nat_max]) } else { by crush([nat_max]) }
}

/// Any zero-length atom sequence evaluates to `0`.
pub law eval_atoms_of_len_zero(atoms: Seq<(u32, u32)>, nodes: Seq<LevelNode>, ls: Seq<Nat>)
    requires atoms.len() == 0
    ensures eval_atoms(atoms, nodes, ls) == 0
{
    if atoms.len() == 0 { by crush([eval_atoms]) } else { by crush }
}

/// `nat_max(x, 0) == x`.
pub law nat_max_zero_r(x: Nat)
    ensures nat_max(x, 0) == x
    by crush([nat_max]);

/// Bumping a non-empty atom sequence adds `1` to `eval_atoms`.
pub law eval_atoms_bump_nonempty(atoms: Seq<(u32, u32)>, nodes: Seq<LevelNode>, ls: Seq<Nat>)
    requires atoms.len() > 0 && max_offset_spec(atoms) < (u32::MAX as Nat)
    ensures eval_atoms(bump_atoms_spec(atoms), nodes, ls) == eval_atoms(atoms, nodes, ls) + 1
    decreases atoms.len()
{
    if atoms.len() == 0 {
        by crush
    } else {
        let hd: (u32, u32) = atoms.index_at(0);
        let tl: Seq<(u32, u32)> = atoms.subrange(1, atoms.len());
        let bhd: (u32, u32) = (hd.0, hd.1 + 1u32);
        max_offset_upper(atoms, 0);
        assert(max_offset_spec(tl) <= max_offset_spec(atoms)) by crush([max_offset_spec, nat_max]);
        eval_atom_bump(hd, nodes, ls);
        eval_atoms_cons(bhd, bump_atoms_spec(tl), nodes, ls);
        assert(bump_atoms_spec(atoms) == Seq::cons(bhd, bump_atoms_spec(tl))) by crush([bump_atoms_spec]);
        assert(eval_atoms(atoms, nodes, ls) == nat_max(eval_atom(hd, nodes, ls), eval_atoms(tl, nodes, ls)))
            by crush([eval_atoms]);
        if tl.len() > 0 {
            eval_atoms_bump_nonempty(tl, nodes, ls);
            nat_max_succ_succ(eval_atom(hd, nodes, ls), eval_atoms(tl, nodes, ls));
            by crush
        } else {
            assert(tl.len() == 0);
            bump_atoms_len(tl);
            eval_atoms_of_len_zero(tl, nodes, ls);
            eval_atoms_of_len_zero(bump_atoms_spec(tl), nodes, ls);
            nat_max_zero_r(eval_atom(hd, nodes, ls));
            nat_max_zero_r(eval_atom(bhd, nodes, ls));
            by crush
        }
    }
}

/// Extracts the base upper bound at index `i` from `atoms_sorted_canon`.
pub law atoms_sorted_canon_bound(atoms: Seq<(u32, u32)>, bound: Nat, i: Nat)
    requires atoms_sorted_canon(atoms, bound) && i < atoms.len()
    ensures (atoms.index_at(i).0 as Nat) < bound
    by crush([atoms_sorted_canon]);

/// Extracts strict base ordering at indices `i < j` from `atoms_sorted_canon`.
pub law atoms_sorted_canon_lt(atoms: Seq<(u32, u32)>, bound: Nat, i: Nat, j: Nat)
    requires atoms_sorted_canon(atoms, bound) && i < j && j < atoms.len()
    ensures atoms.index_at(i).0 < atoms.index_at(j).0
    by crush([atoms_sorted_canon]);

/// Extracts constant-atom offset domination from `atoms_sorted_canon`.
pub law atoms_sorted_canon_const(atoms: Seq<(u32, u32)>, bound: Nat, i: Nat, j: Nat)
    requires atoms_sorted_canon(atoms, bound)
        && i < atoms.len()
        && j < atoms.len()
        && atoms.index_at(i).0 == LVL_ZERO
        && atoms.index_at(j).0 != LVL_ZERO
    ensures atoms.index_at(j).1 < atoms.index_at(i).1
    by crush([atoms_sorted_canon]);

/// Bumping every atom offset by `1` preserves `atoms_sorted_canon`.
pub law atoms_sorted_canon_bump(atoms: Seq<(u32, u32)>, bound: Nat)
    requires atoms_sorted_canon(atoms, bound) && max_offset_spec(atoms) < (u32::MAX as Nat)
    ensures atoms_sorted_canon(bump_atoms_spec(atoms), bound)
{
    let bumped: Seq<(u32, u32)> = bump_atoms_spec(atoms);
    bump_atoms_len(atoms);
    assert(forall i: Nat { i < bumped.len() ==> (bumped.index_at(i).0 as Nat) < bound }) by {
        forall i: Nat {
            if i < bumped.len() {
                nat_lt_rw_r(i, bumped.len(), atoms.len());
                max_offset_upper(atoms, i);
                bump_atoms_index(atoms, i);
                atoms_sorted_canon_bound(atoms, bound, i);
                by crush
            } else {
                by crush
            }
        }
    };
    assert(forall i: Nat, j: Nat {
        i < j && j < bumped.len() ==> bumped.index_at(i).0 < bumped.index_at(j).0
    }) by {
        forall i: Nat, j: Nat {
            if i < j && j < bumped.len() {
                nat_lt_rw_r(j, bumped.len(), atoms.len());
                assert(i < atoms.len());
                max_offset_upper(atoms, i);
                bump_atoms_index(atoms, i);
                max_offset_upper(atoms, j);
                bump_atoms_index(atoms, j);
                atoms_sorted_canon_lt(atoms, bound, i, j);
                by crush
            } else {
                by crush
            }
        }
    };
    assert(forall i: Nat, j: Nat {
        i < bumped.len() && j < bumped.len()
            && bumped.index_at(i).0 == LVL_ZERO
            && bumped.index_at(j).0 != LVL_ZERO
            ==> bumped.index_at(j).1 < bumped.index_at(i).1
    }) by {
        forall i: Nat, j: Nat {
            if i < bumped.len() && j < bumped.len() {
                nat_lt_rw_r(i, bumped.len(), atoms.len());
                nat_lt_rw_r(j, bumped.len(), atoms.len());
                max_offset_upper(atoms, i);
                bump_atoms_index(atoms, i);
                max_offset_upper(atoms, j);
                bump_atoms_index(atoms, j);
                if bumped.index_at(i).0 == LVL_ZERO && bumped.index_at(j).0 != LVL_ZERO {
                    assert(atoms.index_at(i).0 == LVL_ZERO && atoms.index_at(j).0 != LVL_ZERO);
                    atoms_sorted_canon_const(atoms, bound, i, j);
                    by crush
                } else {
                    by crush
                }
            } else {
                by crush
            }
        }
    };
    by crush([atoms_sorted_canon])
}

/// A singleton atom `[(base, off)]` with `base < bound` is canonically sorted.
pub law atoms_sorted_canon_single(base: u32, off: u32, bound: Nat)
    requires (base as Nat) < bound
    ensures atoms_sorted_canon(Seq::singleton((base, off)), bound)
{
    let s: Seq<(u32, u32)> = Seq::singleton((base, off));
    assert(s.len() == 1 && s.index_at(0) == (base, off)) by crush([Seq::singleton, Seq::push]);
    assert(forall i: Nat { i < s.len() ==> (s.index_at(i).0 as Nat) < bound }) by {
        forall i: Nat {
            if i == 0 {
                by crush
            } else {
                by crush
            }
        }
    };
    assert(forall i: Nat, j: Nat { i < j && j < s.len() ==> s.index_at(i).0 < s.index_at(j).0 }) by {
        forall i: Nat, j: Nat {
            if j == 0 {
                by crush
            } else {
                by crush
            }
        }
    };
    assert(forall i: Nat, j: Nat {
        i < s.len() && j < s.len() && s.index_at(i).0 == LVL_ZERO && s.index_at(j).0 != LVL_ZERO
            ==> s.index_at(j).1 < s.index_at(i).1
    }) by {
        forall i: Nat, j: Nat {
            if i == 0 {
                if j == 0 {
                    by crush
                } else {
                    by crush
                }
            } else {
                by crush
            }
        }
    };
    by crush([atoms_sorted_canon])
}

/// Weakening the upper bound preserves `atoms_sorted_canon`.
pub law atoms_sorted_canon_weaken(atoms: Seq<(u32, u32)>, bound1: Nat, bound2: Nat)
    requires atoms_sorted_canon(atoms, bound1) && bound1 <= bound2
    ensures atoms_sorted_canon(atoms, bound2)
    by crush([atoms_sorted_canon]);

/// Extracts the base upper bound at index `i` from `atoms_sorted_strict`.
pub law atoms_sorted_strict_bound(atoms: Seq<(u32, u32)>, bound: Nat, i: Nat)
    requires atoms_sorted_strict(atoms, bound) && i < atoms.len()
    ensures (atoms.index_at(i).0 as Nat) < bound
    by crush([atoms_sorted_strict]);

/// Extracts strict base ordering at indices `i < j` from `atoms_sorted_strict`.
pub law atoms_sorted_strict_lt(atoms: Seq<(u32, u32)>, bound: Nat, i: Nat, j: Nat)
    requires atoms_sorted_strict(atoms, bound) && i < j && j < atoms.len()
    ensures atoms.index_at(i).0 < atoms.index_at(j).0
    by crush([atoms_sorted_strict]);

/// Prepending an atom with base `> lo` preserves the `all > lo` property.
pub law seq_all_gt_cons(x: (u32, u32), s: Seq<(u32, u32)>, lo: u32)
    requires lo < x.0 && (forall i: Nat { i < s.len() ==> lo < s.index_at(i).0 })
    ensures forall i: Nat { i < Seq::cons(x, s).len() ==> lo < Seq::cons(x, s).index_at(i).0 }
{
    forall i: Nat {
        if i == 0 { by crush([Seq::cons]) } else { by crush([Seq::cons]) }
    }
}

/// Prepending an atom strictly smaller than all elements of `s` preserves `atoms_sorted_strict`.
pub law atoms_sorted_strict_cons(x: (u32, u32), s: Seq<(u32, u32)>, bound: Nat)
    requires (x.0 as Nat) < bound
        && atoms_sorted_strict(s, bound)
        && (forall i: Nat { i < s.len() ==> x.0 < s.index_at(i).0 })
    ensures atoms_sorted_strict(Seq::cons(x, s), bound)
{
    assert(forall i: Nat { i < Seq::cons(x, s).len() ==> (Seq::cons(x, s).index_at(i).0 as Nat) < bound }) by {
        forall i: Nat {
            if i == 0 {
                by crush([Seq::cons])
            } else if i < Seq::cons(x, s).len() {
                atoms_sorted_strict_bound(s, bound, i - 1);
                by crush([Seq::cons])
            } else {
                by crush
            }
        }
    };
    assert(forall i: Nat, j: Nat {
        i < j && j < Seq::cons(x, s).len() ==> Seq::cons(x, s).index_at(i).0 < Seq::cons(x, s).index_at(j).0
    }) by {
        forall i: Nat, j: Nat {
            if i == 0 {
                if j == 0 { by crush }
                else { by crush([Seq::cons]) }
            } else {
                if j == 0 { by crush }
                else if i < j && j < Seq::cons(x, s).len() {
                    atoms_sorted_strict_lt(s, bound, i - 1, j - 1);
                    by crush([Seq::cons])
                } else {
                    by crush
                }
            }
        }
    };
    by crush([atoms_sorted_strict])
}

/// Congruence rewrite for `forall i { i < s.len() ==> lo < s[i].0 }`.
pub law seq_all_gt_rw(s1: Seq<(u32, u32)>, s2: Seq<(u32, u32)>, lo: u32)
    requires s1 == s2 && (forall i: Nat { i < s1.len() ==> lo < s1.index_at(i).0 })
    ensures forall i: Nat { i < s2.len() ==> lo < s2.index_at(i).0 }
{
    forall i: Nat {
        if i < s2.len() {
            assert(s2.len() == s1.len());
            nat_lt_rw_r(i, s2.len(), s1.len());
            assert(s2.index_at(i) == s1.index_at(i));
            by crush
        } else {
            by crush
        }
    }
}

/// Congruence rewrite for `atoms_sorted_strict`.
pub law atoms_sorted_strict_rw(s1: Seq<(u32, u32)>, s2: Seq<(u32, u32)>, bound: Nat)
    requires s1 == s2 && atoms_sorted_strict(s1, bound)
    ensures atoms_sorted_strict(s2, bound)
{
    assert(s2.len() == s1.len());
    assert(forall i: Nat { i < s2.len() ==> (s2.index_at(i).0 as Nat) < bound }) by {
        forall i: Nat {
            if i < s2.len() {
                nat_lt_rw_r(i, s2.len(), s1.len());
                atoms_sorted_strict_bound(s1, bound, i);
                assert(s2.index_at(i) == s1.index_at(i));
                by crush
            } else { by crush }
        }
    };
    assert(forall i: Nat, j: Nat { i < j && j < s2.len() ==> s2.index_at(i).0 < s2.index_at(j).0 }) by {
        forall i: Nat, j: Nat {
            if i < j && j < s2.len() {
                nat_lt_rw_r(j, s2.len(), s1.len());
                atoms_sorted_strict_lt(s1, bound, i, j);
                assert(s2.index_at(i) == s1.index_at(i) && s2.index_at(j) == s1.index_at(j));
                by crush
            } else { by crush }
        }
    };
    by crush([atoms_sorted_strict])
}

/// Every element of `merge_atom_into(atom, b)` has base strictly greater than `lo` if `atom` and `b` do.
pub law merge_atom_into_all_gt(atom: (u32, u32), b: Seq<(u32, u32)>, lo: u32)
    requires lo < atom.0 && (forall i: Nat { i < b.len() ==> lo < b.index_at(i).0 })
    ensures forall i: Nat { i < merge_atom_into(atom, b).len() ==> lo < merge_atom_into(atom, b).index_at(i).0 }
    decreases b.len()
{
    if b.len() == 0 {
        let s: Seq<(u32, u32)> = Seq::singleton(atom);
        assert(merge_atom_into(atom, b) == s) by crush([merge_atom_into]);
        assert(forall i: Nat { i < s.len() ==> lo < s.index_at(i).0 }) by {
            forall i: Nat {
                if i == 0 { by crush([Seq::singleton, Seq::push]) }
                else { by crush([Seq::singleton, Seq::push]) }
            }
        };
        seq_all_gt_rw(s, merge_atom_into(atom, b), lo);
        by crush
    } else {
        let hd: (u32, u32) = b.index_at(0);
        let tl: Seq<(u32, u32)> = b.subrange(1, b.len());
        assert(forall j: Nat { j < tl.len() ==> lo < tl.index_at(j).0 });
        if atom.0 < hd.0 {
            assert(merge_atom_into(atom, b) == Seq::cons(atom, b)) by crush([merge_atom_into]);
            seq_all_gt_cons(atom, b, lo);
            seq_all_gt_rw(Seq::cons(atom, b), merge_atom_into(atom, b), lo);
            by crush
        } else if atom.0 == hd.0 {
            let mx: u32 = if atom.1 >= hd.1 { atom.1 } else { hd.1 };
            assert(merge_atom_into(atom, b) == Seq::cons((atom.0, mx), tl)) by crush([merge_atom_into]);
            seq_all_gt_cons((atom.0, mx), tl, lo);
            seq_all_gt_rw(Seq::cons((atom.0, mx), tl), merge_atom_into(atom, b), lo);
            by crush
        } else {
            assert(lo < hd.0);
            merge_atom_into_all_gt(atom, tl, lo);
            assert(merge_atom_into(atom, b) == Seq::cons(hd, merge_atom_into(atom, tl))) by crush([merge_atom_into]);
            seq_all_gt_cons(hd, merge_atom_into(atom, tl), lo);
            seq_all_gt_rw(Seq::cons(hd, merge_atom_into(atom, tl)), merge_atom_into(atom, b), lo);
            by crush
        }
    }
}

/// Inversion of `atoms_sorted_strict(Seq::cons(hd, tl), bound)`.
pub law atoms_sorted_strict_cons_inv(hd: (u32, u32), tl: Seq<(u32, u32)>, bound: Nat)
    requires atoms_sorted_strict(Seq::cons(hd, tl), bound)
    ensures (hd.0 as Nat) < bound
        && atoms_sorted_strict(tl, bound)
        && (forall j: Nat { j < tl.len() ==> hd.0 < tl.index_at(j).0 })
{
    let b: Seq<(u32, u32)> = Seq::cons(hd, tl);
    atoms_sorted_strict_bound(b, bound, 0);
    assert(forall i: Nat { i < tl.len() ==> (tl.index_at(i).0 as Nat) < bound }) by {
        forall i: Nat {
            if i < tl.len() {
                atoms_sorted_strict_bound(b, bound, i + 1);
                by crush([Seq::cons])
            } else { by crush }
        }
    };
    assert(forall i: Nat, j: Nat { i < j && j < tl.len() ==> tl.index_at(i).0 < tl.index_at(j).0 }) by {
        forall i: Nat, j: Nat {
            if i < j && j < tl.len() {
                atoms_sorted_strict_lt(b, bound, i + 1, j + 1);
                by crush([Seq::cons])
            } else { by crush }
        }
    };
    assert(forall j: Nat { j < tl.len() ==> hd.0 < tl.index_at(j).0 }) by {
        forall j: Nat {
            if j < tl.len() {
                atoms_sorted_strict_lt(b, bound, 0, j + 1);
                by crush([Seq::cons])
            } else { by crush }
        }
    };
    by crush([atoms_sorted_strict, Seq::cons])
}

/// Strict `<` transitivity on `Nat`.
pub law nat_lt_trans(x: Nat, y: Nat, z: Nat)
    requires x < y && y < z
    ensures x < z
    by crush;

/// Trichotomy helper: from `!(y < x)` and `!(y == x)`, deduces `x < y`.
pub law nat_lt_of_not_lt_not_eq(x: Nat, y: Nat)
    requires !(y < x) && !(y == x)
    ensures x < y
{
    if x < y {
        by crush
    } else {
        assert(x <= y);
        assert(y <= x);
        assert(y == x);
        by crush
    }
}

/// Monotonicity of `all > lo` when decreasing the lower bound `a < b`.
pub law seq_all_gt_trans(s: Seq<(u32, u32)>, a: u32, b: u32)
    requires a < b && (forall i: Nat { i < s.len() ==> b < s.index_at(i).0 })
    ensures forall i: Nat { i < s.len() ==> a < s.index_at(i).0 }
{
    forall i: Nat {
        if i < s.len() {
            assert(b < s.index_at(i).0);
            nat_lt_trans(a as Nat, b as Nat, s.index_at(i).0 as Nat);
            by crush
        } else {
            by crush
        }
    }
}

/// Equality transport for the lower bound of `all > lo`.
pub law seq_all_gt_eq_lo(s: Seq<(u32, u32)>, a: u32, b: u32)
    requires a == b && (forall i: Nat { i < s.len() ==> b < s.index_at(i).0 })
    ensures forall i: Nat { i < s.len() ==> a < s.index_at(i).0 }
{
    forall i: Nat {
        if i < s.len() {
            assert(b < s.index_at(i).0);
            by crush
        } else {
            by crush
        }
    }
}

/// `merge_atom_into` preserves `atoms_sorted_strict`.
pub law merge_atom_into_sorted_strict(atom: (u32, u32), b: Seq<(u32, u32)>, bound: Nat)
    requires (atom.0 as Nat) < bound && atoms_sorted_strict(b, bound)
    ensures atoms_sorted_strict(merge_atom_into(atom, b), bound)
    decreases b.len()
{
    if b.len() == 0 {
        let s: Seq<(u32, u32)> = Seq::singleton(atom);
        assert(merge_atom_into(atom, b) == s) by crush([merge_atom_into]);
        assert(forall i: Nat { i < s.len() ==> (s.index_at(i).0 as Nat) < bound }) by {
            forall i: Nat {
                if i == 0 { by crush([Seq::singleton, Seq::push]) }
                else { by crush([Seq::singleton, Seq::push]) }
            }
        };
        assert(forall i: Nat, j: Nat { i < j && j < s.len() ==> s.index_at(i).0 < s.index_at(j).0 }) by {
            forall i: Nat, j: Nat {
                if j == 0 { by crush([Seq::singleton, Seq::push]) }
                else { by crush([Seq::singleton, Seq::push]) }
            }
        };
        assert(atoms_sorted_strict(s, bound)) by crush([atoms_sorted_strict]);
        atoms_sorted_strict_rw(s, merge_atom_into(atom, b), bound);
        by crush
    } else {
        let hd: (u32, u32) = b.index_at(0);
        let tl: Seq<(u32, u32)> = b.subrange(1, b.len());
        assert(b == Seq::cons(hd, tl)) by crush([Seq::cons, Seq::subrange]);
        atoms_sorted_strict_rw(b, Seq::cons(hd, tl), bound);
        atoms_sorted_strict_cons_inv(hd, tl, bound);
        if atom.0 < hd.0 {
            assert(merge_atom_into(atom, b) == Seq::cons(atom, b)) by crush([merge_atom_into]);
            seq_all_gt_trans(tl, atom.0, hd.0);
            seq_all_gt_cons(hd, tl, atom.0);
            seq_all_gt_rw(Seq::cons(hd, tl), b, atom.0);
            atoms_sorted_strict_cons(atom, b, bound);
            atoms_sorted_strict_rw(Seq::cons(atom, b), merge_atom_into(atom, b), bound);
            by crush
        } else if atom.0 == hd.0 {
            let mx: u32 = if atom.1 >= hd.1 { atom.1 } else { hd.1 };
            assert(merge_atom_into(atom, b) == Seq::cons((atom.0, mx), tl)) by crush([merge_atom_into]);
            seq_all_gt_eq_lo(tl, atom.0, hd.0);
            atoms_sorted_strict_cons((atom.0, mx), tl, bound);
            atoms_sorted_strict_rw(Seq::cons((atom.0, mx), tl), merge_atom_into(atom, b), bound);
            by crush
        } else {
            nat_lt_of_not_lt_not_eq(hd.0 as Nat, atom.0 as Nat);
            merge_atom_into_sorted_strict(atom, tl, bound);
            merge_atom_into_all_gt(atom, tl, hd.0);
            assert(merge_atom_into(atom, b) == Seq::cons(hd, merge_atom_into(atom, tl))) by crush([merge_atom_into]);
            atoms_sorted_strict_cons(hd, merge_atom_into(atom, tl), bound);
            atoms_sorted_strict_rw(Seq::cons(hd, merge_atom_into(atom, tl)), merge_atom_into(atom, b), bound);
            by crush
        }
    }
}

/// `merge_atoms_spec` preserves `atoms_sorted_strict`.
pub law merge_atoms_sorted_strict(a: Seq<(u32, u32)>, b: Seq<(u32, u32)>, bound: Nat)
    requires atoms_sorted_strict(a, bound) && atoms_sorted_strict(b, bound)
    ensures atoms_sorted_strict(merge_atoms_spec(a, b), bound)
    decreases a.len()
{
    if a.len() == 0 {
        assert(merge_atoms_spec(a, b) == b) by crush([merge_atoms_spec]);
        atoms_sorted_strict_rw(b, merge_atoms_spec(a, b), bound);
        by crush
    } else {
        let ha: (u32, u32) = a.index_at(0);
        let ta: Seq<(u32, u32)> = a.subrange(1, a.len());
        assert(a == Seq::cons(ha, ta)) by crush([Seq::cons, Seq::subrange]);
        atoms_sorted_strict_rw(a, Seq::cons(ha, ta), bound);
        atoms_sorted_strict_cons_inv(ha, ta, bound);
        merge_atoms_sorted_strict(ta, b, bound);
        merge_atom_into_sorted_strict(ha, merge_atoms_spec(ta, b), bound);
        assert(merge_atoms_spec(a, b) == merge_atom_into(ha, merge_atoms_spec(ta, b)))
            by crush([merge_atoms_spec]);
        atoms_sorted_strict_rw(merge_atom_into(ha, merge_atoms_spec(ta, b)), merge_atoms_spec(a, b), bound);
        by crush
    }
}

/// Any zero-length atom sequence has `max_offset_spec == 0`.
pub law max_offset_of_len_zero(atoms: Seq<(u32, u32)>)
    requires atoms.len() == 0
    ensures max_offset_spec(atoms) == 0
{
    if atoms.len() == 0 { by crush([max_offset_spec]) } else { by crush }
}

/// `nat_max` is monotone in both arguments.
pub law nat_max_mono(a1: Nat, b1: Nat, a2: Nat, b2: Nat)
    requires a1 <= a2 && b1 <= b2
    ensures nat_max(a1, b1) <= nat_max(a2, b2)
{
    if a1 <= b1 {
        if a2 <= b2 { by crush([nat_max]) } else { by crush([nat_max]) }
    } else {
        if a2 <= b2 { by crush([nat_max]) } else { by crush([nat_max]) }
    }
}

/// `max_offset_spec(atoms)` is always a lower bound on `eval_atoms(atoms, nodes, ls)`.
pub law max_offset_le_eval_atoms(atoms: Seq<(u32, u32)>, nodes: Seq<LevelNode>, ls: Seq<Nat>)
    ensures max_offset_spec(atoms) <= eval_atoms(atoms, nodes, ls)
    decreases atoms.len()
{
    if atoms.len() == 0 {
        by crush([max_offset_spec, eval_atoms])
    } else {
        let hd: (u32, u32) = atoms.index_at(0);
        let tl: Seq<(u32, u32)> = atoms.subrange(1, atoms.len());
        eval_atom_ge_offset(hd, nodes, ls);
        max_offset_le_eval_atoms(tl, nodes, ls);
        nat_max_mono(hd.1 as Nat, max_offset_spec(tl), eval_atom(hd, nodes, ls), eval_atoms(tl, nodes, ls));
        by crush([max_offset_spec, eval_atoms])
    }
}

/// Constant subsumption (`canon_atoms_spec`) preserves `eval_atoms` on strictly sorted atoms.
pub law canon_atoms_sound(
    atoms: Seq<(u32, u32)>,
    bound: Nat,
    nodes: Seq<LevelNode>,
    ls: Seq<Nat>,
)
    requires atoms_sorted_strict(atoms, bound)
    ensures eval_atoms(canon_atoms_spec(atoms), nodes, ls) == eval_atoms(atoms, nodes, ls)
{
    if atoms.len() == 0 {
        by crush([canon_atoms_spec])
    } else {
        let hd: (u32, u32) = atoms.index_at(0);
        let tl: Seq<(u32, u32)> = atoms.subrange(1, atoms.len());
        if atoms.len() > 1 {
            if hd.0 == LVL_ZERO {
                if (hd.1 as Nat) <= max_offset_spec(tl) {
                    assert(canon_atoms_spec(atoms) == tl) by crush([canon_atoms_spec]);
                    assert(eval_atoms(atoms, nodes, ls) == nat_max(eval_atom(hd, nodes, ls), eval_atoms(tl, nodes, ls)))
                        by crush([eval_atoms]);
                    assert(eval_atom(hd, nodes, ls) == (hd.1 as Nat)) by crush([eval_atom]);
                    max_offset_le_eval_atoms(tl, nodes, ls);
                    assert((hd.1 as Nat) <= eval_atoms(tl, nodes, ls));
                    by crush([nat_max])
                } else {
                    by crush([canon_atoms_spec])
                }
            } else {
                by crush([canon_atoms_spec])
            }
        } else {
            by crush([canon_atoms_spec])
        }
    }
}

/// Congruence rewrite for `atoms_sorted_canon`.
pub law atoms_sorted_canon_rw(s1: Seq<(u32, u32)>, s2: Seq<(u32, u32)>, bound: Nat)
    requires s1 == s2 && atoms_sorted_canon(s1, bound)
    ensures atoms_sorted_canon(s2, bound)
{
    assert(s2.len() == s1.len());
    assert(forall i: Nat { i < s2.len() ==> (s2.index_at(i).0 as Nat) < bound }) by {
        forall i: Nat {
            if i < s2.len() {
                nat_lt_rw_r(i, s2.len(), s1.len());
                atoms_sorted_canon_bound(s1, bound, i);
                assert(s2.index_at(i) == s1.index_at(i));
                by crush
            } else { by crush }
        }
    };
    assert(forall i: Nat, j: Nat { i < j && j < s2.len() ==> s2.index_at(i).0 < s2.index_at(j).0 }) by {
        forall i: Nat, j: Nat {
            if i < j && j < s2.len() {
                nat_lt_rw_r(j, s2.len(), s1.len());
                atoms_sorted_canon_lt(s1, bound, i, j);
                assert(s2.index_at(i) == s1.index_at(i) && s2.index_at(j) == s1.index_at(j));
                by crush
            } else { by crush }
        }
    };
    assert(forall i: Nat, j: Nat {
        i < s2.len() && j < s2.len() && s2.index_at(i).0 == LVL_ZERO && s2.index_at(j).0 != LVL_ZERO
            ==> s2.index_at(j).1 < s2.index_at(i).1
    }) by {
        forall i: Nat, j: Nat {
            if i < s2.len() && j < s2.len() {
                nat_lt_rw_r(i, s2.len(), s1.len());
                nat_lt_rw_r(j, s2.len(), s1.len());
                assert(s2.index_at(i) == s1.index_at(i) && s2.index_at(j) == s1.index_at(j));
                assert(s2.index_at(i).0 == s1.index_at(i).0 && s2.index_at(j).0 == s1.index_at(j).0);
                assert(s2.index_at(i).1 == s1.index_at(i).1 && s2.index_at(j).1 == s1.index_at(j).1);
                if s2.index_at(i).0 == LVL_ZERO && s2.index_at(j).0 != LVL_ZERO {
                    assert(s1.index_at(i).0 == LVL_ZERO);
                    if s1.index_at(j).0 == LVL_ZERO {
                        by crush
                    } else {
                        atoms_sorted_canon_const(s1, bound, i, j);
                        by crush
                    }
                } else { by crush }
            } else { by crush }
        }
    };
    by crush([atoms_sorted_canon])
}

/// Upgrades `atoms_sorted_strict` plus constant-atom domination to full `atoms_sorted_canon`.
pub law atoms_sorted_canon_of_strict(atoms: Seq<(u32, u32)>, bound: Nat)
    requires atoms_sorted_strict(atoms, bound)
        && (forall i: Nat, j: Nat {
            i < atoms.len() && j < atoms.len()
                && atoms.index_at(i).0 == LVL_ZERO
                && atoms.index_at(j).0 != LVL_ZERO
                ==> atoms.index_at(j).1 < atoms.index_at(i).1
        })
    ensures atoms_sorted_canon(atoms, bound)
    by crush([atoms_sorted_canon, atoms_sorted_strict]);

/// From `x <= y` and `y < z`, deduces `x < z`.
pub law nat_lt_of_le_lt(x: Nat, y: Nat, z: Nat)
    requires x <= y && y < z
    ensures x < z
    by crush;

/// From `!(a <= b)`, deduces `b < a`.
pub law nat_lt_of_not_le(b: Nat, a: Nat)
    requires !(a <= b)
    ensures b < a
{
    if b < a { by crush } else { by crush }
}

/// Strictly sorted atoms containing no `LVL_ZERO` base are automatically `atoms_sorted_canon`.
pub law atoms_sorted_canon_no_zero(atoms: Seq<(u32, u32)>, bound: Nat)
    requires atoms_sorted_strict(atoms, bound)
        && (forall i: Nat { i < atoms.len() ==> atoms.index_at(i).0 != LVL_ZERO })
    ensures atoms_sorted_canon(atoms, bound)
{
    assert(forall i: Nat, j: Nat {
        i < atoms.len() && j < atoms.len() && atoms.index_at(i).0 == LVL_ZERO && atoms.index_at(j).0 != LVL_ZERO
            ==> atoms.index_at(j).1 < atoms.index_at(i).1
    }) by {
        forall i: Nat, j: Nat {
            if i < atoms.len() {
                assert(atoms.index_at(i).0 != LVL_ZERO);
                by crush
            } else { by crush }
        }
    };
    atoms_sorted_canon_of_strict(atoms, bound);
    by crush
}

/// Pointwise helper for `atoms_sorted_canon_cons_const_gt`.
pub law atoms_sorted_canon_cons_const_gt_at(hd: (u32, u32), tl: Seq<(u32, u32)>, bound: Nat, i: Nat, j: Nat)
    requires atoms_sorted_strict(Seq::cons(hd, tl), bound)
        && hd.0 == LVL_ZERO
        && max_offset_spec(tl) < (hd.1 as Nat)
        && i < Seq::cons(hd, tl).len()
        && j < Seq::cons(hd, tl).len()
        && Seq::cons(hd, tl).index_at(i).0 == LVL_ZERO
        && Seq::cons(hd, tl).index_at(j).0 != LVL_ZERO
    ensures Seq::cons(hd, tl).index_at(j).1 < Seq::cons(hd, tl).index_at(i).1
{
    let atoms: Seq<(u32, u32)> = Seq::cons(hd, tl);
    if i == 0 {
        if j == 0 {
            by crush([Seq::cons])
        } else {
            assert(j - 1 < tl.len()) by crush([Seq::cons]);
            max_offset_upper(tl, j - 1);
            nat_lt_of_le_lt(tl.index_at(j - 1).1 as Nat, max_offset_spec(tl), hd.1 as Nat);
            by crush([Seq::cons])
        }
    } else {
        atoms_sorted_strict_cons_inv(hd, tl, bound);
        assert(i - 1 < tl.len()) by crush([Seq::cons]);
        assert(hd.0 < tl.index_at(i - 1).0);
        assert(tl.index_at(i - 1).0 == hd.0) by crush([Seq::cons]);
        nat_lt_rw_r(hd.0 as Nat, tl.index_at(i - 1).0 as Nat, hd.0 as Nat);
        by crush
    }
}

/// Helper: constant-subsumption conjunct for strict cons where `hd.0 == LVL_ZERO` and `max_offset_spec(tl) < hd.1`.
pub law atoms_sorted_canon_cons_const_gt_prop(hd: (u32, u32), tl: Seq<(u32, u32)>, bound: Nat)
    requires atoms_sorted_strict(Seq::cons(hd, tl), bound)
        && hd.0 == LVL_ZERO
        && max_offset_spec(tl) < (hd.1 as Nat)
    ensures forall i: Nat, j: Nat {
        i < Seq::cons(hd, tl).len() && j < Seq::cons(hd, tl).len()
            && Seq::cons(hd, tl).index_at(i).0 == LVL_ZERO
            && Seq::cons(hd, tl).index_at(j).0 != LVL_ZERO
            ==> Seq::cons(hd, tl).index_at(j).1 < Seq::cons(hd, tl).index_at(i).1
    }
{
    forall i: Nat, j: Nat {
        atoms_sorted_canon_cons_const_gt_at(hd, tl, bound, i, j);
        by crush
    }
}

/// Helper: strict cons where `hd.0 == LVL_ZERO` and `max_offset_spec(tl) < hd.1` is `atoms_sorted_canon`.
pub law atoms_sorted_canon_cons_const_gt(hd: (u32, u32), tl: Seq<(u32, u32)>, bound: Nat)
    requires atoms_sorted_strict(Seq::cons(hd, tl), bound)
        && hd.0 == LVL_ZERO
        && max_offset_spec(tl) < (hd.1 as Nat)
    ensures atoms_sorted_canon(Seq::cons(hd, tl), bound)
{
    atoms_sorted_canon_cons_const_gt_prop(hd, tl, bound);
    atoms_sorted_canon_of_strict(Seq::cons(hd, tl), bound);
    by crush
}

/// Pointwise helper for `atoms_sorted_canon_cons_nz`.
pub law atoms_sorted_canon_cons_nz_at(hd: (u32, u32), tl: Seq<(u32, u32)>, bound: Nat, i: Nat)
    requires atoms_sorted_strict(Seq::cons(hd, tl), bound) && hd.0 != LVL_ZERO && i < Seq::cons(hd, tl).len()
    ensures Seq::cons(hd, tl).index_at(i).0 != LVL_ZERO
{
    if i == 0 {
        by crush([Seq::cons])
    } else {
        atoms_sorted_strict_cons_inv(hd, tl, bound);
        assert(i - 1 < tl.len()) by crush([Seq::cons]);
        assert(hd.0 < tl.index_at(i - 1).0);
        nat_lt_of_le_lt(0, hd.0 as Nat, tl.index_at(i - 1).0 as Nat);
        if Seq::cons(hd, tl).index_at(i).0 == LVL_ZERO {
            assert((tl.index_at(i - 1).0 as Nat) == 0) by crush([Seq::cons]);
            nat_lt_rw_r(0, tl.index_at(i - 1).0 as Nat, 0);
            by crush
        } else {
            by crush
        }
    }
}

/// Helper: strict cons where `hd.0 != LVL_ZERO` has no zero-base atom, hence is `atoms_sorted_canon`.
pub law atoms_sorted_canon_cons_nz(hd: (u32, u32), tl: Seq<(u32, u32)>, bound: Nat)
    requires atoms_sorted_strict(Seq::cons(hd, tl), bound) && hd.0 != LVL_ZERO
    ensures atoms_sorted_canon(Seq::cons(hd, tl), bound)
{
    assert(forall i: Nat { i < Seq::cons(hd, tl).len() ==> Seq::cons(hd, tl).index_at(i).0 != LVL_ZERO }) by {
        forall i: Nat {
            atoms_sorted_canon_cons_nz_at(hd, tl, bound, i);
            by crush
        }
    };
    atoms_sorted_canon_no_zero(Seq::cons(hd, tl), bound);
    by crush
}

/// Pointwise helper for `atoms_sorted_canon_cons_empty`.
pub law atoms_sorted_canon_cons_empty_at(hd: (u32, u32), tl: Seq<(u32, u32)>, bound: Nat, i: Nat, j: Nat)
    requires atoms_sorted_strict(Seq::cons(hd, tl), bound)
        && tl.len() == 0
        && i < Seq::cons(hd, tl).len()
        && j < Seq::cons(hd, tl).len()
        && Seq::cons(hd, tl).index_at(i).0 == LVL_ZERO
        && Seq::cons(hd, tl).index_at(j).0 != LVL_ZERO
    ensures Seq::cons(hd, tl).index_at(j).1 < Seq::cons(hd, tl).index_at(i).1
{
    assert(Seq::cons(hd, tl).len() == 1) by crush([Seq::cons]);
    if i == 0 {
        if j == 0 {
            by crush([Seq::cons])
        } else {
            nat_lt_rw_r(j, Seq::cons(hd, tl).len(), 1);
            by crush
        }
    } else {
        nat_lt_rw_r(i, Seq::cons(hd, tl).len(), 1);
        by crush
    }
}

/// Helper: strict cons with `tl.len() == 0` is `atoms_sorted_canon`.
pub law atoms_sorted_canon_cons_empty(hd: (u32, u32), tl: Seq<(u32, u32)>, bound: Nat)
    requires atoms_sorted_strict(Seq::cons(hd, tl), bound) && tl.len() == 0
    ensures atoms_sorted_canon(Seq::cons(hd, tl), bound)
{
    assert(forall i: Nat, j: Nat {
        i < Seq::cons(hd, tl).len() && j < Seq::cons(hd, tl).len()
            && Seq::cons(hd, tl).index_at(i).0 == LVL_ZERO
            && Seq::cons(hd, tl).index_at(j).0 != LVL_ZERO
            ==> Seq::cons(hd, tl).index_at(j).1 < Seq::cons(hd, tl).index_at(i).1
    }) by {
        forall i: Nat, j: Nat {
            atoms_sorted_canon_cons_empty_at(hd, tl, bound, i, j);
            by crush
        }
    };
    atoms_sorted_canon_of_strict(Seq::cons(hd, tl), bound);
    by crush
}

/// Constant subsumption (`canon_atoms_spec`) upgrades `atoms_sorted_strict` to full `atoms_sorted_canon`.
pub law atoms_sorted_canon_of_strict_canon(atoms: Seq<(u32, u32)>, bound: Nat)
    requires atoms_sorted_strict(atoms, bound)
    ensures atoms_sorted_canon(canon_atoms_spec(atoms), bound)
{
    if atoms.len() == 0 {
        assert(canon_atoms_spec(atoms) == atoms) by crush([canon_atoms_spec]);
        assert(forall i: Nat { i < atoms.len() ==> atoms.index_at(i).0 != LVL_ZERO }) by {
            forall i: Nat { by crush }
        };
        atoms_sorted_canon_no_zero(atoms, bound);
        atoms_sorted_canon_rw(atoms, canon_atoms_spec(atoms), bound);
        by crush
    } else {
        let hd: (u32, u32) = atoms.index_at(0);
        let tl: Seq<(u32, u32)> = atoms.subrange(1, atoms.len());
        assert(atoms == Seq::cons(hd, tl)) by crush([Seq::cons, Seq::subrange]);
        atoms_sorted_strict_rw(atoms, Seq::cons(hd, tl), bound);
        atoms_sorted_strict_cons_inv(hd, tl, bound);
        if atoms.len() > 1 {
            if hd.0 == LVL_ZERO {
                if (hd.1 as Nat) <= max_offset_spec(tl) {
                    assert(canon_atoms_spec(atoms) == tl) by crush([canon_atoms_spec]);
                    assert(forall i: Nat { i < tl.len() ==> tl.index_at(i).0 != LVL_ZERO }) by {
                        forall i: Nat {
                            if i < tl.len() {
                                assert(hd.0 < tl.index_at(i).0);
                                if tl.index_at(i).0 == LVL_ZERO {
                                    assert(tl.index_at(i).0 == hd.0);
                                    nat_lt_rw_r(hd.0 as Nat, tl.index_at(i).0 as Nat, hd.0 as Nat);
                                    by crush
                                } else { by crush }
                            } else { by crush }
                        }
                    };
                    atoms_sorted_canon_no_zero(tl, bound);
                    atoms_sorted_canon_rw(tl, canon_atoms_spec(atoms), bound);
                    by crush
                } else {
                    assert(canon_atoms_spec(atoms) == atoms) by crush([canon_atoms_spec]);
                    assert(Seq::cons(hd, tl) == canon_atoms_spec(atoms));
                    nat_lt_of_not_le(max_offset_spec(tl), hd.1 as Nat);
                    atoms_sorted_canon_cons_const_gt(hd, tl, bound);
                    atoms_sorted_canon_rw(Seq::cons(hd, tl), canon_atoms_spec(atoms), bound);
                    by crush
                }
            } else {
                assert(canon_atoms_spec(atoms) == atoms) by crush([canon_atoms_spec]);
                assert(Seq::cons(hd, tl) == canon_atoms_spec(atoms));
                atoms_sorted_canon_cons_nz(hd, tl, bound);
                atoms_sorted_canon_rw(Seq::cons(hd, tl), canon_atoms_spec(atoms), bound);
                by crush
            }
        } else {
            assert(canon_atoms_spec(atoms) == atoms) by crush([canon_atoms_spec]);
            assert(Seq::cons(hd, tl) == canon_atoms_spec(atoms));
            if tl.len() > 0 {
                assert(atoms.len() > 1) by crush([Seq::cons]);
                by crush
            } else {
                assert(tl.len() == 0);
                atoms_sorted_canon_cons_empty(hd, tl, bound);
                atoms_sorted_canon_rw(Seq::cons(hd, tl), canon_atoms_spec(atoms), bound);
                by crush
            }
        }
    }
}

/// `canon_merge_atoms_spec` preserves `atoms_sorted_canon`.
pub law atoms_sorted_canon_merge_spec(a: Seq<(u32, u32)>, b: Seq<(u32, u32)>, bound: Nat)
    requires atoms_sorted_canon(a, bound) && atoms_sorted_canon(b, bound)
    ensures atoms_sorted_canon(canon_merge_atoms_spec(a, b), bound)
{
    assert(atoms_sorted_strict(a, bound) && atoms_sorted_strict(b, bound))
        by crush([atoms_sorted_canon, atoms_sorted_strict]);
    merge_atoms_sorted_strict(a, b, bound);
    atoms_sorted_canon_of_strict_canon(merge_atoms_spec(a, b), bound);
    by crush([canon_merge_atoms_spec])
}

/// `canon_merge_atoms_spec` computes exact semantic `nat_max`.
pub law canon_merge_atoms_sound(
    a: Seq<(u32, u32)>,
    b: Seq<(u32, u32)>,
    bound: Nat,
    nodes: Seq<LevelNode>,
    ls: Seq<Nat>,
)
    requires atoms_sorted_canon(a, bound) && atoms_sorted_canon(b, bound)
    ensures eval_atoms(canon_merge_atoms_spec(a, b), nodes, ls)
        == nat_max(eval_atoms(a, nodes, ls), eval_atoms(b, nodes, ls))
{
    assert(atoms_sorted_strict(a, bound) && atoms_sorted_strict(b, bound))
        by crush([atoms_sorted_canon, atoms_sorted_strict]);
    merge_atoms_sorted_strict(a, b, bound);
    canon_atoms_sound(merge_atoms_spec(a, b), bound, nodes, ls);
    merge_atoms_sound(a, b, nodes, ls);
    by crush([canon_merge_atoms_spec])
}

/// Instantiates `atoms_covered_by_pair` at a valid index `k`.
pub law atoms_covered_by_pair_at(
    r: Seq<(u32, u32)>,
    a: Seq<(u32, u32)>,
    b: Seq<(u32, u32)>,
    k: Nat,
)
    requires atoms_covered_by_pair(r, a, b) && k < r.len()
    ensures (r.index_at(k).0 == LVL_ZERO && r.index_at(k).1 == 0u32)
        || atom_dominated_by(r.index_at(k), a)
        || atom_dominated_by(r.index_at(k), b)
    by crush([atoms_covered_by_pair]);

/// Pointwise bound: any atom covered by `(a, b)` evaluates to `<= nat_max(eval_atoms(a), eval_atoms(b))`.
pub law atom_covered_le_max(
    atom: (u32, u32),
    a: Seq<(u32, u32)>,
    b: Seq<(u32, u32)>,
    nodes: Seq<LevelNode>,
    ls: Seq<Nat>,
)
    requires (atom.0 == LVL_ZERO && atom.1 == 0u32)
        || atom_dominated_by(atom, a)
        || atom_dominated_by(atom, b)
    ensures eval_atom(atom, nodes, ls) <= nat_max(eval_atoms(a, nodes, ls), eval_atoms(b, nodes, ls))
{
    let m: Nat = nat_max(eval_atoms(a, nodes, ls), eval_atoms(b, nodes, ls));
    assert((atom.0 == LVL_ZERO && atom.1 == 0u32) ==> eval_atom(atom, nodes, ls) <= m) by crush([eval_atom]);
    assert(atom_dominated_by(atom, a) ==> eval_atom(atom, nodes, ls) <= m) by {
        atom_dominated_sound(atom, a, nodes, ls);
        by crush([nat_max])
    };
    assert(atom_dominated_by(atom, b) ==> eval_atom(atom, nodes, ls) <= m) by {
        atom_dominated_sound(atom, b, nodes, ls);
        by crush([nat_max])
    };
    by crush
}

/// Generic semantic merge soundness: any atom sequence `r` dominating `a` and `b` and covered by `(a, b)`
/// evaluates to exact `nat_max(eval_atoms(a), eval_atoms(b))`.
pub law atoms_merge_dom_sound(
    a: Seq<(u32, u32)>,
    b: Seq<(u32, u32)>,
    r: Seq<(u32, u32)>,
    nodes: Seq<LevelNode>,
    ls: Seq<Nat>,
)
    requires atoms_leq_fast_spec(a, r) && atoms_leq_fast_spec(b, r) && atoms_covered_by_pair(r, a, b)
    ensures eval_atoms(r, nodes, ls) == nat_max(eval_atoms(a, nodes, ls), eval_atoms(b, nodes, ls))
{
    atoms_leq_fast_sound(a, r, nodes, ls);
    atoms_leq_fast_sound(b, r, nodes, ls);
    let m: Nat = nat_max(eval_atoms(a, nodes, ls), eval_atoms(b, nodes, ls));
    assert(forall k: Nat { k < r.len() ==> eval_atom(r.index_at(k), nodes, ls) <= m }) by {
        forall k: Nat {
            if k < r.len() {
                atoms_covered_by_pair_at(r, a, b, k);
                atom_covered_le_max(r.index_at(k), a, b, nodes, ls);
                by crush
            } else { by crush }
        }
    };
    eval_atoms_upper_bound(r, m, nodes, ls);
    by crush([nat_max])
}

// ---- LevelArena Constructor Preservation Laws (Zero/init, Param, Succ, Max, IMax) -------------------

/// Extracts structural length and zero-slot facts from `level_arena_wf`.
pub law level_arena_len_pos(arena: LevelArena)
    requires level_arena_wf(arena)
    ensures arena.nodes.view().len() > 0
        && arena.nodes.view().index_at(0) == LevelNode::Zero
        && arena.norm_atoms.view().len() == arena.nodes.view().len()
    by crush([level_arena_wf]);

/// Extracts atom base upper bound at `(id, i)` from `level_arena_wf`.
pub law level_arena_atoms_bound(arena: LevelArena, id: Nat, i: Nat)
    requires level_arena_wf(arena)
        && id < arena.nodes.view().len()
        && i < arena.norm_atoms.view().index_at(id).view().len()
    ensures (arena.norm_atoms.view().index_at(id).view().index_at(i).0 as Nat) < id + 1
    by crush([level_arena_wf]);

/// Extracts strict atom base ordering at `(id, i, j)` from `level_arena_wf`.
pub law level_arena_atoms_lt(arena: LevelArena, id: Nat, i: Nat, j: Nat)
    requires level_arena_wf(arena)
        && id < arena.nodes.view().len()
        && i < j
        && j < arena.norm_atoms.view().index_at(id).view().len()
    ensures arena.norm_atoms.view().index_at(id).view().index_at(i).0
        < arena.norm_atoms.view().index_at(id).view().index_at(j).0
    by crush([level_arena_wf]);

/// Extracts constant-atom domination at `(id, i, j)` from `level_arena_wf`.
pub law level_arena_atoms_const(arena: LevelArena, id: Nat, i: Nat, j: Nat)
    requires level_arena_wf(arena)
        && id < arena.nodes.view().len()
        && i < arena.norm_atoms.view().index_at(id).view().len()
        && j < arena.norm_atoms.view().index_at(id).view().len()
        && arena.norm_atoms.view().index_at(id).view().index_at(i).0 == LVL_ZERO
        && arena.norm_atoms.view().index_at(id).view().index_at(j).0 != LVL_ZERO
    ensures arena.norm_atoms.view().index_at(id).view().index_at(j).1
        < arena.norm_atoms.view().index_at(id).view().index_at(i).1
    by crush([level_arena_wf]);

/// Extracts `atoms_sorted_canon` at index `id` from `level_arena_wf`.
pub law level_arena_atoms_canon(arena: LevelArena, id: Nat)
    requires level_arena_wf(arena) && id < arena.nodes.view().len()
    ensures atoms_sorted_canon(arena.norm_atoms.view().index_at(id).view(), id + 1)
{
    let a: Seq<(u32, u32)> = arena.norm_atoms.view().index_at(id).view();
    assert(forall i: Nat { i < a.len() ==> (a.index_at(i).0 as Nat) < id + 1 }) by {
        forall i: Nat {
            if i < a.len() {
                level_arena_atoms_bound(arena, id, i);
                by crush
            } else { by crush }
        }
    };
    assert(forall i: Nat, j: Nat { i < j && j < a.len() ==> a.index_at(i).0 < a.index_at(j).0 }) by {
        forall i: Nat, j: Nat {
            if i < j && j < a.len() {
                level_arena_atoms_lt(arena, id, i, j);
                by crush
            } else { by crush }
        }
    };
    assert(forall i: Nat, j: Nat {
        i < a.len() && j < a.len() && a.index_at(i).0 == LVL_ZERO && a.index_at(j).0 != LVL_ZERO
            ==> a.index_at(j).1 < a.index_at(i).1
    }) by {
        forall i: Nat, j: Nat {
            if i < a.len() && j < a.len() {
                if a.index_at(i).0 == LVL_ZERO {
                    if a.index_at(j).0 == LVL_ZERO {
                        by crush
                    } else {
                        level_arena_atoms_const(arena, id, i, j);
                        by crush
                    }
                } else { by crush }
            } else { by crush }
        }
    };
    by crush([atoms_sorted_canon])
}

/// Pointwise helper for `level_arena_push_wf`: `atoms_sorted_canon` at index `id`.
pub law level_arena_push_atoms_canon_at(
    arena: LevelArena,
    next: LevelArena,
    node: LevelNode,
    atoms_vec: Vec<(u32, u32)>,
    id: Nat,
)
    requires level_arena_wf(arena)
        && next.nodes.view() == arena.nodes.view().push(node)
        && next.norm_atoms.view() == arena.norm_atoms.view().push(atoms_vec)
        && atoms_sorted_canon(atoms_vec.view(), arena.nodes.view().len() + 1)
        && id < next.nodes.view().len()
    ensures atoms_sorted_canon(next.norm_atoms.view().index_at(id).view(), id + 1)
{
    let n: Nat = arena.nodes.view().len();
    level_arena_len_pos(arena);
    assert(next.nodes.view().len() == n + 1) by crush([Seq::push]);
    nat_lt_rw_r(id, next.nodes.view().len(), n + 1);
    if id < n {
        assert(id < arena.norm_atoms.view().len());
        assert(next.norm_atoms.view().index_at(id) == arena.norm_atoms.view().index_at(id)) by crush([Seq::push]);
        assert(next.norm_atoms.view().index_at(id).view() == arena.norm_atoms.view().index_at(id).view());
        level_arena_atoms_canon(arena, id);
        atoms_sorted_canon_rw(
            arena.norm_atoms.view().index_at(id).view(),
            next.norm_atoms.view().index_at(id).view(),
            id + 1,
        );
        by crush
    } else {
        nat_eq_of_lt_succ_not_lt(id, n);
        assert(next.norm_atoms.view().index_at(n) == atoms_vec) by crush([Seq::push]);
        assert(next.norm_atoms.view().index_at(id) == atoms_vec);
        assert(next.norm_atoms.view().index_at(id).view() == atoms_vec.view());
        atoms_sorted_canon_rw(atoms_vec.view(), next.norm_atoms.view().index_at(id).view(), n + 1);
        assert(id + 1 == n + 1);
        atoms_sorted_canon_weaken(next.norm_atoms.view().index_at(id).view(), n + 1, id + 1);
        by crush
    }
}

/// Pointwise helper for `level_arena_push_wf`: semantic agreement at `(id, ls)`.
pub law level_arena_push_eval_at(
    arena: LevelArena,
    next: LevelArena,
    node: LevelNode,
    atoms_vec: Vec<(u32, u32)>,
    id: Nat,
    ls: Seq<Nat>,
)
    requires level_arena_wf(arena)
        && next.nodes.view() == arena.nodes.view().push(node)
        && next.norm_atoms.view() == arena.norm_atoms.view().push(atoms_vec)
        && eval_atoms(atoms_vec.view(), next.nodes.view(), ls)
            == denote_level(next.nodes.view(), arena.nodes.view().len()).eval(ls)
        && id < next.nodes.view().len()
    ensures eval_atoms(next.norm_atoms.view().index_at(id).view(), next.nodes.view(), ls)
        == denote_level(next.nodes.view(), id).eval(ls)
{
    let n: Nat = arena.nodes.view().len();
    level_arena_len_pos(arena);
    level_arena_nodes_acyclic(arena);
    assert(next.nodes.view().len() == n + 1) by crush([Seq::push]);
    nat_lt_rw_r(id, next.nodes.view().len(), n + 1);
    if id < n {
        assert(id < arena.norm_atoms.view().len());
        assert(next.norm_atoms.view().index_at(id) == arena.norm_atoms.view().index_at(id)) by crush([Seq::push]);
        let old_atoms: Seq<(u32, u32)> = arena.norm_atoms.view().index_at(id).view();
        assert(next.norm_atoms.view().index_at(id).view() == old_atoms);
        level_arena_atoms_canon(arena, id);
        atoms_sorted_canon_weaken(old_atoms, id + 1, n);
        assert(forall i: Nat { i < old_atoms.len() ==> (old_atoms.index_at(i).0 as Nat) < n }) by {
            forall i: Nat {
                atoms_sorted_canon_bound(old_atoms, n, i);
                by crush
            }
        };
        eval_atoms_extend(old_atoms, arena.nodes.view(), node, ls);
        denote_level_extend(arena.nodes.view(), node, id);
        norm_atoms_sound(arena, id, ls);
        by crush
    } else {
        nat_eq_of_lt_succ_not_lt(id, n);
        assert(next.norm_atoms.view().index_at(n) == atoms_vec) by crush([Seq::push]);
        assert(next.norm_atoms.view().index_at(id) == atoms_vec);
        assert(next.norm_atoms.view().index_at(id).view() == atoms_vec.view());
        by crush
    }
}

/// Pointwise helper for `level_arena_push_wf`: constant-atom domination at `(id, i, j)`.
pub law level_arena_push_atoms_const_at(
    arena: LevelArena,
    next: LevelArena,
    node: LevelNode,
    atoms_vec: Vec<(u32, u32)>,
    id: Nat,
    i: Nat,
    j: Nat,
)
    requires ((level_arena_wf(arena)
        && next.nodes.view() == arena.nodes.view().push(node))
        && (next.norm_atoms.view() == arena.norm_atoms.view().push(atoms_vec)
            && atoms_sorted_canon(atoms_vec.view(), arena.nodes.view().len() + 1)))
        && ((id < next.nodes.view().len()
            && i < next.norm_atoms.view().index_at(id).view().len())
            && (j < next.norm_atoms.view().index_at(id).view().len()
                && (next.norm_atoms.view().index_at(id).view().index_at(i).0 == LVL_ZERO
                    && next.norm_atoms.view().index_at(id).view().index_at(j).0 != LVL_ZERO)))
    ensures next.norm_atoms.view().index_at(id).view().index_at(j).1
        < next.norm_atoms.view().index_at(id).view().index_at(i).1
{
    level_arena_push_atoms_canon_at(arena, next, node, atoms_vec, id);
    atoms_sorted_canon_const(next.norm_atoms.view().index_at(id).view(), id + 1, i, j);
    by crush
}

/// Generic arena extension preservation: pushing a well-formed node and canonical semantically-sound
/// atom vector onto a `level_arena_wf` arena preserves `level_arena_wf`.
pub law level_arena_push_wf(
    arena: LevelArena,
    next: LevelArena,
    node: LevelNode,
    atoms_vec: Vec<(u32, u32)>,
)
    requires ((level_arena_wf(arena)
        && next.nodes.view() == arena.nodes.view().push(node))
        && (next.norm_atoms.view() == arena.norm_atoms.view().push(atoms_vec)
            && level_node_acyclic_at(node, arena.nodes.view().len())))
        && (atoms_sorted_canon(atoms_vec.view(), arena.nodes.view().len() + 1)
            && (forall ls: Seq<Nat> {
                eval_atoms(atoms_vec.view(), next.nodes.view(), ls)
                    == denote_level(next.nodes.view(), arena.nodes.view().len()).eval(ls)
            }))
    ensures level_arena_wf(next)
{
    let n: Nat = arena.nodes.view().len();
    level_arena_len_pos(arena);
    level_arena_nodes_acyclic(arena);
    level_nodes_acyclic_push(arena.nodes.view(), node);
    assert(arena.nodes.view().push(node).len() == n + 1) by crush([Seq::push]);
    assert(next.nodes.view().len() == n + 1) by crush;
    assert(next.nodes.view().len() > 0) by crush;
    assert(arena.norm_atoms.view().push(atoms_vec).len() == n + 1) by crush([Seq::push]);
    assert(next.norm_atoms.view().len() == n + 1) by crush;
    assert(next.norm_atoms.view().len() == next.nodes.view().len()) by crush;
    assert(0 < arena.nodes.view().len()) by crush;
    assert(arena.nodes.view().push(node).index_at(0) == arena.nodes.view().index_at(0)) by crush([Seq::push]);
    assert(next.nodes.view().index_at(0) == LevelNode::Zero) by crush;
    assert(forall id: Nat { id < next.nodes.view().len() ==> level_node_acyclic(next.nodes.view(), id) }) by {
        forall id: Nat {
            if id < next.nodes.view().len() {
                by crush([level_node_acyclic])
            } else { by crush }
        }
    };
    assert(forall id: Nat, i: Nat {
        id < next.nodes.view().len()
            && i < next.norm_atoms.view().index_at(id).view().len()
            ==> (next.norm_atoms.view().index_at(id).view().index_at(i).0 as Nat) < id + 1
    }) by {
        forall id: Nat, i: Nat {
            if id < next.nodes.view().len() {
                if i < next.norm_atoms.view().index_at(id).view().len() {
                    level_arena_push_atoms_canon_at(arena, next, node, atoms_vec, id);
                    atoms_sorted_canon_bound(next.norm_atoms.view().index_at(id).view(), id + 1, i);
                    by crush
                } else { by crush }
            } else { by crush }
        }
    };
    assert(forall id: Nat, i: Nat, j: Nat {
        id < next.nodes.view().len()
            && i < j
            && j < next.norm_atoms.view().index_at(id).view().len()
            ==> next.norm_atoms.view().index_at(id).view().index_at(i).0
                < next.norm_atoms.view().index_at(id).view().index_at(j).0
    }) by {
        forall id: Nat, i: Nat, j: Nat {
            if id < next.nodes.view().len() {
                if i < j {
                    if j < next.norm_atoms.view().index_at(id).view().len() {
                        level_arena_push_atoms_canon_at(arena, next, node, atoms_vec, id);
                        atoms_sorted_canon_lt(next.norm_atoms.view().index_at(id).view(), id + 1, i, j);
                        by crush
                    } else { by crush }
                } else { by crush }
            } else { by crush }
        }
    };
    assert(forall id: Nat, i: Nat, j: Nat {
        id < next.nodes.view().len()
            && i < next.norm_atoms.view().index_at(id).view().len()
            && j < next.norm_atoms.view().index_at(id).view().len()
            && next.norm_atoms.view().index_at(id).view().index_at(i).0 == LVL_ZERO
            && next.norm_atoms.view().index_at(id).view().index_at(j).0 != LVL_ZERO
            ==> next.norm_atoms.view().index_at(id).view().index_at(j).1
                < next.norm_atoms.view().index_at(id).view().index_at(i).1
    }) by {
        forall id: Nat, i: Nat, j: Nat {
            assert(id < next.nodes.view().len()
                && i < next.norm_atoms.view().index_at(id).view().len()
                && j < next.norm_atoms.view().index_at(id).view().len()
                && next.norm_atoms.view().index_at(id).view().index_at(i).0 == LVL_ZERO
                && next.norm_atoms.view().index_at(id).view().index_at(j).0 != LVL_ZERO
                ==> next.norm_atoms.view().index_at(id).view().index_at(j).1
                    < next.norm_atoms.view().index_at(id).view().index_at(i).1) by {
                level_arena_push_atoms_const_at(arena, next, node, atoms_vec, id, i, j);
                by crush
            };
            by crush
        }
    };
    assert(forall id: Nat, ls: Seq<Nat> {
        id < next.nodes.view().len() ==>
            eval_atoms(next.norm_atoms.view().index_at(id).view(), next.nodes.view(), ls)
                == denote_level(next.nodes.view(), id).eval(ls)
    }) by {
        forall id: Nat, ls: Seq<Nat> {
            if id < next.nodes.view().len() {
                level_arena_push_eval_at(arena, next, node, atoms_vec, id, ls);
                by crush
            } else { by crush }
        }
    };
    by crush([level_arena_wf])
}

/// Constructor 1 (`Zero` / init): `LevelArena::new()` establishes `level_arena_wf`.
pub law level_arena_new_wf(arena: LevelArena)
    requires arena.nodes.view() == Seq::singleton(LevelNode::Zero)
        && arena.norm_atoms.view().len() == 1
        && arena.norm_atoms.view().index_at(0).view() == Seq::singleton((LVL_ZERO, 0u32))
    ensures level_arena_wf(arena)
{
    assert(Seq::singleton(LevelNode::Zero).len() == 1) by crush([Seq::singleton, Seq::push, Seq::empty]);
    assert(Seq::singleton(LevelNode::Zero).index_at(0) == LevelNode::Zero) by crush([Seq::singleton, Seq::push, Seq::empty]);
    assert(arena.nodes.view().len() == 1) by crush;
    assert(arena.nodes.view().len() > 0) by crush;
    assert(arena.nodes.view().index_at(0) == LevelNode::Zero) by crush;
    assert(arena.norm_atoms.view().len() == arena.nodes.view().len()) by crush;
    assert(level_nodes_acyclic(arena.nodes.view())) by {
        forall id: Nat {
            if id > 0 {
                if id < arena.nodes.view().len() {
                    nat_lt_rw_r(id, arena.nodes.view().len(), 1);
                    by crush
                } else { by crush }
            } else {
                assert(id == 0) by crush;
                assert(level_node_acyclic_at(LevelNode::Zero, 0)) by crush([level_node_acyclic_at]);
                level_node_acyclic_at_rw(LevelNode::Zero, arena.nodes.view().index_at(0), 0);
                by crush
            }
        }
    };
    assert(forall id: Nat { id < arena.nodes.view().len() ==> level_node_acyclic(arena.nodes.view(), id) }) by {
        forall id: Nat {
            if id < arena.nodes.view().len() {
                level_nodes_acyclic_at(arena.nodes.view(), id);
                by crush([level_node_acyclic])
            } else { by crush }
        }
    };
    atoms_sorted_canon_single(LVL_ZERO, 0u32, 1);
    atoms_sorted_canon_rw(Seq::singleton((LVL_ZERO, 0u32)), arena.norm_atoms.view().index_at(0).view(), 1);
    assert(forall id: Nat, i: Nat {
        id < arena.nodes.view().len()
            && i < arena.norm_atoms.view().index_at(id).view().len()
            ==> (arena.norm_atoms.view().index_at(id).view().index_at(i).0 as Nat) < id + 1
    }) by {
        forall id: Nat, i: Nat {
            assert(id < arena.nodes.view().len()
                && i < arena.norm_atoms.view().index_at(id).view().len()
                ==> (arena.norm_atoms.view().index_at(id).view().index_at(i).0 as Nat) < id + 1) by {
                if id > 0 {
                    nat_lt_rw_r(id, arena.nodes.view().len(), 1);
                    by crush
                } else {
                    assert(id == 0) by crush;
                    assert(arena.norm_atoms.view().index_at(id).view() == arena.norm_atoms.view().index_at(0).view()) by crush;
                    atoms_sorted_canon_rw(
                        arena.norm_atoms.view().index_at(0).view(),
                        arena.norm_atoms.view().index_at(id).view(),
                        1,
                    );
                    atoms_sorted_canon_bound(arena.norm_atoms.view().index_at(id).view(), 1, i);
                    by crush
                }
            };
            by crush
        }
    };
    assert(forall id: Nat, i: Nat, j: Nat {
        id < arena.nodes.view().len()
            && i < j
            && j < arena.norm_atoms.view().index_at(id).view().len()
            ==> arena.norm_atoms.view().index_at(id).view().index_at(i).0
                < arena.norm_atoms.view().index_at(id).view().index_at(j).0
    }) by {
        forall id: Nat, i: Nat, j: Nat {
            assert(id < arena.nodes.view().len()
                && i < j
                && j < arena.norm_atoms.view().index_at(id).view().len()
                ==> arena.norm_atoms.view().index_at(id).view().index_at(i).0
                    < arena.norm_atoms.view().index_at(id).view().index_at(j).0) by {
                if id > 0 {
                    nat_lt_rw_r(id, arena.nodes.view().len(), 1);
                    by crush
                } else {
                    assert(id == 0) by crush;
                    assert(arena.norm_atoms.view().index_at(id).view() == arena.norm_atoms.view().index_at(0).view()) by crush;
                    atoms_sorted_canon_rw(
                        arena.norm_atoms.view().index_at(0).view(),
                        arena.norm_atoms.view().index_at(id).view(),
                        1,
                    );
                    atoms_sorted_canon_lt(arena.norm_atoms.view().index_at(id).view(), 1, i, j);
                    by crush
                }
            };
            by crush
        }
    };
    assert(forall id: Nat, i: Nat, j: Nat {
        id < arena.nodes.view().len()
            && i < arena.norm_atoms.view().index_at(id).view().len()
            && j < arena.norm_atoms.view().index_at(id).view().len()
            && arena.norm_atoms.view().index_at(id).view().index_at(i).0 == LVL_ZERO
            && arena.norm_atoms.view().index_at(id).view().index_at(j).0 != LVL_ZERO
            ==> arena.norm_atoms.view().index_at(id).view().index_at(j).1
                < arena.norm_atoms.view().index_at(id).view().index_at(i).1
    }) by {
        forall id: Nat, i: Nat, j: Nat {
            assert(id < arena.nodes.view().len()
                && i < arena.norm_atoms.view().index_at(id).view().len()
                && j < arena.norm_atoms.view().index_at(id).view().len()
                && arena.norm_atoms.view().index_at(id).view().index_at(i).0 == LVL_ZERO
                && arena.norm_atoms.view().index_at(id).view().index_at(j).0 != LVL_ZERO
                ==> arena.norm_atoms.view().index_at(id).view().index_at(j).1
                    < arena.norm_atoms.view().index_at(id).view().index_at(i).1) by {
                if id > 0 {
                    nat_lt_rw_r(id, arena.nodes.view().len(), 1);
                    by crush
                } else {
                    assert(id == 0) by crush;
                    assert(arena.norm_atoms.view().index_at(id).view() == arena.norm_atoms.view().index_at(0).view()) by crush;
                    atoms_sorted_canon_rw(
                        arena.norm_atoms.view().index_at(0).view(),
                        arena.norm_atoms.view().index_at(id).view(),
                        1,
                    );
                    atoms_sorted_canon_const(arena.norm_atoms.view().index_at(id).view(), 1, i, j);
                    by crush
                }
            };
            by crush
        }
    };
    assert(forall id: Nat, ls: Seq<Nat> {
        id < arena.nodes.view().len() ==>
            eval_atoms(arena.norm_atoms.view().index_at(id).view(), arena.nodes.view(), ls)
                == denote_level(arena.nodes.view(), id).eval(ls)
    }) by {
        forall id: Nat, ls: Seq<Nat> {
            assert(id < arena.nodes.view().len() ==>
                eval_atoms(arena.norm_atoms.view().index_at(id).view(), arena.nodes.view(), ls)
                    == denote_level(arena.nodes.view(), id).eval(ls)) by {
                if id > 0 {
                    nat_lt_rw_r(id, arena.nodes.view().len(), 1);
                    by crush
                } else {
                    assert(id == 0) by crush;
                    eval_atoms_single((LVL_ZERO, 0u32), arena.nodes.view(), ls);
                    denote_level_zero(arena.nodes.view(), 0);
                    by crush([eval_atom, VLevel::eval])
                }
            };
            by crush
        }
    };
    by crush([level_arena_wf])
}

/// `LVL_ZERO` in any `level_arena_wf` arena denotes `VLevel::zero` and evaluates its atoms to `0`.
pub law level_arena_mk_zero_sound(arena: LevelArena)
    requires level_arena_wf(arena)
    ensures denote_level(arena.nodes.view(), LVL_ZERO as Nat) == VLevel::zero
        && (forall ls: Seq<Nat> {
            eval_atoms(arena.norm_atoms.view().index_at(LVL_ZERO as Nat).view(), arena.nodes.view(), ls) == 0
        })
{
    level_arena_len_pos(arena);
    level_arena_nodes_acyclic(arena);
    denote_level_zero(arena.nodes.view(), LVL_ZERO as Nat);
    assert(forall ls: Seq<Nat> {
        eval_atoms(arena.norm_atoms.view().index_at(LVL_ZERO as Nat).view(), arena.nodes.view(), ls) == 0
    }) by {
        forall ls: Seq<Nat> {
            norm_atoms_sound(arena, LVL_ZERO as Nat, ls);
            by crush([VLevel::eval])
        }
    };
    by crush
}

/// Constructor 2 (`Param`): pushing `LevelNode::Param(nid)` with `[(new_id, 0)]` preserves `level_arena_wf`.
pub law level_arena_push_param_wf(
    arena: LevelArena,
    next: LevelArena,
    nid: u32,
    new_id: u32,
    atoms_vec: Vec<(u32, u32)>,
)
    requires level_arena_wf(arena)
        && (new_id as Nat) == arena.nodes.view().len()
        && next.nodes.view() == arena.nodes.view().push(LevelNode::Param(nid))
        && next.norm_atoms.view() == arena.norm_atoms.view().push(atoms_vec)
        && atoms_vec.view() == Seq::singleton((new_id, 0u32))
    ensures level_arena_wf(next)
        && (forall ls: Seq<Nat> {
            eval_atoms(atoms_vec.view(), next.nodes.view(), ls)
                == denote_level(next.nodes.view(), new_id as Nat).eval(ls)
                && denote_level(next.nodes.view(), new_id as Nat).eval(ls)
                    == VLevel::param(nid as Nat).eval(ls)
        })
{
    let n: Nat = arena.nodes.view().len();
    let pnodes: Seq<LevelNode> = arena.nodes.view().push(LevelNode::Param(nid));
    level_arena_len_pos(arena);
    level_arena_nodes_acyclic(arena);
    assert(pnodes.len() == n + 1 && pnodes.index_at(n) == LevelNode::Param(nid))
        by crush([Seq::push]);
    assert(next.nodes.view().len() == n + 1 && next.nodes.view().index_at(n) == LevelNode::Param(nid))
        by crush;
    assert(level_node_acyclic_at(LevelNode::Param(nid), n)) by crush([level_node_acyclic_at]);
    level_nodes_acyclic_push(arena.nodes.view(), LevelNode::Param(nid));
    assert((new_id as Nat) < n + 1) by crush;
    atoms_sorted_canon_single(new_id, 0u32, n + 1);
    atoms_sorted_canon_rw(Seq::singleton((new_id, 0u32)), atoms_vec.view(), n + 1);
    denote_level_param(pnodes, n, nid);
    assert(denote_level(next.nodes.view(), n) == VLevel::param(nid as Nat)) by crush;
    assert(denote_level(next.nodes.view(), new_id as Nat) == VLevel::param(nid as Nat)) by crush;
    assert(forall ls: Seq<Nat> {
        eval_atoms(atoms_vec.view(), next.nodes.view(), ls)
            == denote_level(next.nodes.view(), n).eval(ls)
    }) by {
        forall ls: Seq<Nat> {
            eval_atoms_single((new_id, 0u32), next.nodes.view(), ls);
            if new_id == LVL_ZERO {
                by crush
            } else {
                by crush([eval_atom])
            }
        }
    };
    level_arena_push_wf(arena, next, LevelNode::Param(nid), atoms_vec);
    assert(forall ls: Seq<Nat> {
        eval_atoms(atoms_vec.view(), next.nodes.view(), ls)
            == denote_level(next.nodes.view(), new_id as Nat).eval(ls)
            && denote_level(next.nodes.view(), new_id as Nat).eval(ls)
                == VLevel::param(nid as Nat).eval(ls)
    }) by {
        forall ls: Seq<Nat> { by crush }
    };
    by crush
}

/// Constructor 3 (`Succ`): pushing `LevelNode::Succ(a)` with `bump_atoms_spec(norm_atoms[a])` preserves `level_arena_wf`.
pub law level_arena_push_succ_wf(
    arena: LevelArena,
    next: LevelArena,
    a: u32,
    atoms_vec: Vec<(u32, u32)>,
)
    requires level_arena_wf(arena)
        && (a as Nat) < arena.nodes.view().len()
        && arena.norm_atoms.view().index_at(a as Nat).view().len() > 0
        && next.nodes.view() == arena.nodes.view().push(LevelNode::Succ(a))
        && next.norm_atoms.view() == arena.norm_atoms.view().push(atoms_vec)
        && atoms_vec.view() == bump_atoms_spec(arena.norm_atoms.view().index_at(a as Nat).view())
        && max_offset_spec(arena.norm_atoms.view().index_at(a as Nat).view()) < (u32::MAX as Nat)
    ensures level_arena_wf(next)
        && (forall ls: Seq<Nat> {
            eval_atoms(atoms_vec.view(), next.nodes.view(), ls)
                == denote_level(next.nodes.view(), arena.nodes.view().len()).eval(ls)
                && denote_level(next.nodes.view(), arena.nodes.view().len()).eval(ls)
                    == denote_level(arena.nodes.view(), a as Nat).eval(ls) + 1
        })
{
    let n: Nat = arena.nodes.view().len();
    let pnodes: Seq<LevelNode> = arena.nodes.view().push(LevelNode::Succ(a));
    let a_atoms: Seq<(u32, u32)> = arena.norm_atoms.view().index_at(a as Nat).view();
    level_arena_len_pos(arena);
    level_arena_nodes_acyclic(arena);
    assert(pnodes.len() == n + 1 && pnodes.index_at(n) == LevelNode::Succ(a))
        by crush([Seq::push]);
    assert(next.nodes.view().len() == n + 1 && next.nodes.view().index_at(n) == LevelNode::Succ(a))
        by crush;
    assert(level_node_acyclic_at(LevelNode::Succ(a), n)) by crush([level_node_acyclic_at]);
    level_nodes_acyclic_push(arena.nodes.view(), LevelNode::Succ(a));
    level_arena_atoms_canon(arena, a as Nat);
    atoms_sorted_canon_weaken(a_atoms, (a as Nat) + 1, n);
    atoms_sorted_canon_bump(a_atoms, n);
    atoms_sorted_canon_rw(bump_atoms_spec(a_atoms), atoms_vec.view(), n);
    atoms_sorted_canon_weaken(atoms_vec.view(), n, n + 1);
    denote_level_extend(arena.nodes.view(), LevelNode::Succ(a), a as Nat);
    denote_level_succ(pnodes, n, a);
    assert(denote_level(next.nodes.view(), n) == VLevel::succ(denote_level(arena.nodes.view(), a as Nat))) by crush;
    assert(forall ls: Seq<Nat> {
        eval_atoms(atoms_vec.view(), next.nodes.view(), ls)
            == denote_level(next.nodes.view(), n).eval(ls)
    }) by {
        forall ls: Seq<Nat> {
            assert(forall i: Nat { i < atoms_vec.view().len() ==> (atoms_vec.view().index_at(i).0 as Nat) < n }) by {
                forall i: Nat {
                    if i < atoms_vec.view().len() {
                        atoms_sorted_canon_bound(atoms_vec.view(), n, i);
                        by crush
                    } else { by crush }
                }
            };
            eval_atoms_extend(atoms_vec.view(), arena.nodes.view(), LevelNode::Succ(a), ls);
            eval_atoms_bump_nonempty(a_atoms, arena.nodes.view(), ls);
            norm_atoms_sound(arena, a as Nat, ls);
            assert(eval_atoms(atoms_vec.view(), next.nodes.view(), ls)
                == eval_atoms(atoms_vec.view(), arena.nodes.view(), ls)) by crush;
            assert(eval_atoms(atoms_vec.view(), arena.nodes.view(), ls)
                == eval_atoms(bump_atoms_spec(a_atoms), arena.nodes.view(), ls)) by crush;
            assert(eval_atoms(atoms_vec.view(), next.nodes.view(), ls)
                == denote_level(arena.nodes.view(), a as Nat).eval(ls) + 1) by crush;
            assert(denote_level(next.nodes.view(), n).eval(ls)
                == VLevel::succ(denote_level(arena.nodes.view(), a as Nat)).eval(ls)) by crush;
            assert(VLevel::succ(denote_level(arena.nodes.view(), a as Nat)).eval(ls)
                == denote_level(arena.nodes.view(), a as Nat).eval(ls) + 1) by crush([VLevel::eval]);
            by crush
        }
    };
    level_arena_push_wf(arena, next, LevelNode::Succ(a), atoms_vec);
    assert(forall ls: Seq<Nat> {
        eval_atoms(atoms_vec.view(), next.nodes.view(), ls)
            == denote_level(next.nodes.view(), n).eval(ls)
            && denote_level(next.nodes.view(), n).eval(ls)
                == denote_level(arena.nodes.view(), a as Nat).eval(ls) + 1
    }) by {
        forall ls: Seq<Nat> {
            assert(denote_level(next.nodes.view(), n).eval(ls)
                == VLevel::succ(denote_level(arena.nodes.view(), a as Nat)).eval(ls)) by crush;
            assert(VLevel::succ(denote_level(arena.nodes.view(), a as Nat)).eval(ls)
                == denote_level(arena.nodes.view(), a as Nat).eval(ls) + 1) by crush([VLevel::eval]);
            by crush
        }
    };
    by crush
}

/// Constructor 4 (`Max`): pushing `LevelNode::Max(a, b)` with canonical merged atoms preserves `level_arena_wf`.
pub law level_arena_push_max_wf(
    arena: LevelArena,
    next: LevelArena,
    a: u32,
    b: u32,
    atoms_vec: Vec<(u32, u32)>,
)
    requires ((level_arena_wf(arena)
        && (a as Nat) < arena.nodes.view().len())
        && ((b as Nat) < arena.nodes.view().len()
            && next.nodes.view() == arena.nodes.view().push(LevelNode::Max(a, b))))
        && ((next.norm_atoms.view() == arena.norm_atoms.view().push(atoms_vec)
            && atoms_sorted_canon(atoms_vec.view(), arena.nodes.view().len()))
            && (forall ls: Seq<Nat> {
                eval_atoms(atoms_vec.view(), arena.nodes.view(), ls)
                    == nat_max(
                        eval_atoms(arena.norm_atoms.view().index_at(a as Nat).view(), arena.nodes.view(), ls),
                        eval_atoms(arena.norm_atoms.view().index_at(b as Nat).view(), arena.nodes.view(), ls),
                    )
            }))
    ensures level_arena_wf(next)
        && (forall ls: Seq<Nat> {
            eval_atoms(atoms_vec.view(), next.nodes.view(), ls)
                == denote_level(next.nodes.view(), arena.nodes.view().len()).eval(ls)
                && denote_level(next.nodes.view(), arena.nodes.view().len()).eval(ls)
                    == VLevel::max(
                        denote_level(arena.nodes.view(), a as Nat),
                        denote_level(arena.nodes.view(), b as Nat),
                    ).eval(ls)
        })
{
    let n: Nat = arena.nodes.view().len();
    let pnodes: Seq<LevelNode> = arena.nodes.view().push(LevelNode::Max(a, b));
    level_arena_len_pos(arena);
    level_arena_nodes_acyclic(arena);
    assert(pnodes.len() == n + 1 && pnodes.index_at(n) == LevelNode::Max(a, b))
        by crush([Seq::push]);
    assert(next.nodes.view().len() == n + 1 && next.nodes.view().index_at(n) == LevelNode::Max(a, b))
        by crush;
    assert(level_node_acyclic_at(LevelNode::Max(a, b), n)) by crush([level_node_acyclic_at]);
    level_nodes_acyclic_push(arena.nodes.view(), LevelNode::Max(a, b));
    atoms_sorted_canon_weaken(atoms_vec.view(), n, n + 1);
    denote_level_extend(arena.nodes.view(), LevelNode::Max(a, b), a as Nat);
    denote_level_extend(arena.nodes.view(), LevelNode::Max(a, b), b as Nat);
    denote_level_max(pnodes, n, a, b);
    assert(denote_level(next.nodes.view(), n)
        == VLevel::max(denote_level(arena.nodes.view(), a as Nat), denote_level(arena.nodes.view(), b as Nat)))
        by crush;
    assert(forall ls: Seq<Nat> {
        eval_atoms(atoms_vec.view(), next.nodes.view(), ls)
            == denote_level(next.nodes.view(), n).eval(ls)
    }) by {
        forall ls: Seq<Nat> {
            assert(forall i: Nat { i < atoms_vec.view().len() ==> (atoms_vec.view().index_at(i).0 as Nat) < n }) by {
                forall i: Nat {
                    if i < atoms_vec.view().len() {
                        atoms_sorted_canon_bound(atoms_vec.view(), n, i);
                        by crush
                    } else { by crush }
                }
            };
            eval_atoms_extend(atoms_vec.view(), arena.nodes.view(), LevelNode::Max(a, b), ls);
            norm_atoms_sound(arena, a as Nat, ls);
            norm_atoms_sound(arena, b as Nat, ls);
            assert(eval_atoms(atoms_vec.view(), next.nodes.view(), ls)
                == eval_atoms(atoms_vec.view(), arena.nodes.view(), ls)) by crush;
            assert(eval_atoms(atoms_vec.view(), next.nodes.view(), ls)
                == nat_max(
                    denote_level(arena.nodes.view(), a as Nat).eval(ls),
                    denote_level(arena.nodes.view(), b as Nat).eval(ls),
                )) by crush;
            assert(denote_level(next.nodes.view(), n).eval(ls)
                == VLevel::max(
                    denote_level(arena.nodes.view(), a as Nat),
                    denote_level(arena.nodes.view(), b as Nat),
                ).eval(ls)) by crush;
            assert(VLevel::max(
                denote_level(arena.nodes.view(), a as Nat),
                denote_level(arena.nodes.view(), b as Nat),
            ).eval(ls)
                == nat_max(
                    denote_level(arena.nodes.view(), a as Nat).eval(ls),
                    denote_level(arena.nodes.view(), b as Nat).eval(ls),
                )) by crush([VLevel::eval]);
            by crush
        }
    };
    level_arena_push_wf(arena, next, LevelNode::Max(a, b), atoms_vec);
    assert(forall ls: Seq<Nat> {
        eval_atoms(atoms_vec.view(), next.nodes.view(), ls)
            == denote_level(next.nodes.view(), n).eval(ls)
            && denote_level(next.nodes.view(), n).eval(ls)
                == VLevel::max(
                    denote_level(arena.nodes.view(), a as Nat),
                    denote_level(arena.nodes.view(), b as Nat),
                ).eval(ls)
    }) by {
        forall ls: Seq<Nat> { by crush }
    };
    by crush
}

/// Corollary of `level_arena_push_max_wf` specialized to `canon_merge_atoms_spec`.
pub law level_arena_push_max_canon_wf(
    arena: LevelArena,
    next: LevelArena,
    a: u32,
    b: u32,
    atoms_vec: Vec<(u32, u32)>,
)
    requires level_arena_wf(arena)
        && (a as Nat) < arena.nodes.view().len()
        && (b as Nat) < arena.nodes.view().len()
        && next.nodes.view() == arena.nodes.view().push(LevelNode::Max(a, b))
        && next.norm_atoms.view() == arena.norm_atoms.view().push(atoms_vec)
        && atoms_vec.view() == canon_merge_atoms_spec(
            arena.norm_atoms.view().index_at(a as Nat).view(),
            arena.norm_atoms.view().index_at(b as Nat).view(),
        )
    ensures level_arena_wf(next)
{
    let n: Nat = arena.nodes.view().len();
    let aa: Seq<(u32, u32)> = arena.norm_atoms.view().index_at(a as Nat).view();
    let ba: Seq<(u32, u32)> = arena.norm_atoms.view().index_at(b as Nat).view();
    level_arena_atoms_canon(arena, a as Nat);
    level_arena_atoms_canon(arena, b as Nat);
    atoms_sorted_canon_weaken(aa, (a as Nat) + 1, n);
    atoms_sorted_canon_weaken(ba, (b as Nat) + 1, n);
    atoms_sorted_canon_merge_spec(aa, ba, n);
    atoms_sorted_canon_rw(canon_merge_atoms_spec(aa, ba), atoms_vec.view(), n);
    assert(forall ls: Seq<Nat> {
        eval_atoms(atoms_vec.view(), arena.nodes.view(), ls)
            == nat_max(eval_atoms(aa, arena.nodes.view(), ls), eval_atoms(ba, arena.nodes.view(), ls))
    }) by {
        forall ls: Seq<Nat> {
            canon_merge_atoms_sound(aa, ba, n, arena.nodes.view(), ls);
            by crush
        }
    };
    level_arena_push_max_wf(arena, next, a, b, atoms_vec);
    by crush
}

/// Constructor 5a (`IMax`, zero RHS branch): `is_zero(b)` -> `[(0, 0)]` preserves `level_arena_wf`.
pub law level_arena_push_imax_zero_rhs_wf(
    arena: LevelArena,
    next: LevelArena,
    a: u32,
    b: u32,
    atoms_vec: Vec<(u32, u32)>,
)
    requires ((level_arena_wf(arena)
        && (a as Nat) < arena.nodes.view().len())
        && ((b as Nat) < arena.nodes.view().len()
            && arena_is_zero_spec(arena, b)))
        && ((next.nodes.view() == arena.nodes.view().push(LevelNode::IMax(a, b))
            && next.norm_atoms.view() == arena.norm_atoms.view().push(atoms_vec))
            && atoms_vec.view() == Seq::singleton((LVL_ZERO, 0u32)))
    ensures level_arena_wf(next)
{
    let n: Nat = arena.nodes.view().len();
    let pnodes: Seq<LevelNode> = arena.nodes.view().push(LevelNode::IMax(a, b));
    level_arena_len_pos(arena);
    level_arena_nodes_acyclic(arena);
    assert(pnodes.len() == n + 1 && pnodes.index_at(n) == LevelNode::IMax(a, b))
        by crush([Seq::push]);
    assert(next.nodes.view().len() == n + 1 && next.nodes.view().index_at(n) == LevelNode::IMax(a, b))
        by crush;
    assert(level_node_acyclic_at(LevelNode::IMax(a, b), n)) by crush([level_node_acyclic_at]);
    level_nodes_acyclic_push(arena.nodes.view(), LevelNode::IMax(a, b));
    atoms_sorted_canon_single(LVL_ZERO, 0u32, n + 1);
    atoms_sorted_canon_rw(Seq::singleton((LVL_ZERO, 0u32)), atoms_vec.view(), n + 1);
    denote_level_extend(arena.nodes.view(), LevelNode::IMax(a, b), a as Nat);
    denote_level_extend(arena.nodes.view(), LevelNode::IMax(a, b), b as Nat);
    denote_level_imax(pnodes, n, a, b);
    assert(denote_level(next.nodes.view(), n)
        == VLevel::imax(denote_level(arena.nodes.view(), a as Nat), denote_level(arena.nodes.view(), b as Nat)))
        by crush;
    assert(forall ls: Seq<Nat> {
        eval_atoms(atoms_vec.view(), next.nodes.view(), ls)
            == denote_level(next.nodes.view(), n).eval(ls)
    }) by {
        forall ls: Seq<Nat> {
            eval_atoms_single((LVL_ZERO, 0u32), next.nodes.view(), ls);
            assert(eval_atoms(atoms_vec.view(), next.nodes.view(), ls) == 0) by crush([eval_atom]);
            arena_is_zero_sound(arena, b, ls);
            assert(denote_level(next.nodes.view(), n).eval(ls)
                == VLevel::imax(
                    denote_level(arena.nodes.view(), a as Nat),
                    denote_level(arena.nodes.view(), b as Nat),
                ).eval(ls)) by crush;
            assert(VLevel::imax(
                denote_level(arena.nodes.view(), a as Nat),
                denote_level(arena.nodes.view(), b as Nat),
            ).eval(ls)
                == nat_imax(
                    denote_level(arena.nodes.view(), a as Nat).eval(ls),
                    denote_level(arena.nodes.view(), b as Nat).eval(ls),
                )) by crush([VLevel::eval]);
            assert(nat_imax(
                denote_level(arena.nodes.view(), a as Nat).eval(ls),
                denote_level(arena.nodes.view(), b as Nat).eval(ls),
            ) == 0) by crush([nat_imax]);
            by crush
        }
    };
    level_arena_push_wf(arena, next, LevelNode::IMax(a, b), atoms_vec);
    by crush
}

/// Constructor 5b (`IMax`, nonzero RHS branch): `is_nonzero(b)` -> merged atoms preserves `level_arena_wf`.
pub law level_arena_push_imax_nonzero_rhs_wf(
    arena: LevelArena,
    next: LevelArena,
    a: u32,
    b: u32,
    atoms_vec: Vec<(u32, u32)>,
)
    requires ((level_arena_wf(arena)
        && (a as Nat) < arena.nodes.view().len())
        && ((b as Nat) < arena.nodes.view().len()
            && arena_is_nonzero_spec(arena, b)))
        && ((next.nodes.view() == arena.nodes.view().push(LevelNode::IMax(a, b))
            && next.norm_atoms.view() == arena.norm_atoms.view().push(atoms_vec))
            && (atoms_sorted_canon(atoms_vec.view(), arena.nodes.view().len())
                && (forall ls: Seq<Nat> {
                    eval_atoms(atoms_vec.view(), arena.nodes.view(), ls)
                        == nat_max(
                            eval_atoms(arena.norm_atoms.view().index_at(a as Nat).view(), arena.nodes.view(), ls),
                            eval_atoms(arena.norm_atoms.view().index_at(b as Nat).view(), arena.nodes.view(), ls),
                        )
                })))
    ensures level_arena_wf(next)
{
    let n: Nat = arena.nodes.view().len();
    let pnodes: Seq<LevelNode> = arena.nodes.view().push(LevelNode::IMax(a, b));
    let da: VLevel = denote_level(arena.nodes.view(), a as Nat);
    let db: VLevel = denote_level(arena.nodes.view(), b as Nat);
    level_arena_len_pos(arena);
    level_arena_nodes_acyclic(arena);
    assert(pnodes.len() == n + 1 && pnodes.index_at(n) == LevelNode::IMax(a, b))
        by crush([Seq::push]);
    assert(next.nodes.view().len() == n + 1 && next.nodes.view().index_at(n) == LevelNode::IMax(a, b))
        by crush;
    assert(level_node_acyclic_at(LevelNode::IMax(a, b), n)) by crush([level_node_acyclic_at]);
    level_nodes_acyclic_push(arena.nodes.view(), LevelNode::IMax(a, b));
    atoms_sorted_canon_weaken(atoms_vec.view(), n, n + 1);
    denote_level_extend(arena.nodes.view(), LevelNode::IMax(a, b), a as Nat);
    denote_level_extend(arena.nodes.view(), LevelNode::IMax(a, b), b as Nat);
    denote_level_imax(pnodes, n, a, b);
    assert(denote_level(next.nodes.view(), n) == VLevel::imax(da, db)) by crush;
    assert(forall ls: Seq<Nat> {
        eval_atoms(atoms_vec.view(), next.nodes.view(), ls)
            == denote_level(next.nodes.view(), n).eval(ls)
    }) by {
        forall ls: Seq<Nat> {
            assert(forall i: Nat { i < atoms_vec.view().len() ==> (atoms_vec.view().index_at(i).0 as Nat) < n }) by {
                forall i: Nat {
                    if i < atoms_vec.view().len() {
                        atoms_sorted_canon_bound(atoms_vec.view(), n, i);
                        by crush
                    } else { by crush }
                }
            };
            eval_atoms_extend(atoms_vec.view(), arena.nodes.view(), LevelNode::IMax(a, b), ls);
            norm_atoms_sound(arena, a as Nat, ls);
            norm_atoms_sound(arena, b as Nat, ls);
            arena_is_nonzero_sound(arena, b, ls);
            assert(eval_atoms(atoms_vec.view(), next.nodes.view(), ls)
                == eval_atoms(atoms_vec.view(), arena.nodes.view(), ls)) by crush;
            assert(eval_atoms(atoms_vec.view(), next.nodes.view(), ls)
                == nat_max(da.eval(ls), db.eval(ls))) by crush;
            assert(denote_level(next.nodes.view(), n).eval(ls) == VLevel::imax(da, db).eval(ls)) by crush;
            assert(VLevel::imax(da, db).eval(ls) == nat_imax(da.eval(ls), db.eval(ls))) by crush([VLevel::eval]);
            assert(nat_imax(da.eval(ls), db.eval(ls)) == nat_max(da.eval(ls), db.eval(ls))) by crush([nat_imax]);
            by crush
        }
    };
    level_arena_push_wf(arena, next, LevelNode::IMax(a, b), atoms_vec);
    by crush
}

/// Left identity for `nat_imax`: `nat_imax(0, b) == b`.
pub law nat_imax_zero_l(b: Nat)
    ensures nat_imax(0, b) == b
    by crush([nat_imax, nat_max]);

/// Idempotence for `nat_imax`: `nat_imax(b, b) == b`.
pub law nat_imax_self(b: Nat)
    ensures nat_imax(b, b) == b
    by crush([nat_imax, nat_max]);

/// Constructor 5c1 (`IMax`, zero LHS branch): `is_zero(a)` -> `norm_atoms[b]` preserves `level_arena_wf`.
pub law level_arena_push_imax_zero_lhs_wf(
    arena: LevelArena,
    next: LevelArena,
    a: u32,
    b: u32,
    atoms_vec: Vec<(u32, u32)>,
)
    requires ((level_arena_wf(arena)
        && (a as Nat) < arena.nodes.view().len())
        && ((b as Nat) < arena.nodes.view().len()
            && arena_is_zero_spec(arena, a)))
        && ((next.nodes.view() == arena.nodes.view().push(LevelNode::IMax(a, b))
            && next.norm_atoms.view() == arena.norm_atoms.view().push(atoms_vec))
            && atoms_vec.view() == arena.norm_atoms.view().index_at(b as Nat).view())
    ensures level_arena_wf(next)
{
    let n: Nat = arena.nodes.view().len();
    let pnodes: Seq<LevelNode> = arena.nodes.view().push(LevelNode::IMax(a, b));
    let ba: Seq<(u32, u32)> = arena.norm_atoms.view().index_at(b as Nat).view();
    let da: VLevel = denote_level(arena.nodes.view(), a as Nat);
    let db: VLevel = denote_level(arena.nodes.view(), b as Nat);
    level_arena_len_pos(arena);
    level_arena_nodes_acyclic(arena);
    assert(pnodes.len() == n + 1 && pnodes.index_at(n) == LevelNode::IMax(a, b))
        by crush([Seq::push]);
    assert(next.nodes.view().len() == n + 1 && next.nodes.view().index_at(n) == LevelNode::IMax(a, b))
        by crush;
    assert(level_node_acyclic_at(LevelNode::IMax(a, b), n)) by crush([level_node_acyclic_at]);
    level_nodes_acyclic_push(arena.nodes.view(), LevelNode::IMax(a, b));
    level_arena_atoms_canon(arena, b as Nat);
    atoms_sorted_canon_weaken(ba, (b as Nat) + 1, n);
    atoms_sorted_canon_rw(ba, atoms_vec.view(), n);
    atoms_sorted_canon_weaken(atoms_vec.view(), n, n + 1);
    denote_level_extend(arena.nodes.view(), LevelNode::IMax(a, b), a as Nat);
    denote_level_extend(arena.nodes.view(), LevelNode::IMax(a, b), b as Nat);
    denote_level_imax(pnodes, n, a, b);
    assert(denote_level(next.nodes.view(), n) == VLevel::imax(da, db)) by crush;
    assert(forall ls: Seq<Nat> {
        eval_atoms(atoms_vec.view(), next.nodes.view(), ls)
            == denote_level(next.nodes.view(), n).eval(ls)
    }) by {
        forall ls: Seq<Nat> {
            assert(forall i: Nat { i < ba.len() ==> (ba.index_at(i).0 as Nat) < n }) by {
                forall i: Nat {
                    if i < ba.len() {
                        atoms_sorted_canon_bound(ba, n, i);
                        by crush
                    } else { by crush }
                }
            };
            eval_atoms_extend(ba, arena.nodes.view(), LevelNode::IMax(a, b), ls);
            norm_atoms_sound(arena, b as Nat, ls);
            assert(eval_atoms(atoms_vec.view(), next.nodes.view(), ls) == eval_atoms(ba, pnodes, ls)) by crush;
            assert(eval_atoms(atoms_vec.view(), next.nodes.view(), ls) == eval_atoms(ba, arena.nodes.view(), ls)) by crush;
            assert(eval_atoms(atoms_vec.view(), next.nodes.view(), ls) == db.eval(ls)) by crush;
            assert(denote_level(next.nodes.view(), n).eval(ls) == VLevel::imax(da, db).eval(ls)) by crush;
            assert(VLevel::imax(da, db).eval(ls) == nat_imax(da.eval(ls), db.eval(ls))) by crush([VLevel::eval]);
            arena_is_zero_sound(arena, a, ls);
            assert(nat_imax(da.eval(ls), db.eval(ls)) == nat_imax(0, db.eval(ls))) by crush;
            nat_imax_zero_l(db.eval(ls));
            by crush
        }
    };
    level_arena_push_wf(arena, next, LevelNode::IMax(a, b), atoms_vec);
    by crush
}

/// Constructor 5c2 (`IMax`, equal atoms branch): `atoms_eq(a, b)` -> `norm_atoms[b]` preserves `level_arena_wf`.
pub law level_arena_push_imax_eq_wf(
    arena: LevelArena,
    next: LevelArena,
    a: u32,
    b: u32,
    atoms_vec: Vec<(u32, u32)>,
)
    requires ((level_arena_wf(arena)
        && (a as Nat) < arena.nodes.view().len())
        && ((b as Nat) < arena.nodes.view().len()
            && atoms_eq_spec(
                arena.norm_atoms.view().index_at(a as Nat).view(),
                arena.norm_atoms.view().index_at(b as Nat).view(),
            )))
        && ((next.nodes.view() == arena.nodes.view().push(LevelNode::IMax(a, b))
            && next.norm_atoms.view() == arena.norm_atoms.view().push(atoms_vec))
            && atoms_vec.view() == arena.norm_atoms.view().index_at(b as Nat).view())
    ensures level_arena_wf(next)
{
    let n: Nat = arena.nodes.view().len();
    let pnodes: Seq<LevelNode> = arena.nodes.view().push(LevelNode::IMax(a, b));
    let aa: Seq<(u32, u32)> = arena.norm_atoms.view().index_at(a as Nat).view();
    let ba: Seq<(u32, u32)> = arena.norm_atoms.view().index_at(b as Nat).view();
    let da: VLevel = denote_level(arena.nodes.view(), a as Nat);
    let db: VLevel = denote_level(arena.nodes.view(), b as Nat);
    level_arena_len_pos(arena);
    level_arena_nodes_acyclic(arena);
    assert(pnodes.len() == n + 1 && pnodes.index_at(n) == LevelNode::IMax(a, b))
        by crush([Seq::push]);
    assert(next.nodes.view().len() == n + 1 && next.nodes.view().index_at(n) == LevelNode::IMax(a, b))
        by crush;
    assert(level_node_acyclic_at(LevelNode::IMax(a, b), n)) by crush([level_node_acyclic_at]);
    level_nodes_acyclic_push(arena.nodes.view(), LevelNode::IMax(a, b));
    level_arena_atoms_canon(arena, b as Nat);
    atoms_sorted_canon_weaken(ba, (b as Nat) + 1, n);
    atoms_sorted_canon_rw(ba, atoms_vec.view(), n);
    atoms_sorted_canon_weaken(atoms_vec.view(), n, n + 1);
    denote_level_extend(arena.nodes.view(), LevelNode::IMax(a, b), a as Nat);
    denote_level_extend(arena.nodes.view(), LevelNode::IMax(a, b), b as Nat);
    denote_level_imax(pnodes, n, a, b);
    assert(denote_level(next.nodes.view(), n) == VLevel::imax(da, db)) by crush;
    assert(forall ls: Seq<Nat> {
        eval_atoms(atoms_vec.view(), next.nodes.view(), ls)
            == denote_level(next.nodes.view(), n).eval(ls)
    }) by {
        forall ls: Seq<Nat> {
            assert(forall i: Nat { i < ba.len() ==> (ba.index_at(i).0 as Nat) < n }) by {
                forall i: Nat {
                    if i < ba.len() {
                        atoms_sorted_canon_bound(ba, n, i);
                        by crush
                    } else { by crush }
                }
            };
            eval_atoms_extend(ba, arena.nodes.view(), LevelNode::IMax(a, b), ls);
            norm_atoms_sound(arena, a as Nat, ls);
            norm_atoms_sound(arena, b as Nat, ls);
            atoms_eq_sound(
                arena.norm_atoms.view().index_at(a as Nat).view(),
                arena.norm_atoms.view().index_at(b as Nat).view(),
                arena.nodes.view(),
                ls,
            );
            assert(eval_atoms(atoms_vec.view(), next.nodes.view(), ls) == eval_atoms(ba, pnodes, ls)) by crush;
            assert(eval_atoms(atoms_vec.view(), next.nodes.view(), ls) == eval_atoms(ba, arena.nodes.view(), ls)) by crush;
            assert(eval_atoms(atoms_vec.view(), next.nodes.view(), ls) == db.eval(ls)) by crush;
            assert(eval_atoms(arena.norm_atoms.view().index_at(a as Nat).view(), arena.nodes.view(), ls) == db.eval(ls))
                by crush;
            assert(da.eval(ls) == db.eval(ls)) by crush;
            assert(denote_level(next.nodes.view(), n).eval(ls) == VLevel::imax(da, db).eval(ls)) by crush;
            assert(VLevel::imax(da, db).eval(ls) == nat_imax(da.eval(ls), db.eval(ls))) by crush([VLevel::eval]);
            assert(nat_imax(da.eval(ls), db.eval(ls)) == nat_imax(db.eval(ls), db.eval(ls))) by crush;
            nat_imax_self(db.eval(ls));
            by crush
        }
    };
    level_arena_push_wf(arena, next, LevelNode::IMax(a, b), atoms_vec);
    by crush
}

/// Constructor 5d (`IMax`, irreducible atom branch): pushing `LevelNode::IMax(a, b)` with `[(new_id, 0)]`
/// preserves `level_arena_wf`.
pub law level_arena_push_imax_irred_wf(
    arena: LevelArena,
    next: LevelArena,
    a: u32,
    b: u32,
    new_id: u32,
    atoms_vec: Vec<(u32, u32)>,
)
    requires ((level_arena_wf(arena)
        && (a as Nat) < arena.nodes.view().len())
        && ((b as Nat) < arena.nodes.view().len()
            && (new_id as Nat) == arena.nodes.view().len()))
        && ((next.nodes.view() == arena.nodes.view().push(LevelNode::IMax(a, b))
            && next.norm_atoms.view() == arena.norm_atoms.view().push(atoms_vec))
            && atoms_vec.view() == Seq::singleton((new_id, 0u32)))
    ensures level_arena_wf(next)
{
    let n: Nat = arena.nodes.view().len();
    let pnodes: Seq<LevelNode> = arena.nodes.view().push(LevelNode::IMax(a, b));
    level_arena_len_pos(arena);
    level_arena_nodes_acyclic(arena);
    assert(pnodes.len() == n + 1 && pnodes.index_at(n) == LevelNode::IMax(a, b))
        by crush([Seq::push]);
    assert(next.nodes.view().len() == n + 1 && next.nodes.view().index_at(n) == LevelNode::IMax(a, b))
        by crush;
    assert(level_node_acyclic_at(LevelNode::IMax(a, b), n)) by crush([level_node_acyclic_at]);
    level_nodes_acyclic_push(arena.nodes.view(), LevelNode::IMax(a, b));
    assert((new_id as Nat) < n + 1) by crush;
    atoms_sorted_canon_single(new_id, 0u32, n + 1);
    atoms_sorted_canon_rw(Seq::singleton((new_id, 0u32)), atoms_vec.view(), n + 1);
    assert(forall ls: Seq<Nat> {
        eval_atoms(atoms_vec.view(), next.nodes.view(), ls)
            == denote_level(next.nodes.view(), n).eval(ls)
    }) by {
        forall ls: Seq<Nat> {
            eval_atoms_single((new_id, 0u32), next.nodes.view(), ls);
            if new_id == LVL_ZERO {
                by crush
            } else {
                by crush([eval_atom])
            }
        }
    };
    level_arena_push_wf(arena, next, LevelNode::IMax(a, b), atoms_vec);
    by crush
}

/// Branch tag for unified `IMax` constructor preservation.
pub enum IMaxCase {
    ZeroRhs,
    NonzeroRhs,
    ZeroLhs,
    EqAtoms,
    Irred,
}

/// Helper deriving semantic `IMax` agreement at index `n` once `level_arena_wf(next)` is proved.
pub law level_arena_push_imax_eval_summary(
    arena: LevelArena,
    next: LevelArena,
    a: u32,
    b: u32,
    atoms_vec: Vec<(u32, u32)>,
)
    requires ((level_arena_wf(arena)
        && level_arena_wf(next))
        && ((a as Nat) < arena.nodes.view().len()
            && (b as Nat) < arena.nodes.view().len()))
        && (next.nodes.view() == arena.nodes.view().push(LevelNode::IMax(a, b))
            && next.norm_atoms.view() == arena.norm_atoms.view().push(atoms_vec))
    ensures forall ls: Seq<Nat> {
        eval_atoms(atoms_vec.view(), next.nodes.view(), ls)
            == denote_level(next.nodes.view(), arena.nodes.view().len()).eval(ls)
            && denote_level(next.nodes.view(), arena.nodes.view().len()).eval(ls)
                == VLevel::imax(
                    denote_level(arena.nodes.view(), a as Nat),
                    denote_level(arena.nodes.view(), b as Nat),
                ).eval(ls)
    }
{
    let n: Nat = arena.nodes.view().len();
    let pnodes: Seq<LevelNode> = arena.nodes.view().push(LevelNode::IMax(a, b));
    level_arena_len_pos(arena);
    level_arena_nodes_acyclic(arena);
    assert(pnodes.len() == n + 1 && pnodes.index_at(n) == LevelNode::IMax(a, b))
        by crush([Seq::push]);
    assert(next.nodes.view().len() == n + 1 && next.nodes.view().index_at(n) == LevelNode::IMax(a, b))
        by crush;
    assert(arena.norm_atoms.view().push(atoms_vec).index_at(arena.norm_atoms.view().len()) == atoms_vec)
        by crush([Seq::push]);
    assert(next.norm_atoms.view().index_at(n) == atoms_vec) by crush;
    assert(next.norm_atoms.view().index_at(n).view() == atoms_vec.view()) by crush;
    assert(n < next.nodes.view().len()) by crush;
    assert(level_node_acyclic_at(LevelNode::IMax(a, b), n)) by crush([level_node_acyclic_at]);
    level_nodes_acyclic_push(arena.nodes.view(), LevelNode::IMax(a, b));
    denote_level_extend(arena.nodes.view(), LevelNode::IMax(a, b), a as Nat);
    denote_level_extend(arena.nodes.view(), LevelNode::IMax(a, b), b as Nat);
    denote_level_imax(pnodes, n, a, b);
    assert(denote_level(next.nodes.view(), n)
        == VLevel::imax(denote_level(arena.nodes.view(), a as Nat), denote_level(arena.nodes.view(), b as Nat)))
        by crush;
    forall ls: Seq<Nat> {
        norm_atoms_sound(next, n, ls);
        by crush
    }
}

/// Constructor 5 (`IMax`, unified across all `mk_imax` branches): pushing `LevelNode::IMax(a, b)`
/// preserves `level_arena_wf` and establishes semantic agreement with `denote_level(IMax(a, b))`.
pub law level_arena_push_imax_wf(
    arena: LevelArena,
    next: LevelArena,
    a: u32,
    b: u32,
    new_id: u32,
    atoms_vec: Vec<(u32, u32)>,
    branch: IMaxCase,
)
    requires ((level_arena_wf(arena)
        && (a as Nat) < arena.nodes.view().len())
        && ((b as Nat) < arena.nodes.view().len()
            && (new_id as Nat) == arena.nodes.view().len()))
        && ((next.nodes.view() == arena.nodes.view().push(LevelNode::IMax(a, b))
            && next.norm_atoms.view() == arena.norm_atoms.view().push(atoms_vec))
            && match branch {
                IMaxCase::ZeroRhs =>
                    arena_is_zero_spec(arena, b)
                        && atoms_vec.view() == Seq::singleton((LVL_ZERO, 0u32)),
                IMaxCase::NonzeroRhs =>
                    arena_is_nonzero_spec(arena, b)
                        && atoms_sorted_canon(atoms_vec.view(), arena.nodes.view().len())
                        && (forall ls: Seq<Nat> {
                            eval_atoms(atoms_vec.view(), arena.nodes.view(), ls)
                                == nat_max(
                                    eval_atoms(arena.norm_atoms.view().index_at(a as Nat).view(), arena.nodes.view(), ls),
                                    eval_atoms(arena.norm_atoms.view().index_at(b as Nat).view(), arena.nodes.view(), ls),
                                )
                        }),
                IMaxCase::ZeroLhs =>
                    arena_is_zero_spec(arena, a)
                        && atoms_vec.view() == arena.norm_atoms.view().index_at(b as Nat).view(),
                IMaxCase::EqAtoms =>
                    atoms_eq_spec(
                        arena.norm_atoms.view().index_at(a as Nat).view(),
                        arena.norm_atoms.view().index_at(b as Nat).view(),
                    )
                        && atoms_vec.view() == arena.norm_atoms.view().index_at(b as Nat).view(),
                IMaxCase::Irred =>
                    atoms_vec.view() == Seq::singleton((new_id, 0u32)),
            })
    ensures level_arena_wf(next)
        && (forall ls: Seq<Nat> {
            eval_atoms(atoms_vec.view(), next.nodes.view(), ls)
                == denote_level(next.nodes.view(), arena.nodes.view().len()).eval(ls)
                && denote_level(next.nodes.view(), arena.nodes.view().len()).eval(ls)
                    == VLevel::imax(
                        denote_level(arena.nodes.view(), a as Nat),
                        denote_level(arena.nodes.view(), b as Nat),
                    ).eval(ls)
        })
{
    match branch {
        IMaxCase::ZeroRhs => {
            assert(arena_is_zero_spec(arena, b) && atoms_vec.view() == Seq::singleton((LVL_ZERO, 0u32))) by crush;
            level_arena_push_imax_zero_rhs_wf(arena, next, a, b, atoms_vec);
            level_arena_push_imax_eval_summary(arena, next, a, b, atoms_vec);
            by crush
        }
        IMaxCase::NonzeroRhs => {
            assert(arena_is_nonzero_spec(arena, b)
                && atoms_sorted_canon(atoms_vec.view(), arena.nodes.view().len())
                && (forall ls: Seq<Nat> {
                    eval_atoms(atoms_vec.view(), arena.nodes.view(), ls)
                        == nat_max(
                            eval_atoms(arena.norm_atoms.view().index_at(a as Nat).view(), arena.nodes.view(), ls),
                            eval_atoms(arena.norm_atoms.view().index_at(b as Nat).view(), arena.nodes.view(), ls),
                        )
                })) by crush;
            level_arena_push_imax_nonzero_rhs_wf(arena, next, a, b, atoms_vec);
            level_arena_push_imax_eval_summary(arena, next, a, b, atoms_vec);
            by crush
        }
        IMaxCase::ZeroLhs => {
            assert(arena_is_zero_spec(arena, a)
                && atoms_vec.view() == arena.norm_atoms.view().index_at(b as Nat).view()) by crush;
            level_arena_push_imax_zero_lhs_wf(arena, next, a, b, atoms_vec);
            level_arena_push_imax_eval_summary(arena, next, a, b, atoms_vec);
            by crush
        }
        IMaxCase::EqAtoms => {
            assert(atoms_eq_spec(
                arena.norm_atoms.view().index_at(a as Nat).view(),
                arena.norm_atoms.view().index_at(b as Nat).view(),
            ) && atoms_vec.view() == arena.norm_atoms.view().index_at(b as Nat).view()) by crush;
            level_arena_push_imax_eq_wf(arena, next, a, b, atoms_vec);
            level_arena_push_imax_eval_summary(arena, next, a, b, atoms_vec);
            by crush
        }
        IMaxCase::Irred => {
            assert(atoms_vec.view() == Seq::singleton((new_id, 0u32))) by crush;
            level_arena_push_imax_irred_wf(arena, next, a, b, new_id, atoms_vec);
            level_arena_push_imax_eval_summary(arena, next, a, b, atoms_vec);
            by crush
        }
    }
}

// ---- Pass-3 Executable-to-Spec Soundness Bridges ----------------------------------------------------
//
// Directly invoke the real executable functions in `crate::level` (whose Pass-2b `ensures` theorems
// are machine-checked above) and compose them with `level_arena_wf` to obtain end-to-end semantic
// theorems on `denote_level` / `VLevel::eval` / `VLevel::LE` / `VLevel::equiv`.

/// Executable `atoms_eq` establishes `atoms_eq_spec`.
pub(crate) law exec_atoms_eq_spec(a: Vec<(u32, u32)>, b: Vec<(u32, u32)>)
    requires crate::level::atoms_eq(a.as_slice(), b.as_slice())
    ensures crate::level::atoms_eq(a.as_slice(), b.as_slice()) && atoms_eq_spec(a.view(), b.view())
    by crush;

/// Executable `atoms_eq` implies equal atom-sequence evaluation for every `(nodes, ls)`.
pub(crate) law exec_atoms_eq_sound(
    a: Vec<(u32, u32)>,
    b: Vec<(u32, u32)>,
    nodes: Seq<LevelNode>,
    ls: Seq<Nat>,
)
    requires crate::level::atoms_eq(a.as_slice(), b.as_slice())
    ensures eval_atoms(a.view(), nodes, ls) == eval_atoms(b.view(), nodes, ls)
{
    exec_atoms_eq_spec(a, b);
    atoms_eq_sound(a.view(), b.view(), nodes, ls);
    by crush
}

/// Executable `atoms_leq_fast` establishes `atoms_leq_fast_spec`.
pub(crate) law exec_atoms_leq_fast_spec(a: Vec<(u32, u32)>, b: Vec<(u32, u32)>)
    requires crate::level::atoms_leq_fast(a.as_slice(), b.as_slice())
    ensures crate::level::atoms_leq_fast(a.as_slice(), b.as_slice()) && atoms_leq_fast_spec(a.view(), b.view())
    by crush;

/// Executable `atoms_leq_fast` implies `eval_atoms(a) <= eval_atoms(b)` for every `(nodes, ls)`.
pub(crate) law exec_atoms_leq_fast_sound(
    a: Vec<(u32, u32)>,
    b: Vec<(u32, u32)>,
    nodes: Seq<LevelNode>,
    ls: Seq<Nat>,
)
    requires crate::level::atoms_leq_fast(a.as_slice(), b.as_slice())
    ensures eval_atoms(a.view(), nodes, ls) <= eval_atoms(b.view(), nodes, ls)
{
    exec_atoms_leq_fast_spec(a, b);
    atoms_leq_fast_sound(a.view(), b.view(), nodes, ls);
    by crush
}

/// Executable `LevelArena::is_zero` establishes `arena_is_zero_spec`.
pub law exec_is_zero_spec(arena: LevelArena, id: u32)
    requires arena.is_zero(id)
    ensures arena.is_zero(id) && arena_is_zero_spec(arena, id)
    by crush;

/// Executable `LevelArena::is_zero` implies `denote_level(nodes, id).eval(ls) == 0`.
pub law exec_is_zero_sound(arena: LevelArena, id: u32, ls: Seq<Nat>)
    requires level_arena_wf(arena)
        && (id as Nat) < arena.nodes.view().len()
        && arena.is_zero(id)
    ensures denote_level(arena.nodes.view(), id as Nat).eval(ls) == 0
{
    exec_is_zero_spec(arena, id);
    arena_is_zero_sound(arena, id, ls);
    by crush
}

/// Executable `LevelArena::is_nonzero` establishes `arena_is_nonzero_spec`.
pub law exec_is_nonzero_spec(arena: LevelArena, id: u32)
    requires arena.is_nonzero(id)
    ensures arena.is_nonzero(id) && arena_is_nonzero_spec(arena, id)
    by crush;

/// Executable `LevelArena::is_nonzero` implies `denote_level(nodes, id).eval(ls) > 0`.
pub law exec_is_nonzero_sound(arena: LevelArena, id: u32, ls: Seq<Nat>)
    requires level_arena_wf(arena)
        && (id as Nat) < arena.nodes.view().len()
        && arena.is_nonzero(id)
    ensures denote_level(arena.nodes.view(), id as Nat).eval(ls) > 0
{
    exec_is_nonzero_spec(arena, id);
    arena_is_nonzero_sound(arena, id, ls);
    by crush
}

/// Executable `LevelArena::is_leq_fast` establishes `arena_is_leq_spec`.
pub law exec_is_leq_fast_spec(arena: LevelArena, a: u32, b: u32)
    requires arena.is_leq_fast(a, b)
    ensures arena.is_leq_fast(a, b) && arena_is_leq_spec(arena, a, b)
    by crush;

/// Executable `LevelArena::is_leq_fast` implies `denote_level(a).LE(denote_level(b))`.
pub law exec_is_leq_fast_sound(arena: LevelArena, a: u32, b: u32)
    requires level_arena_wf(arena)
        && (a as Nat) < arena.nodes.view().len()
        && (b as Nat) < arena.nodes.view().len()
        && arena.is_leq_fast(a, b)
    ensures denote_level(arena.nodes.view(), a as Nat)
        .LE(denote_level(arena.nodes.view(), b as Nat))
{
    exec_is_leq_fast_spec(arena, a, b);
    exec_level_leq_sound(arena, a, b);
    by crush
}

/// Executable `LevelArena::is_eq_fast` establishes `arena_is_eq_spec`.
pub law exec_is_eq_fast_spec(arena: LevelArena, a: u32, b: u32)
    requires arena.is_eq_fast(a, b)
    ensures arena.is_eq_fast(a, b) && arena_is_eq_spec(arena, a, b)
    by crush;

/// Executable `LevelArena::is_eq_fast` implies `denote_level(a).Equiv(denote_level(b))`.
pub law exec_is_eq_fast_sound(arena: LevelArena, a: u32, b: u32)
    requires level_arena_wf(arena)
        && (a as Nat) < arena.nodes.view().len()
        && (b as Nat) < arena.nodes.view().len()
        && arena.is_eq_fast(a, b)
    ensures denote_level(arena.nodes.view(), a as Nat)
        .Equiv(denote_level(arena.nodes.view(), b as Nat))
{
    exec_is_eq_fast_spec(arena, a, b);
    exec_level_eq_sound(arena, a, b);
    by crush
}
