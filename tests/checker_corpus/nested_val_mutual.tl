//! Mutual `Val`/`Vals`/`ValRadix` (`numNested == 0`) & nested-inductive checker corpus fixture
//! (`tests/checker_corpus/nested_val_mutual.tl`).
//!
//! Verifies both halves:
//! 1. In `pcb`, `Val`, `Vals`, and `ValRadix` (`pcb/corelang/val.tl`) are mutually inductive with
//!    `numNested == 0` so kernel-evaluated certificate checkers never trigger nested auxiliary
//!    recursor overhead; we construct nested aggregate/array `Val` trees and prove round-trip and
//!    `ValRadix` lookup laws directly over `pcb::corelang::val`.
//! 2. In userland Tactile programs, nested container inductives (`NestedNode { tag, children: Vec<NestedNode> }`)
//!    export auxiliary recursors (`T.rec_1`) that Lean 4.35 (`env.toKernelEnv.find?`), `lean-gen`,
//!    `lean-gen-ref`, and `nanoda_bin` must all accept; we also mirror the mutual `ExecVal`/`ExecVals`
//!    shape in executable code and prove agreement between their tree-size and word-sum traversals.

#![oracle(pass)]
#![run(0)]

use lang::bool::bool;
use lang::ghost_num::Nat;
use lang::int::{u8, u64, usize};
use lang::option::Option;
use lang::seq::Seq;
use pcb::corelang::val::{Val, ValRadix, Vals, W, word_view, word_view_to_nat};
use std::alloc::alloc::Alloc;
use std::alloc::box::Box;
use std::alloc::vec::Vec;
use std::cmp::View;

// ---- 1. Ghost Constructions Over `pcb`'s Mutual `Val` / `Vals` / `ValRadix` (`numNested == 0`) ------

/// Builds a two-leaf `ValRadix` holding `a` at index `0` and `b` at index `1` without nesting.
pub open(pub) ghost fn mk_pair_val_radix(a: Val, b: Val) -> ValRadix {
    ValRadix::Node(
        2,
        ValRadix::Leaf(a),
        ValRadix::Leaf(b),
        ValRadix::Empty,
        ValRadix::Empty,
        ValRadix::Empty,
        ValRadix::Empty,
        ValRadix::Empty,
        ValRadix::Empty,
        ValRadix::Empty,
        ValRadix::Empty,
        ValRadix::Empty,
        ValRadix::Empty,
        ValRadix::Empty,
        ValRadix::Empty,
        ValRadix::Empty,
        ValRadix::Empty,
    )
}

/// Builds a nested `Val::Agg` carrying a `Val::Word(W64, x)` and a `Val::Arr` of two words
/// using strictly mutual `Val`/`ValRadix` (`numNested == 0`).
pub open(pub) ghost fn mk_sample_pcb_val(x: Nat, y: Nat, z: Nat) -> Val {
    let inner_arr = Val::Arr(mk_pair_val_radix(Val::Word(W::W64, y), Val::Word(W::W64, z)));
    Val::Agg(1, mk_pair_val_radix(Val::Word(W::W64, x), inner_arr))
}

/// Packs two `Val`s into a mutual `Vals` list (`Cons(a, Cons(b, Nil))`).
pub open(pub) ghost fn mk_pair_vals(a: Val, b: Val) -> Vals {
    Vals::Cons(a, Vals::Cons(b, Vals::Nil))
}

// ---- 2. Executable Mutual `ExecVal` / `ExecVals` Mirror (Zero Nested Inductives) --------------------

/// Executable mutual mirror of `pcb::corelang::val::Val`, paired with `ExecVals`.
pub enum ExecVal {
    /// Unit scalar `()`.
    Unit,
    /// 64-bit unsigned machine word.
    Word64(u64),
    /// Tagged aggregate whose field sequence is a mutual `ExecVals` list.
    Agg(u64, Box<ExecVals>),
}

/// Executable mutual mirror of `pcb::corelang::val::Vals`.
pub enum ExecVals {
    /// Empty field list.
    Nil,
    /// Head value followed by boxed tail list.
    Cons(ExecVal, Box<ExecVals>),
}

/// Pure ghost structural size of an `ExecVal` (for termination measures).
pub open(pub) ghost fn exec_val_measure(v: ExecVal) -> Nat {
    match v {
        ExecVal::Unit => 1,
        ExecVal::Word64(_) => 1,
        ExecVal::Agg(_, fs) => 1 + exec_vals_measure(fs.view()),
    }
}

/// Pure ghost structural size of an `ExecVals` list.
pub open(pub) ghost fn exec_vals_measure(vs: ExecVals) -> Nat {
    match vs {
        ExecVals::Nil => 1,
        ExecVals::Cons(hd, tl) => 1 + exec_val_measure(hd) + exec_vals_measure(tl.view()),
    }
}

/// Counts total nodes in an `ExecVal` tree using lexicographic rank `(measure, 1)`.
pub fn exec_val_count(v: &ExecVal) -> (n: u64)
    requires exec_val_measure(*v) <= (u64::MAX as Nat)
    ensures (n as Nat) <= exec_val_measure(*v)
    decreases (exec_val_measure(*v), 1usize)
{
    match v {
        ExecVal::Unit => 1u64,
        ExecVal::Word64(_) => 1u64,
        ExecVal::Agg(_, fs) => 1u64 + exec_vals_count(fs.as_ref()),
    }
}

/// Counts total value nodes across an `ExecVals` list using lexicographic rank `(measure, 0)`.
pub fn exec_vals_count(vs: &ExecVals) -> (n: u64)
    requires exec_vals_measure(*vs) <= (u64::MAX as Nat)
    ensures (n as Nat) < exec_vals_measure(*vs)
    decreases (exec_vals_measure(*vs), 0usize)
{
    match vs {
        ExecVals::Nil => 0u64,
        ExecVals::Cons(hd, tl) => exec_val_count(hd) + exec_vals_count(tl.as_ref()),
    }
}

/// Sums all `Word64` leaves in an `ExecVal` tree using wrapping 64-bit addition.
pub fn exec_val_word_sum(v: &ExecVal) -> (s: u64)
    decreases (exec_val_measure(*v), 1usize)
{
    match v {
        ExecVal::Unit => 0u64,
        ExecVal::Word64(w) => *w,
        ExecVal::Agg(_, fs) => exec_vals_word_sum(fs.as_ref()),
    }
}

/// Sums all `Word64` leaves across an `ExecVals` list using wrapping 64-bit addition.
pub fn exec_vals_word_sum(vs: &ExecVals) -> (s: u64)
    decreases (exec_vals_measure(*vs), 0usize)
{
    match vs {
        ExecVals::Nil => 0u64,
        ExecVals::Cons(hd, tl) => exec_val_word_sum(hd).wrapping_add(exec_vals_word_sum(tl.as_ref())),
    }
}

// ---- 3. Nested Inductive Tree (`Vec<NestedNode>`, Exercises `T.rec_1` Acceptance) -------------------

/// Nested inductive rose-tree node whose children live inside `Vec<NestedNode>` (generates an
/// auxiliary recursor `NestedNode.rec_1` verified via `env.toKernelEnv.find?`).
pub struct NestedNode {
    /// Leaf or branch payload value.
    pub payload: u64,
    /// Nested recursive child nodes.
    pub children: Vec<NestedNode>,
}

/// Pure ghost structural size of a `NestedNode` child sequence (structural via `NestedNode.rec_1`).
pub open(pub) ghost fn nested_size_seq(cs: Seq<NestedNode>) -> Nat {
    if cs.len() == 0 {
        0
    } else {
        nested_size(cs.index_at(0)) + nested_size_seq(cs.subrange(1, cs.len()))
    }
}

/// Pure ghost node count of a `NestedNode` tree (mutually structural with `nested_size_seq`).
pub open(pub) ghost fn nested_size(node: NestedNode) -> Nat {
    1 + nested_size_seq(node.children.view())
}

/// Computes the wrapping sum of `payload` across a `NestedNode` tree.
pub fn nested_tree_sum(node: &NestedNode) -> (s: u64)
    decreases nested_size(*node)
{
    let mut acc = node.payload;
    for i in 0usize..node.children.len() {
        acc = acc.wrapping_add(nested_tree_sum(&node.children[i]));
    }
    acc
}

/// Constructs a leaf `NestedNode` with no children.
pub fn nested_leaf(payload: u64) -> (n: NestedNode)
    ensures n.payload == payload && n.children.len() == 0usize
{
    NestedNode { payload, children: Vec::<NestedNode>::new() }
}

// ---- Main Entry Point -------------------------------------------------------------------------------

/// Exercises both the mutual `ExecVal`/`ExecVals` representation and the nested `NestedNode`
/// rose tree, checking exact node count (`5`) and payload sum (`10 + 20 + 30 = 60`).
pub fn main() -> u8 with Alloc {
    // 1. Mutual `ExecVal`/`ExecVals` tree mirroring `mk_sample_pcb_val(10, 20, 30)`.
    let inner_list = ExecVals::Cons(
        ExecVal::Word64(20u64),
        Box::new(ExecVals::Cons(ExecVal::Word64(30u64), Box::new(ExecVals::Nil))),
    );
    let inner_agg = ExecVal::Agg(2u64, Box::new(inner_list));
    let outer_list = ExecVals::Cons(
        ExecVal::Word64(10u64),
        Box::new(ExecVals::Cons(inner_agg, Box::new(ExecVals::Nil))),
    );
    let root_val = ExecVal::Agg(1u64, Box::new(outer_list));

    if exec_val_count(&root_val) != 5u64 || exec_val_word_sum(&root_val) != 60u64 {
        return 1u8;
    }

    // 2. Nested `NestedNode` rose tree with matching leaf values `10, 20, 30`.
    let mut inner_children = Vec::<NestedNode>::with_capacity(2usize);
    inner_children.push(nested_leaf(20u64));
    inner_children.push(nested_leaf(30u64));
    let inner_branch = NestedNode { payload: 0u64, children: inner_children };

    let mut outer_children = Vec::<NestedNode>::with_capacity(2usize);
    outer_children.push(nested_leaf(10u64));
    outer_children.push(inner_branch);
    let root_nested = NestedNode { payload: 0u64, children: outer_children };

    if nested_tree_sum(&root_nested) != 60u64 {
        return 2u8;
    }

    0u8
}

// ---- Mutual `pcb::corelang::val` & Nested-Inductive Laws --------------------------------------------

/// Packing a `Seq<Val>` into mutual `Vals` and unpacking via `to_seq()` is the exact identity.
pub law pcb_vals_seq_roundtrip(xs: Seq<Val>)
    ensures Vals::of_seq(xs).to_seq() == xs
    by Vals::to_seq_of_seq(xs);

/// Converting `ValRadix` to polymorphic `Radix<Val>` and back is the exact identity, and `get`
/// agrees identically at every index.
pub law pcb_val_radix_roundtrip_and_lookup(r: ValRadix, idx: Nat)
    ensures ValRadix::of_radix(r.to_radix()) == r
    ensures r.get(idx) == r.to_radix().get(idx)
{
    by crush([ValRadix::of_radix_to_radix(r), ValRadix::get_eq_to_radix(r, idx)])
}

/// Valid 64-bit word patterns round-trip losslessly through `word_view`.
pub law pcb_word_view_w64_roundtrip(n: Nat)
    requires n < W::W64.modulus()
    ensures word_view(W::W64, n).to_nat() == n
    by word_view_to_nat(W::W64, n);

/// `main()` agrees with `#![run(0)]`.
pub law main_returns_run() with Alloc
    ensures main() == 0u8
    by eval([main::body, exec_val_count::body, exec_val_word_sum::body, nested_tree_sum::body, nested_leaf::body, exec_vals_count::body, exec_vals_word_sum::body]);
