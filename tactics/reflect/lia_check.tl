//! Reflective linear integer arithmetic (`Lia`) checker and soundness proof (`tactics/reflect/lia_check.tl`).
//!
//! Implements `door::api::Reflect` for `Lia`:
//! - Reified problem DAG (`LiaProblem`) and Farkas multiplier certificate (`FarkasCert`) derive
//!   `Quote` and store all indexed tables in `ir::dialect::Radix` (16-way literal `pcb::radix::Radix`
//!   trees under the kernel data rules, zero linear `List` lookup, zero `Nat` literals above 4 Kbit).
//! - Single-source total `open(pub) ghost fn check` accumulates weighted linear forms directly into
//!   a sparse 16-way `pcb::radix::Radix<Int>` accumulator (zero `Seq::index_at`, zero `Seq::set`,
//!   Clean), verifies exact cancellation by structural recursion over `Radix`, and checks
//!   strict positivity of the derived constant term (`0 + k <= 0` with `k > 0`).
//! - Handles `<=`, `<`, `==`, `&&`, `!`, `+`, `-`, unary `-`, `i64` literals, and `k * x` scaling
//!   over exact `Int` (including `==` targets via dual Farkas certificates `<=` and `>=`).

use derive::copy::derive;
use door::api::{Quote, Reflect};
use ir::dialect::Radix;
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::ghost_num::{Int, Nat, Prop};
use lang::int::{i64, u32, u64, usize};
use lang::option::Option;
use pcb::pack::bits_test;
use pcb::radix::{
    Radix as GhostRadix, radix_bounded_tier_empty, radix_bounded_tier_put, radix_get_empty,
    radix_get_leaf_succ, radix_get_leaf_zero, radix_get_node_eq, radix_get_put_ne,
    radix_get_put_self, radix_le_pow_tier_for, radix_tier_for,
};
use std::alloc::alloc::Alloc;
use std::clone::Clone;
use std::spec::arith::{int_add_mul, int_mul_nonpos_of_nonneg_of_nonpos};
use tactics_api::attrs::simp;

// ---- Reified Problem & Farkas Certificate (`#[derive(Quote)]`) -------------------------------

/// One node of a reified linear integer arithmetic DAG (`LiaProblem.nodes`).
///
/// Children always carry strictly smaller indices than their parent (`x < i`, `y < i`), ensuring
/// structural well-foundedness for both `denote` and `check` without cycle checks.
#[derive(Copy, Clone, Eq, Quote)]
pub enum LiaNode {
    /// Constant `true` formula (empty conjunction of hypotheses).
    Tt,
    /// Opaque `Int` atom at index `a` (`0 <= a < atoms`), evaluated via `env.get(a)`.
    Atom(u32),
    /// Exact signed 64-bit integer literal (larger literals remain opaque atoms).
    Lit(i64),
    /// Unary negation `-term(x)` (`x < i`).
    Neg(u32),
    /// Exact integer addition `term(x) + term(y)` (`x < i && y < i`).
    Add(u32, u32),
    /// Exact integer subtraction `term(x) - term(y)` (`x < i && y < i`).
    Sub(u32, u32),
    /// Constant scaling `k * term(x)` (`x < i`).
    Scale(i64, u32),
    /// Non-strict inequality `term(x) <= term(y)` (`x < i && y < i`).
    Le(u32, u32),
    /// Strict inequality `term(x) < term(y)` (`x < i && y < i`).
    Lt(u32, u32),
    /// Exact integer equality `term(x) == term(y)` (`x < i && y < i`).
    Eq(u32, u32),
    /// Conjunction `form(x) && form(y)` (`x < i && y < i`).
    And(u32, u32),
    /// Boolean negation `!form(x)` (`x < i`).
    Not(u32),
}

/// Reified linear integer arithmetic obligation (`hyps ==> goal` over `atoms` opaque `Int` atoms).
///
/// `nodes` uses `ir::dialect::Radix<LiaNode>`, quoting directly to a literal 16-way
/// `pcb::radix::Radix` tree under the kernel data rules.
#[derive(Clone, Eq, Quote)]
pub struct LiaProblem {
    /// Topological node table (`children < parent`), quoted as a 16-way `Radix` literal.
    pub nodes: Radix<LiaNode>,
    /// Root formula node index of the conjoined hypotheses.
    pub hyps: u32,
    /// Root formula node index of the goal proposition.
    pub goal: u32,
    /// Upper bound on atom indices referenced by `LiaNode::Atom(a)` (`a < atoms`).
    pub atoms: u32,
}

impl Drop for LiaProblem {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let LiaProblem { nodes, hyps: _, goal: _, atoms: _ } = self;
        let _ = nodes;
    }
}

/// Farkas certificate for `LiaProblem`.
///
/// Maps sequential row ordinal `k` (hypotheses in DFS order followed by the negated target row)
/// to its non-negative `u64` Farkas multiplier (absent entries default to `0`). When `d.goal` is
/// `LiaNode::Eq(x, y)`, `mults` certifies `hyps ==> x <= y` and `eq_rev_mults` certifies
/// `hyps ==> y <= x`; for non-`Eq` targets `eq_rev_mults` is empty.
#[derive(Clone, Eq, Quote)]
pub struct FarkasCert {
    /// Non-negative row multipliers certifying the primary refutation (`hyps && !goal`).
    pub mults: Radix<u64>,
    /// Secondary non-negative row multipliers certifying `y <= x` when `goal` is `Eq(x, y)`.
    pub eq_rev_mults: Radix<u64>,
}

impl Drop for FarkasCert {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let FarkasCert { mults, eq_rev_mults } = self;
        let _ = (mults, eq_rev_mults);
    }
}

// ---- Sparse Linear Form Representation (Ghost) ------------------------------------------------

/// Sparse affine combination `coefs · env + konst` stored in a fixed-height 16-way `Radix<Int>`.
///
/// Absent entries in `coefs` denote coefficient `0`. Using `GhostRadix<Int>` eliminates all linear
/// `Seq` indexing and `Seq::set` calls from `Lia::check`.
pub ghost struct LinForm {
    /// Fixed 16-way radix height `radix_tier_for(atoms)` covering every atom index `< atoms`.
    pub tier: Nat,
    /// Sparse atom-to-coefficient map (`Option::None` means `0`).
    pub coefs: GhostRadix<Int>,
    /// Constant affine offset.
    pub konst: Int,
}

/// Reads integer value at index `a` in `r`, defaulting absent slots to `0`.
pub open(pub) ghost fn radix_get_int(r: GhostRadix<Int>, a: Nat) -> Int {
    match r.get(a) {
        Option::Some(v) => v,
        Option::None => 0,
    }
}

/// Direct structural check that every populated leaf in `r` holds coefficient `0`.
pub open(pub) ghost fn radix_all_zero(r: GhostRadix<Int>) -> bool
    decreases r
{
    match r {
        GhostRadix::Empty => true,
        GhostRadix::Leaf(v) => v == 0,
        GhostRadix::Node(
            _,
            c0, c1, c2, c3,
            c4, c5, c6, c7,
            c8, c9, c10, c11,
            c12, c13, c14, c15,
        ) => {
            radix_all_zero(c0)
                && radix_all_zero(c1)
                && radix_all_zero(c2)
                && radix_all_zero(c3)
                && radix_all_zero(c4)
                && radix_all_zero(c5)
                && radix_all_zero(c6)
                && radix_all_zero(c7)
                && radix_all_zero(c8)
                && radix_all_zero(c9)
                && radix_all_zero(c10)
                && radix_all_zero(c11)
                && radix_all_zero(c12)
                && radix_all_zero(c13)
                && radix_all_zero(c14)
                && radix_all_zero(c15)
        }
    }
}

/// Reads node `i` from `p.nodes` via O(log_16 N) radix lookup.
pub open(pub) ghost fn lia_node_at(p: &LiaProblem, i: u32) -> Option<LiaNode> {
    match p.nodes.get(i as usize) {
        Option::Some(n) => Option::Some(*n),
        Option::None => Option::None,
    }
}

/// Reads Farkas multiplier at sequential row ordinal `row_idx`, defaulting absent entries to `0`.
pub open(pub) ghost fn mult_at(mults: &Radix<u64>, row_idx: u32) -> Int {
    match mults.get(row_idx as usize) {
        Option::Some(m) => (*m) as Int,
        Option::None => 0,
    }
}

// ---- Semantics (`denote` Helpers, `open(pub)`) -----------------------------------------------

/// Exact `Int` value denoted by term node `i` of `p` under atom environment `env`.
pub open(pub) ghost fn lia_term(p: &LiaProblem, i: u32, env: &GhostRadix<Int>) -> Int
    decreases i
{
    match lia_node_at(p, i) {
        Option::Some(LiaNode::Atom(a)) => if a < p.atoms { radix_get_int(*env, a as Nat) } else { 0 },
        Option::Some(LiaNode::Lit(k)) => k as Int,
        Option::Some(LiaNode::Neg(x)) if x < i => -lia_term(p, x, env),
        Option::Some(LiaNode::Add(x, y)) if x < i && y < i => {
            lia_term(p, x, env) + lia_term(p, y, env)
        }
        Option::Some(LiaNode::Sub(x, y)) if x < i && y < i => {
            lia_term(p, x, env) - lia_term(p, y, env)
        }
        Option::Some(LiaNode::Scale(k, x)) if x < i => (k as Int) * lia_term(p, x, env),
        _ => 0,
    }
}

/// Boolean truth denoted by formula node `i` of `p` under atom environment `env`.
pub open(pub) ghost fn lia_form(p: &LiaProblem, i: u32, env: &GhostRadix<Int>) -> bool
    decreases i
{
    match lia_node_at(p, i) {
        Option::Some(LiaNode::Tt) => true,
        Option::Some(LiaNode::Le(x, y)) if x < i && y < i => {
            lia_term(p, x, env) <= lia_term(p, y, env)
        }
        Option::Some(LiaNode::Lt(x, y)) if x < i && y < i => {
            lia_term(p, x, env) < lia_term(p, y, env)
        }
        Option::Some(LiaNode::Eq(x, y)) if x < i && y < i => {
            lia_term(p, x, env) == lia_term(p, y, env)
        }
        Option::Some(LiaNode::And(x, y)) if x < i && y < i => {
            lia_form(p, x, env) && lia_form(p, y, env)
        }
        Option::Some(LiaNode::Not(x)) if x < i => !lia_form(p, x, env),
        _ => false,
    }
}

// ---- Single-Source Reflective Farkas Checker (`check` Helpers, `open(pub)`) ------------------

/// Sparse reverse-mode (adjoint) accumulator storing per-node linear multipliers in `weights`
/// so DAG-shared subterms are swept once in strictly linear O(|nodes| log_16 N) time.
pub ghost struct NodeWeights {
    /// Fixed 16-way radix height covering `0 ..= max_node`.
    pub node_tier: Nat,
    /// Pending scalar weight for each DAG node `k <= max_node`.
    pub weights: GhostRadix<Int>,
    /// Accumulated constant offset.
    pub konst: Int,
}

/// Adds `scale` to the pending weight of DAG node `i` in O(log_16 N) without recursing into children.
pub open(pub) ghost fn add_node_weight(acc: NodeWeights, i: u32, scale: Int) -> NodeWeights {
    if scale == 0 {
        acc
    } else {
        let cur = radix_get_int(acc.weights, i as Nat);
        NodeWeights {
            node_tier: acc.node_tier,
            weights: acc.weights.put(acc.node_tier, i as Nat, cur + scale),
            konst: acc.konst,
        }
    }
}

/// Sweeps pending node weights in reverse topological order `k ..= 0`, expanding every DAG node
/// at most once (eliminating O(2^d) DAG-diamond blowup in `add_scaled_term`).
pub open(pub) ghost fn sweep_node_weights(
    p: &LiaProblem,
    k: u32,
    nw: NodeWeights,
    atom_tier: Nat,
    coefs: GhostRadix<Int>,
) -> LinForm
    decreases k
{
    let w = radix_get_int(nw.weights, k as Nat);
    let (next_nw, next_coefs) = if w == 0 {
        (nw, coefs)
    } else {
        match lia_node_at(p, k) {
            Option::Some(LiaNode::Atom(a)) if a < p.atoms => {
                let cur = radix_get_int(coefs, a as Nat);
                (nw, coefs.put(atom_tier, a as Nat, cur + w))
            }
            Option::Some(LiaNode::Lit(c)) => (
                NodeWeights {
                    node_tier: nw.node_tier,
                    weights: nw.weights,
                    konst: nw.konst + w * (c as Int),
                },
                coefs,
            ),
            Option::Some(LiaNode::Neg(x)) if x < k => (add_node_weight(nw, x, -w), coefs),
            Option::Some(LiaNode::Add(x, y)) if x < k && y < k => {
                (add_node_weight(add_node_weight(nw, x, w), y, w), coefs)
            }
            Option::Some(LiaNode::Sub(x, y)) if x < k && y < k => {
                (add_node_weight(add_node_weight(nw, x, w), y, -w), coefs)
            }
            Option::Some(LiaNode::Scale(c, x)) if x < k => {
                (add_node_weight(nw, x, w * (c as Int)), coefs)
            }
            _ => (nw, coefs),
        }
    };
    if k == 0u32 {
        LinForm { tier: atom_tier, coefs: next_coefs, konst: next_nw.konst }
    } else {
        sweep_node_weights(p, k - 1u32, next_nw, atom_tier, next_coefs)
    }
}

/// Checks that the propositional formula spine (`And`/`Not`) rooted at `i` is tree-shaped (no shared
/// internal formula diamonds), using a packed `Nat` bitmask.
pub open(pub) ghost fn lia_form_tree_ok(p: &LiaProblem, i: u32, seen: Nat) -> Option<Nat>
    decreases i
{
    match lia_node_at(p, i) {
        Option::Some(LiaNode::And(x, y)) if x < i && y < i => {
            if bits_test(seen, i as Nat) {
                Option::None
            } else {
                match lia_form_tree_ok(p, x, seen + (2 as Nat).pow(i as Nat)) {
                    Option::Some(seen1) => lia_form_tree_ok(p, y, seen1),
                    Option::None => Option::None,
                }
            }
        }
        Option::Some(LiaNode::Not(x)) if x < i => {
            if bits_test(seen, i as Nat) {
                Option::None
            } else {
                lia_form_tree_ok(p, x, seen + (2 as Nat).pow(i as Nat))
            }
        }
        _ => Option::Some(seen),
    }
}

/// Accumulates `scale * term(p, i)` into `acc` via single-pass reverse topological sweep (O(|nodes| log_16 N)).
pub open(pub) ghost fn add_scaled_term(
    p: &LiaProblem,
    i: u32,
    scale: Int,
    acc: LinForm,
) -> LinForm {
    if scale == 0 {
        acc
    } else {
        let node_tier = radix_tier_for((i as Nat) + 1);
        let init_nw = add_node_weight(
            NodeWeights { node_tier, weights: GhostRadix::Empty, konst: acc.konst },
            i,
            scale,
        );
        sweep_node_weights(p, i, init_nw, acc.tier, acc.coefs)
    }
}

/// Records `mult * (term(lhs) - term(rhs) + offset)` directly into pending `NodeWeights` in O(log_16 N).
pub open(pub) ghost fn add_ineq_weight(
    lhs: u32,
    rhs: u32,
    offset: Int,
    mult: Int,
    nw: NodeWeights,
) -> NodeWeights {
    if mult <= 0 {
        nw
    } else {
        let nw1 = add_node_weight(nw, lhs, mult);
        let nw2 = add_node_weight(nw1, rhs, -mult);
        NodeWeights {
            node_tier: nw2.node_tier,
            weights: nw2.weights,
            konst: nw2.konst + mult * offset,
        }
    }
}

/// Walks formula node `i` recording inequality endpoint weights into `NodeWeights` in O(|formula| log_16 N).
pub open(pub) ghost fn accum_form_weights(
    p: &LiaProblem,
    i: u32,
    negate: bool,
    mults: &Radix<u64>,
    row_idx: u32,
    nw: NodeWeights,
) -> (NodeWeights, u32)
    decreases i
{
    match (lia_node_at(p, i), negate) {
        (Option::Some(LiaNode::And(x, y)), false) if x < i && y < i => {
            let (nw1, idx1) = accum_form_weights(p, x, false, mults, row_idx, nw);
            accum_form_weights(p, y, false, mults, idx1, nw1)
        }
        (Option::Some(LiaNode::Not(x)), neg) if x < i => {
            accum_form_weights(p, x, !neg, mults, row_idx, nw)
        }
        (Option::Some(LiaNode::Le(x, y)), false) if x < i && y < i => {
            let m = mult_at(mults, row_idx);
            (add_ineq_weight(x, y, 0, m, nw), row_idx.wrapping_add(1u32))
        }
        (Option::Some(LiaNode::Lt(x, y)), false) if x < i && y < i => {
            let m = mult_at(mults, row_idx);
            (add_ineq_weight(x, y, 1, m, nw), row_idx.wrapping_add(1u32))
        }
        (Option::Some(LiaNode::Eq(x, y)), false) if x < i && y < i => {
            let m_fwd = mult_at(mults, row_idx);
            let idx1 = row_idx.wrapping_add(1u32);
            let nw1 = add_ineq_weight(x, y, 0, m_fwd, nw);
            let m_rev = mult_at(mults, idx1);
            (add_ineq_weight(y, x, 0, m_rev, nw1), idx1.wrapping_add(1u32))
        }
        (Option::Some(LiaNode::Le(x, y)), true) if x < i && y < i => {
            let m = mult_at(mults, row_idx);
            (add_ineq_weight(y, x, 1, m, nw), row_idx.wrapping_add(1u32))
        }
        (Option::Some(LiaNode::Lt(x, y)), true) if x < i && y < i => {
            let m = mult_at(mults, row_idx);
            (add_ineq_weight(y, x, 0, m, nw), row_idx.wrapping_add(1u32))
        }
        _ => (nw, row_idx),
    }
}

/// Adds `mult * (term(lhs) - term(rhs) + offset)` to `acc` when `mult > 0`.
pub open(pub) ghost fn add_ineq_row(
    p: &LiaProblem,
    lhs: u32,
    rhs: u32,
    offset: Int,
    mult: Int,
    acc: LinForm,
) -> LinForm {
    if mult <= 0 {
        acc
    } else {
        let acc1 = add_scaled_term(p, lhs, mult, acc);
        let acc2 = add_scaled_term(p, rhs, -mult, acc1);
        LinForm {
            tier: acc2.tier,
            coefs: acc2.coefs,
            konst: acc2.konst + mult * offset,
        }
    }
}

/// Walks formula node `i` (asserted when `!negate`, negated when `negate`), consuming row
/// multipliers from `mults` starting at `row_idx` and returning `(updated_form, next_row_idx)`.
pub open(pub) ghost fn accum_form_rows(
    p: &LiaProblem,
    i: u32,
    negate: bool,
    mults: &Radix<u64>,
    row_idx: u32,
    acc: LinForm,
) -> (LinForm, u32)
    decreases i
{
    match (lia_node_at(p, i), negate) {
        (Option::Some(LiaNode::And(x, y)), false) if x < i && y < i => {
            let (acc1, idx1) = accum_form_rows(p, x, false, mults, row_idx, acc);
            accum_form_rows(p, y, false, mults, idx1, acc1)
        }
        (Option::Some(LiaNode::Not(x)), neg) if x < i => {
            accum_form_rows(p, x, !neg, mults, row_idx, acc)
        }
        (Option::Some(LiaNode::Le(x, y)), false) if x < i && y < i => {
            let m = mult_at(mults, row_idx);
            (add_ineq_row(p, x, y, 0, m, acc), row_idx.wrapping_add(1u32))
        }
        (Option::Some(LiaNode::Lt(x, y)), false) if x < i && y < i => {
            let m = mult_at(mults, row_idx);
            (add_ineq_row(p, x, y, 1, m, acc), row_idx.wrapping_add(1u32))
        }
        (Option::Some(LiaNode::Eq(x, y)), false) if x < i && y < i => {
            let m_fwd = mult_at(mults, row_idx);
            let idx1 = row_idx.wrapping_add(1u32);
            let acc1 = add_ineq_row(p, x, y, 0, m_fwd, acc);
            let m_rev = mult_at(mults, idx1);
            (add_ineq_row(p, y, x, 0, m_rev, acc1), idx1.wrapping_add(1u32))
        }
        (Option::Some(LiaNode::Le(x, y)), true) if x < i && y < i => {
            let m = mult_at(mults, row_idx);
            (add_ineq_row(p, y, x, 1, m, acc), row_idx.wrapping_add(1u32))
        }
        (Option::Some(LiaNode::Lt(x, y)), true) if x < i && y < i => {
            let m = mult_at(mults, row_idx);
            (add_ineq_row(p, y, x, 0, m, acc), row_idx.wrapping_add(1u32))
        }
        _ => (acc, row_idx),
    }
}

/// Checks a single Farkas refutation of `hyps && !(lhs <= rhs)` via one reverse topological sweep
/// (linear O(|nodes| log_16 N) even on arbitrary DAG diamonds).
pub open(pub) ghost fn check_le_refutation(
    d: &LiaProblem,
    mults: &Radix<u64>,
    lhs: u32,
    rhs: u32,
) -> bool {
    if lia_form_tree_ok(d, d.hyps, 0).is_none() {
        false
    } else {
        let max_ab = if lhs >= rhs { lhs } else { rhs };
        let max_node = if d.hyps >= max_ab { d.hyps } else { max_ab };
        let init_nw = NodeWeights {
            node_tier: radix_tier_for((max_node as Nat) + 1),
            weights: GhostRadix::Empty,
            konst: 0,
        };
        let (after_hyps, idx1) = accum_form_weights(d, d.hyps, false, mults, 0u32, init_nw);
        let m_goal = mult_at(mults, idx1);
        let all_nw = add_ineq_weight(rhs, lhs, 1, m_goal, after_hyps);
        let final_form = sweep_node_weights(
            d,
            max_node,
            all_nw,
            radix_tier_for(d.atoms as Nat),
            GhostRadix::Empty,
        );
        radix_all_zero(final_form.coefs) && final_form.konst > 0
    }
}

/// Checks a Farkas refutation of `hyps && !goal` via one reverse topological sweep (O(|nodes| log_16 N)).
pub open(pub) ghost fn check_form_refutation(d: &LiaProblem, mults: &Radix<u64>) -> bool {
    if lia_form_tree_ok(d, d.hyps, 0).is_none() || lia_form_tree_ok(d, d.goal, 0).is_none() {
        false
    } else {
        let max_node = if d.hyps >= d.goal { d.hyps } else { d.goal };
        let init_nw = NodeWeights {
            node_tier: radix_tier_for((max_node as Nat) + 1),
            weights: GhostRadix::Empty,
            konst: 0,
        };
        let (after_hyps, idx1) = accum_form_weights(d, d.hyps, false, mults, 0u32, init_nw);
        let (all_nw, _) = accum_form_weights(d, d.goal, true, mults, idx1, after_hyps);
        let final_form = sweep_node_weights(
            d,
            max_node,
            all_nw,
            radix_tier_for(d.atoms as Nat),
            GhostRadix::Empty,
        );
        radix_all_zero(final_form.coefs) && final_form.konst > 0
    }
}

// ---- Soundness Helpers (Module-Private Ghost Specs & Laws) ------------------------------------------

/// Evaluates the inner product `sum_{a < n} coefs[a] * env[a]` over atom indices `0..n`.
ghost fn dot_range(coefs: GhostRadix<Int>, env: GhostRadix<Int>, n: Nat) -> Int
    decreases n
{
    if n == 0 {
        0
    } else {
        dot_range(coefs, env, n - 1) + radix_get_int(coefs, n - 1) * radix_get_int(env, n - 1)
    }
}

/// Evaluates affine form `f` at atom environment `env` over `0..atoms`.
ghost fn eval_lin(f: LinForm, env: GhostRadix<Int>, atoms: Nat) -> Int {
    dot_range(f.coefs, env, atoms) + f.konst
}

law radix_all_zero_get(r: GhostRadix<Int>, a: Nat)
    requires radix_all_zero(r)
    ensures radix_get_int(r, a) == 0
    decreases r
{
    match r {
        GhostRadix::Empty => by crush([radix_get_int, radix_get_empty]),
        GhostRadix::Leaf(v) => {
            if a == 0 {
                by crush([radix_all_zero, radix_get_int, radix_get_leaf_zero])
            } else {
                by crush([radix_get_int, radix_get_leaf_succ(v, a - 1)])
            }
        }
        GhostRadix::Node(
            _,
            c0, c1, c2, c3,
            c4, c5, c6, c7,
            c8, c9, c10, c11,
            c12, c13, c14, c15,
        ) => {
            let q = a / 16;
            radix_all_zero_get(c0, q);
            radix_all_zero_get(c1, q);
            radix_all_zero_get(c2, q);
            radix_all_zero_get(c3, q);
            radix_all_zero_get(c4, q);
            radix_all_zero_get(c5, q);
            radix_all_zero_get(c6, q);
            radix_all_zero_get(c7, q);
            radix_all_zero_get(c8, q);
            radix_all_zero_get(c9, q);
            radix_all_zero_get(c10, q);
            radix_all_zero_get(c11, q);
            radix_all_zero_get(c12, q);
            radix_all_zero_get(c13, q);
            radix_all_zero_get(c14, q);
            radix_all_zero_get(c15, q);
            by crush([radix_all_zero, radix_get_int, radix_get_node_eq])
        }
    }
}

law dot_range_all_zero(coefs: GhostRadix<Int>, env: GhostRadix<Int>, n: Nat)
    requires radix_all_zero(coefs)
    ensures dot_range(coefs, env, n) == 0
    decreases n
{
    if n == 0 {
        by crush([dot_range])
    } else {
        dot_range_all_zero(coefs, env, n - 1);
        radix_all_zero_get(coefs, n - 1);
        by crush([dot_range])
    }
}

law dot_range_empty(env: GhostRadix<Int>, n: Nat)
    ensures dot_range(GhostRadix::Empty, env, n) == 0
    by dot_range_all_zero(GhostRadix::Empty, env, n);

law dot_range_put_delta(
    tier: Nat,
    coefs: GhostRadix<Int>,
    env: GhostRadix<Int>,
    n: Nat,
    a: Nat,
    delta: Int,
)
    requires GhostRadix::bounded_tier(tier, coefs) && a < n && n <= (16 as Nat).pow(tier)
    ensures dot_range(
        coefs.put(tier, a, radix_get_int(coefs, a) + delta),
        env,
        n,
    ) == dot_range(coefs, env, n) + delta * radix_get_int(env, a)
    decreases n
{
    if a == n - 1 {
        dot_range_put_above(tier, coefs, env, n - 1, a, radix_get_int(coefs, a) + delta);
        radix_get_put_self(tier, coefs, a, radix_get_int(coefs, a) + delta);
        by crush([dot_range, radix_get_int, GhostRadix::put, int_add_mul])
    } else {
        dot_range_put_delta(tier, coefs, env, n - 1, a, delta);
        radix_get_put_ne(tier, coefs, a, n - 1, radix_get_int(coefs, a) + delta);
        by crush([dot_range, radix_get_int, GhostRadix::put])
    }
}

law dot_range_put_above(
    tier: Nat,
    coefs: GhostRadix<Int>,
    env: GhostRadix<Int>,
    n: Nat,
    a: Nat,
    val: Int,
)
    requires GhostRadix::bounded_tier(tier, coefs) && n <= a && a < (16 as Nat).pow(tier)
    ensures dot_range(coefs.put(tier, a, val), env, n) == dot_range(coefs, env, n)
    decreases n
{
    if n == 0 {
        by crush([dot_range])
    } else {
        dot_range_put_above(tier, coefs, env, n - 1, a, val);
        radix_get_put_ne(tier, coefs, a, n - 1, val);
        by crush([dot_range, radix_get_int, GhostRadix::put])
    }
}

law add_scaled_term_sound(
    p: LiaProblem,
    i: u32,
    scale: Int,
    acc: LinForm,
    env: GhostRadix<Int>,
)
    requires acc.tier == radix_tier_for(p.atoms as Nat)
        && GhostRadix::bounded_tier(acc.tier, acc.coefs)
    ensures {
        let out = add_scaled_term(&p, i, scale, acc);
        out.tier == acc.tier
            && GhostRadix::bounded_tier(out.tier, out.coefs)
            && eval_lin(out, env, p.atoms as Nat)
                == eval_lin(acc, env, p.atoms as Nat) + scale * lia_term(&p, i, &env)
    }
    decreases i
{
    if scale == 0 {
        by crush([add_scaled_term, eval_lin])
    } else {
        match lia_node_at(&p, i) {
            Option::Some(LiaNode::Atom(a)) if a < p.atoms => {
                radix_le_pow_tier_for(p.atoms as Nat);
                radix_bounded_tier_put(
                    acc.tier,
                    acc.coefs,
                    a as Nat,
                    radix_get_int(acc.coefs, a as Nat) + scale,
                );
                dot_range_put_delta(acc.tier, acc.coefs, env, p.atoms as Nat, a as Nat, scale);
                by crush([add_scaled_term, lia_term, eval_lin, GhostRadix::put])
            }
            Option::Some(LiaNode::Lit(_)) => {
                by crush([add_scaled_term, lia_term, eval_lin])
            }
            Option::Some(LiaNode::Neg(x)) if x < i => {
                add_scaled_term_sound(p, x, -scale, acc, env);
                by crush([add_scaled_term, lia_term, eval_lin])
            }
            Option::Some(LiaNode::Add(x, y)) if x < i && y < i => {
                let acc1 = add_scaled_term(&p, x, scale, acc);
                add_scaled_term_sound(p, x, scale, acc, env);
                add_scaled_term_sound(p, y, scale, acc1, env);
                by crush([add_scaled_term, lia_term, eval_lin, Int::mul_add])
            }
            Option::Some(LiaNode::Sub(x, y)) if x < i && y < i => {
                let acc1 = add_scaled_term(&p, x, scale, acc);
                add_scaled_term_sound(p, x, scale, acc, env);
                add_scaled_term_sound(p, y, -scale, acc1, env);
                by crush([add_scaled_term, lia_term, eval_lin, Int::mul_add])
            }
            Option::Some(LiaNode::Scale(k, x)) if x < i => {
                add_scaled_term_sound(p, x, scale * (k as Int), acc, env);
                by crush([add_scaled_term, lia_term, eval_lin, Int::mul_assoc])
            }
            _ => by crush([add_scaled_term, lia_term, eval_lin]),
        }
    }
}

law add_ineq_row_sound(
    p: LiaProblem,
    lhs: u32,
    rhs: u32,
    offset: Int,
    mult: Int,
    acc: LinForm,
    env: GhostRadix<Int>,
)
    requires acc.tier == radix_tier_for(p.atoms as Nat)
        && GhostRadix::bounded_tier(acc.tier, acc.coefs)
        && lia_term(&p, lhs, &env) - lia_term(&p, rhs, &env) + offset <= 0
    ensures {
        let out = add_ineq_row(&p, lhs, rhs, offset, mult, acc);
        out.tier == acc.tier
            && GhostRadix::bounded_tier(out.tier, out.coefs)
            && eval_lin(out, env, p.atoms as Nat) <= eval_lin(acc, env, p.atoms as Nat)
    }
{
    if mult <= 0 {
        by crush([add_ineq_row, eval_lin])
    } else {
        let acc1 = add_scaled_term(&p, lhs, mult, acc);
        add_scaled_term_sound(p, lhs, mult, acc, env);
        add_scaled_term_sound(p, rhs, -mult, acc1, env);
        int_mul_nonpos_of_nonneg_of_nonpos(
            mult,
            lia_term(&p, lhs, &env) - lia_term(&p, rhs, &env) + offset,
        );
        by crush([add_ineq_row, eval_lin, Int::mul_add])
    }
}

law accum_form_rows_sound(
    p: LiaProblem,
    i: u32,
    negate: bool,
    mults: Radix<u64>,
    row_idx: u32,
    acc: LinForm,
    env: GhostRadix<Int>,
)
    requires acc.tier == radix_tier_for(p.atoms as Nat)
        && GhostRadix::bounded_tier(acc.tier, acc.coefs)
        && lia_form(&p, i, &env) != negate
    ensures {
        let (out, _) = accum_form_rows(&p, i, negate, &mults, row_idx, acc);
        out.tier == acc.tier
            && GhostRadix::bounded_tier(out.tier, out.coefs)
            && eval_lin(out, env, p.atoms as Nat) <= eval_lin(acc, env, p.atoms as Nat)
    }
    decreases i
{
    match (lia_node_at(&p, i), negate) {
        (Option::Some(LiaNode::And(x, y)), false) if x < i && y < i => {
            let (acc1, idx1) = accum_form_rows(&p, x, false, &mults, row_idx, acc);
            accum_form_rows_sound(p, x, false, mults, row_idx, acc, env);
            accum_form_rows_sound(p, y, false, mults, idx1, acc1, env);
            by crush([accum_form_rows, lia_form])
        }
        (Option::Some(LiaNode::Not(x)), neg) if x < i => {
            accum_form_rows_sound(p, x, !neg, mults, row_idx, acc, env);
            by crush([accum_form_rows, lia_form])
        }
        (Option::Some(LiaNode::Le(x, y)), false) if x < i && y < i => {
            add_ineq_row_sound(p, x, y, 0, mult_at(&mults, row_idx), acc, env);
            by crush([accum_form_rows, lia_form])
        }
        (Option::Some(LiaNode::Lt(x, y)), false) if x < i && y < i => {
            add_ineq_row_sound(p, x, y, 1, mult_at(&mults, row_idx), acc, env);
            by crush([accum_form_rows, lia_form])
        }
        (Option::Some(LiaNode::Eq(x, y)), false) if x < i && y < i => {
            let m_fwd = mult_at(&mults, row_idx);
            let idx1 = row_idx.wrapping_add(1u32);
            let acc1 = add_ineq_row(&p, x, y, 0, m_fwd, acc);
            add_ineq_row_sound(p, x, y, 0, m_fwd, acc, env);
            add_ineq_row_sound(p, y, x, 0, mult_at(&mults, idx1), acc1, env);
            by crush([accum_form_rows, lia_form])
        }
        (Option::Some(LiaNode::Le(x, y)), true) if x < i && y < i => {
            add_ineq_row_sound(p, y, x, 1, mult_at(&mults, row_idx), acc, env);
            by crush([accum_form_rows, lia_form])
        }
        (Option::Some(LiaNode::Lt(x, y)), true) if x < i && y < i => {
            add_ineq_row_sound(p, y, x, 0, mult_at(&mults, row_idx), acc, env);
            by crush([accum_form_rows, lia_form])
        }
        _ => by crush([accum_form_rows]),
    }
}

/// Weighted sum `sum_{j <= k} weights[j] * lia_term(p, j, env)`.
ghost fn eval_node_weights(
    p: LiaProblem,
    weights: GhostRadix<Int>,
    env: GhostRadix<Int>,
    k: u32,
) -> Int
    decreases k
{
    let term_k = radix_get_int(weights, k as Nat) * lia_term(&p, k, &env);
    if k == 0u32 {
        term_k
    } else {
        eval_node_weights(p, weights, env, k - 1u32) + term_k
    }
}

law sweep_node_weights_sound(
    p: LiaProblem,
    k: u32,
    nw: NodeWeights,
    atom_tier: Nat,
    coefs: GhostRadix<Int>,
    env: GhostRadix<Int>,
)
    requires GhostRadix::bounded_tier(nw.node_tier, nw.weights)
        && ((k as Nat) + 1) <= (16 as Nat).pow(nw.node_tier)
        && GhostRadix::bounded_tier(atom_tier, coefs)
        && (p.atoms as Nat) <= (16 as Nat).pow(atom_tier)
    ensures {
        let out = sweep_node_weights(&p, k, nw, atom_tier, coefs);
        GhostRadix::bounded_tier(atom_tier, out.coefs)
            && eval_lin(out, env, p.atoms as Nat)
                == eval_node_weights(p, nw.weights, env, k)
                    + dot_range(coefs, env, p.atoms as Nat)
                    + nw.konst
    }
    decreases k
{
    if k == 0u32 {
        by crush([
            sweep_node_weights, eval_node_weights, eval_lin, add_node_weight,
            lia_term, dot_range_put_delta, radix_bounded_tier_put,
        ])
    } else {
        let w = radix_get_int(nw.weights, k as Nat);
        let (next_nw, next_coefs) = if w == 0 {
            (nw, coefs)
        } else {
            match lia_node_at(&p, k) {
                Option::Some(LiaNode::Atom(a)) if a < p.atoms => {
                    let cur = radix_get_int(coefs, a as Nat);
                    (nw, coefs.put(atom_tier, a as Nat, cur + w))
                }
                Option::Some(LiaNode::Lit(c)) => (
                    NodeWeights {
                        node_tier: nw.node_tier,
                        weights: nw.weights,
                        konst: nw.konst + w * (c as Int),
                    },
                    coefs,
                ),
                Option::Some(LiaNode::Neg(x)) if x < k => (add_node_weight(nw, x, -w), coefs),
                Option::Some(LiaNode::Add(x, y)) if x < k && y < k => {
                    (add_node_weight(add_node_weight(nw, x, w), y, w), coefs)
                }
                Option::Some(LiaNode::Sub(x, y)) if x < k && y < k => {
                    (add_node_weight(add_node_weight(nw, x, w), y, -w), coefs)
                }
                Option::Some(LiaNode::Scale(c, x)) if x < k => {
                    (add_node_weight(nw, x, w * (c as Int)), coefs)
                }
                _ => (nw, coefs),
            }
        };
        sweep_node_weights_sound(p, k - 1u32, next_nw, atom_tier, next_coefs, env);
        by crush([
            sweep_node_weights, eval_node_weights, eval_lin, add_node_weight,
            lia_term, dot_range_put_delta, radix_bounded_tier_put,
        ])
    }
}

law check_le_refutation_sound(
    d: LiaProblem,
    mults: Radix<u64>,
    lhs: u32,
    rhs: u32,
    env: GhostRadix<Int>,
)
    requires check_le_refutation(&d, &mults, lhs, rhs)
        && lia_form(&d, d.hyps, &env)
    ensures lia_term(&d, lhs, &env) <= lia_term(&d, rhs, &env)
{
    if lia_term(&d, lhs, &env) > lia_term(&d, rhs, &env) {
        let max_ab = if lhs >= rhs { lhs } else { rhs };
        let max_node = if d.hyps >= max_ab { d.hyps } else { max_ab };
        let atom_tier = radix_tier_for(d.atoms as Nat);
        let node_tier = radix_tier_for((max_node as Nat) + 1);
        let init_nw = NodeWeights { node_tier, weights: GhostRadix::Empty, konst: 0 };
        radix_bounded_tier_empty::<Int>(atom_tier);
        radix_bounded_tier_empty::<Int>(node_tier);
        radix_le_pow_tier_for(d.atoms as Nat);
        radix_le_pow_tier_for((max_node as Nat) + 1);
        dot_range_empty(env, d.atoms as Nat);
        let (after_hyps, idx1) = accum_form_weights(&d, d.hyps, false, &mults, 0u32, init_nw);
        let m_goal = mult_at(&mults, idx1);
        let all_nw = add_ineq_weight(rhs, lhs, 1, m_goal, after_hyps);
        let final_form = sweep_node_weights(&d, max_node, all_nw, atom_tier, GhostRadix::Empty);
        sweep_node_weights_sound(d, max_node, all_nw, atom_tier, GhostRadix::Empty, env);
        dot_range_all_zero(final_form.coefs, env, d.atoms as Nat);
        by crush([
            check_le_refutation, accum_form_weights, add_ineq_weight, add_node_weight,
            eval_node_weights, eval_lin, lia_form,
        ])
    } else {
        by lia
    }
}

// ---- `Lia` Implementation of `door::api::Reflect` ---------------------------------------------------

/// Reflective linear integer arithmetic decision procedure (`by lia`).
pub struct Lia;

impl Reflect for Lia {
    type Data = LiaProblem;
    type Cert = FarkasCert;
    ghost type Env = GhostRadix<Int>;

    /// Under any atom valuation `env`, `d.hyps` implies `d.goal`.
    open(pub) ghost fn denote(d: &LiaProblem, env: &GhostRadix<Int>) -> Prop {
        lia_form(d, d.hyps, env) ==> lia_form(d, d.goal, env)
    }

    /// Total Farkas certificate verifier: accumulates weighted hypothesis and negated-goal
    /// rows into a 16-way `Radix<Int>` and checks full variable cancellation with `konst >= 1`.
    open(pub) ghost fn check(d: &LiaProblem, c: &FarkasCert) -> bool {
        match lia_node_at(d, d.goal) {
            Option::Some(LiaNode::Eq(x, y)) if x < d.goal && y < d.goal => {
                check_le_refutation(d, &c.mults, x, y)
                    && check_le_refutation(d, &c.eq_rev_mults, y, x)
            }
            _ => check_form_refutation(d, &c.mults),
        }
    }

    law sound(d, c, env) {
        if lia_form(&d, d.hyps, &env) && !lia_form(&d, d.goal, &env) {
            match lia_node_at(&d, d.goal) {
                Option::Some(LiaNode::Eq(x, y)) if x < d.goal && y < d.goal => {
                    check_le_refutation_sound(d, c.mults, x, y, env);
                    check_le_refutation_sound(d, c.eq_rev_mults, y, x, env);
                    by crush([ok, Lia::check, Lia::denote, lia_form])
                }
                _ => {
                    let max_node = if d.hyps >= d.goal { d.hyps } else { d.goal };
                    let atom_tier = radix_tier_for(d.atoms as Nat);
                    let node_tier = radix_tier_for((max_node as Nat) + 1);
                    let init_nw = NodeWeights { node_tier, weights: GhostRadix::Empty, konst: 0 };
                    radix_bounded_tier_empty::<Int>(atom_tier);
                    radix_bounded_tier_empty::<Int>(node_tier);
                    radix_le_pow_tier_for(d.atoms as Nat);
                    radix_le_pow_tier_for((max_node as Nat) + 1);
                    dot_range_empty(env, d.atoms as Nat);
                    let (after_hyps, idx1) =
                        accum_form_weights(&d, d.hyps, false, &c.mults, 0u32, init_nw);
                    let (all_nw, _) =
                        accum_form_weights(&d, d.goal, true, &c.mults, idx1, after_hyps);
                    let final_form =
                        sweep_node_weights(&d, max_node, all_nw, atom_tier, GhostRadix::Empty);
                    sweep_node_weights_sound(d, max_node, all_nw, atom_tier, GhostRadix::Empty, env);
                    dot_range_all_zero(final_form.coefs, env, d.atoms as Nat);
                    by crush([
                        ok, Lia::check, check_form_refutation, accum_form_weights,
                        add_ineq_weight, add_node_weight, eval_node_weights, eval_lin, Lia::denote,
                    ])
                }
            }
        } else {
            by crush([Lia::denote])
        }
    }
}

/// `radix_all_zero` accepts `GhostRadix::Empty`.
#[simp]
pub law radix_all_zero_empty()
    ensures radix_all_zero(GhostRadix::Empty)
    by simp([radix_all_zero]);
