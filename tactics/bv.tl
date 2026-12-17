//! Reflective fixed-width bit-vector tactic (`bv`) (`tactics/bv.tl`).
//!
//! Implements the L8 reflective fixed-width bit-vector decision procedure:
//! - Reifies fixed-width machine-integer (`u8..u64`, `usize`, `i8..i64`, `isize`) bitwise,
//!   wrapping arithmetic, shift, extension/truncation, and word-typed comparison goals
//!   into `tactics::reflect::bv_check::BvProblem` (`Radix<BvNode>` and `Radix<u32>`).
//! - Selects among the three sound certificate modes of `tactics::reflect::bv_check::Bv`:
//!   1. `BvCert::Bitwise`: O(2^a * w) per-bit truth-table check for arbitrary-width (`W8..W64`)
//!      purely bitwise equalities (`<= MAX_BV_BITWISE_ATOMS` atoms).
//!   2. `BvCert::Exhaustive`: pure kernel-reduced bit-blasting for small domains
//!      (`num_atoms * atom_bits <= MAX_BV_EXHAUSTIVE_BITS` == 12 bits, `<= 4096` states).
//!   3. `BvCert::Proof(BvProof)`: bottom-up algebraic & bitwise normalization proof DAG for
//!      arbitrary-width shifts, masks, wrapping arithmetic, and comparisons (`MulPow2IsShl`,
//!      `BitAndLeLeft`/`Right`, `LshrLe`, commutativity, constant folding, congruence).
//! - Never uses `bv_decide` or `Lean.ofReduceBool` (strict `{propext, Quot.sound}` axiom budget),
//!   pre-evaluates `Bv::check` via `door::reflect::eval_check::<Bv>`, and closes via
//!   `door::reflect::close::<Bv>` under a deterministic `10^6` `Steps` budget.

use crate::reflect::bv_check::{
    Bv, BvCert, BvNode, BvProblem, BvProof, BvStep, MAX_BV_BITWISE_ATOMS, MAX_BV_EXHAUSTIVE_BITS,
};
use crate::reify::reify_bv;
use door::{FVarId, Goal, Hint, Prover, TacFail, TacResult, TermId, reflect};
use ir::dialect::{Radix, W};
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use std::alloc::alloc::Alloc;
use std::alloc::hashmap::HashMap;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::effect::{Steps, Trace};
use tactics_api::attrs::simp;

// ---- Budget & Proof-Search Constants ----------------------------------------------------------------

/// Default deterministic `Steps` budget for `bv` (`10^6` steps).
pub const BV_STEP_BUDGET: u64 = 1_000_000u64;

/// Maximum algebraic/bitwise proof-DAG steps synthesized inside `BvCert::Proof`.
pub const BV_MAX_PROOF_STEPS: u32 = 4096u32;

/// Structured `Trace::emit` tag recorded when `bv` starts reifying a bit-vector goal.
pub const TRACE_BV_START: u32 = 0x4256_0001u32;

/// Structured `Trace::emit` tag recorded when `bv` closes a goal via `reflect::close::<Bv>`.
pub const TRACE_BV_CLOSED: u32 = 0x4256_0002u32;

// ---- Strategy & Configuration Types -----------------------------------------------------------------

/// Certificate-mode selection policy for `tactics::bv`.
pub enum BvStrategy {
    /// Automatically prefer `Bitwise` (arbitrary-width pure bitwise) -> `Exhaustive` (small domain
    /// `<= 12` total input bits) -> `Proof` (bottom-up algebraic/bitwise proof DAG).
    Auto,
    /// Restrict certificate synthesis strictly to `BvCert::Exhaustive`.
    ExhaustiveOnly,
    /// Restrict certificate synthesis strictly to `BvCert::Bitwise`.
    BitwiseOnly,
    /// Restrict certificate synthesis strictly to `BvCert::Proof(BvProof)`.
    ProofDagOnly,
}

impl Copy for BvStrategy {
    open(pub) fn copy(&self) -> (r: BvStrategy)
        ensures r == *self
    {
        match self {
            BvStrategy::Auto => BvStrategy::Auto,
            BvStrategy::ExhaustiveOnly => BvStrategy::ExhaustiveOnly,
            BvStrategy::BitwiseOnly => BvStrategy::BitwiseOnly,
            BvStrategy::ProofDagOnly => BvStrategy::ProofDagOnly,
        }
    }
}

impl Clone for BvStrategy {
    open(pub) fn clone(&self) -> (c: BvStrategy)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for BvStrategy {
    open(pub) fn eq(&self, other: &BvStrategy) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (BvStrategy::Auto, BvStrategy::Auto)
            | (BvStrategy::ExhaustiveOnly, BvStrategy::ExhaustiveOnly)
            | (BvStrategy::BitwiseOnly, BvStrategy::BitwiseOnly)
            | (BvStrategy::ProofDagOnly, BvStrategy::ProofDagOnly) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([BvStrategy::eq]);
}

/// Configuration controlling `bv` certificate synthesis and `KernelView` pre-evaluation.
pub struct BvConfig {
    /// Deterministic `Steps` cap allocated to `bv` (`BV_STEP_BUDGET == 10^6`).
    pub step_budget: u64,
    /// Certificate mode selection strategy (`BvStrategy::Auto` by default).
    pub strategy: BvStrategy,
    /// Maximum proof-DAG steps emitted by `synthesize_bv_proof` (`BV_MAX_PROOF_STEPS`).
    pub max_proof_steps: u32,
    /// Whether to pre-evaluate `Bv::check(quote(prob), quote(cert))` via `reflect::eval_check::<Bv>`
    /// before closing.
    pub precheck_in_kernel: bool,
}

impl Copy for BvConfig {
    open(pub) fn copy(&self) -> (r: BvConfig)
        ensures r == *self
    {
        BvConfig {
            step_budget: self.step_budget,
            strategy: self.strategy.copy(),
            max_proof_steps: self.max_proof_steps,
            precheck_in_kernel: self.precheck_in_kernel,
        }
    }
}

impl Clone for BvConfig {
    open(pub) fn clone(&self) -> (c: BvConfig)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for BvConfig {
    open(pub) fn eq(&self, other: &BvConfig) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.step_budget == other.step_budget
            && self.strategy.eq(&other.strategy)
            && self.max_proof_steps == other.max_proof_steps
            && self.precheck_in_kernel == other.precheck_in_kernel
    }
    law eq_spec(a, b) by crush([BvConfig::eq, BvStrategy::eq_spec]);
}

impl BvConfig {
    /// Default configuration for `by bv` (`10^6` steps, `Auto` mode, kernel pre-check enabled).
    pub open(pub) fn default_bv() -> (cfg: BvConfig)
        ensures cfg.step_budget == BV_STEP_BUDGET
            && cfg.strategy == BvStrategy::Auto
            && cfg.max_proof_steps == BV_MAX_PROOF_STEPS
            && cfg.precheck_in_kernel
    {
        BvConfig {
            step_budget: BV_STEP_BUDGET,
            strategy: BvStrategy::Auto,
            max_proof_steps: BV_MAX_PROOF_STEPS,
            precheck_in_kernel: true,
        }
    }
}

/// Output of reifying a fixed-width bit-vector goal into `BvProblem` with domain classification.
pub struct ReifiedBv {
    /// Reified fixed-width bit-vector expression and formula DAG (`Bv::Data`).
    pub prob: BvProblem,
    /// Opaque machine-word atom terms corresponding to `BvNode::Atom(0 .. atom_count, _)`.
    pub atoms: Vec<TermId>,
    /// Local boolean hypothesis `FVarId`s corresponding to `prob.hyps[0 .. prob.hyp_count]`.
    pub hyps: Vec<FVarId>,
    /// Number of distinct bit-vector atoms referenced in `prob`.
    pub atom_count: u32,
    /// Maximum bit width (`8`, `16`, `32`, or `64`) among all atoms referenced in `prob`.
    pub max_atom_bits: u8,
    /// Whether `prob.goal` is an unconditional `BvNode::Eq(w, lhs, rhs)` over purely bitwise nodes
    /// (`Atom`, `Const`, `Not`, `And`, `Or`, `Xor`) eligible for `BvCert::Bitwise`.
    pub is_pure_bitwise_eq: bool,
}

impl Drop for ReifiedBv {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ReifiedBv {
            prob,
            atoms,
            hyps,
            atom_count: _,
            max_atom_bits: _,
            is_pure_bitwise_eq: _,
        } = self;
        let _ = (prob, atoms, hyps);
    }
}

// ---- Eligibility Predicates, Reification & Certificate Selection ------------------------------------

/// Checks (using overflow-safe checked arithmetic) whether `reified` fits inside
/// `BvCert::Exhaustive`'s small-domain bound (`atom_count * max_atom_bits <= MAX_BV_EXHAUSTIVE_BITS`).
pub open(pub) fn can_use_exhaustive(reified: &ReifiedBv) -> (ok: bool)
    ensures ok ==> reified.atom_count <= 255u32
{
    if reified.atom_count > 255u32 {
        return false;
    }
    match reified.atom_count.checked_mul(reified.max_atom_bits as u32) {
        Option::Some(total_bits) => total_bits <= (MAX_BV_EXHAUSTIVE_BITS as u32),
        Option::None => false,
    }
}

/// Checks whether `reified` is eligible for arbitrary-width per-bit truth-table verification via
/// `BvCert::Bitwise` (`is_pure_bitwise_eq`, zero hypotheses, `atom_count <= MAX_BV_BITWISE_ATOMS`).
pub open(pub) fn can_use_bitwise(reified: &ReifiedBv) -> (ok: bool)
    ensures ok ==> reified.atom_count <= (MAX_BV_BITWISE_ATOMS as u32)
{
    reified.is_pure_bitwise_eq
        && reified.prob.hyp_count == 0u32
        && reified.atom_count <= (MAX_BV_BITWISE_ATOMS as u32)
}

// ---- Internal Bit-Vector Width, Folding & Proof-DAG Synthesis Helpers -------------------------------

/// Masks `x` to the low `w.bits()` bits (matching `bv_check::bv_mask`).
fn exec_bv_mask(w: W, x: u64) -> u64 {
    match w {
        W::W8 => x & 0xffu64,
        W::W16 => x & 0xffffu64,
        W::W32 => x & 0xffff_ffffu64,
        W::W64 => x,
    }
}

/// Bitwise complement `~x & mask(w)` matching `bv_check::bv_not`.
fn exec_bv_not(w: W, x: u64) -> u64 {
    exec_bv_mask(w, !exec_bv_mask(w, x))
}

/// Wrapping two's-complement negation matching `bv_check::bv_neg`.
fn exec_bv_neg(w: W, x: u64) -> u64 {
    exec_bv_mask(w, exec_bv_mask(w, x).wrapping_neg())
}

/// Wrapping left shift `x << (k mod w.bits())` matching `bv_check::bv_shl`.
fn exec_bv_shl(w: W, x: u64, k: u64) -> u64 {
    let shift = u32::truncate(k % (w.bits() as u64));
    exec_bv_mask(w, exec_bv_mask(w, x).wrapping_shl(shift))
}

/// Wrapping logical right shift `x >> (k mod w.bits())` matching `bv_check::bv_lshr`.
fn exec_bv_lshr(w: W, x: u64, k: u64) -> u64 {
    let shift = u32::truncate(k % (w.bits() as u64));
    exec_bv_mask(w, x).wrapping_shr(shift)
}

/// Wrapping arithmetic right shift matching `bv_check::bv_ashr`.
fn exec_bv_ashr(w: W, x: u64, k: u64) -> u64 {
    let bits = w.bits();
    let shift = u32::truncate(k % (bits as u64));
    let mx = exec_bv_mask(w, x);
    let q = mx.wrapping_shr(shift);
    let sign_bit = 1u64.wrapping_shl(bits - 1u32);
    if shift == 0u32 || (mx & sign_bit) == 0u64 {
        q
    } else {
        let keep = bits - shift;
        let keep_mask = if keep >= 64u32 {
            u64::MAX
        } else {
            1u64.wrapping_shl(keep).wrapping_sub(1u64)
        };
        let fill = exec_bv_mask(w, !keep_mask);
        q | fill
    }
}

/// Checks whether `i` is guaranteed to produce a `w`-masked value (matching `bv_check::bv_node_has_width`).
fn exec_node_has_width(prob: &BvProblem, i: u32, w: W) -> bool {
    match prob.nodes.get(i as usize).copied() {
        Option::Some(BvNode::Atom(_, wn)) => wn.eq(&w),
        Option::Some(BvNode::Const(_, wn)) => wn.eq(&w),
        Option::Some(BvNode::Not(wn, _)) => wn.eq(&w),
        Option::Some(BvNode::Neg(wn, _)) => wn.eq(&w),
        Option::Some(BvNode::Add(wn, _, _)) => wn.eq(&w),
        Option::Some(BvNode::Sub(wn, _, _)) => wn.eq(&w),
        Option::Some(BvNode::Mul(wn, _, _)) => wn.eq(&w),
        Option::Some(BvNode::And(wn, _, _)) => wn.eq(&w),
        Option::Some(BvNode::Or(wn, _, _)) => wn.eq(&w),
        Option::Some(BvNode::Xor(wn, _, _)) => wn.eq(&w),
        Option::Some(BvNode::Shl(wn, _, _)) => wn.eq(&w),
        Option::Some(BvNode::Lshr(wn, _, _)) => wn.eq(&w),
        Option::Some(BvNode::Ashr(wn, _, _)) => wn.eq(&w),
        Option::Some(BvNode::Zext(wn, _)) => wn.eq(&w),
        Option::Some(BvNode::Trunc(wn, _)) => wn.eq(&w),
        _ => false,
    }
}

/// Checks whether word node `i` is purely bitwise at width `w` with all atoms `< atom_count`.
fn exec_is_pure_bitwise(prob: &BvProblem, i: u32, w: W, atom_count: u32) -> bool
    decreases i
{
    match prob.nodes.get(i as usize).copied() {
        Option::Some(BvNode::Atom(a, wn)) => wn.eq(&w) && a < atom_count,
        Option::Some(BvNode::Const(_, wn)) => wn.eq(&w),
        Option::Some(BvNode::Not(wn, x)) if x < i => {
            wn.eq(&w) && exec_is_pure_bitwise(prob, x, w, atom_count)
        }
        Option::Some(BvNode::And(wn, x, y)) if x < i && y < i => {
            wn.eq(&w)
                && exec_is_pure_bitwise(prob, x, w, atom_count)
                && exec_is_pure_bitwise(prob, y, w, atom_count)
        }
        Option::Some(BvNode::Or(wn, x, y)) if x < i && y < i => {
            wn.eq(&w)
                && exec_is_pure_bitwise(prob, x, w, atom_count)
                && exec_is_pure_bitwise(prob, y, w, atom_count)
        }
        Option::Some(BvNode::Xor(wn, x, y)) if x < i && y < i => {
            wn.eq(&w)
                && exec_is_pure_bitwise(prob, x, w, atom_count)
                && exec_is_pure_bitwise(prob, y, w, atom_count)
        }
        _ => false,
    }
}

/// Reifies fixed-width machine-integer terms, bitwise ops, shifts, and word-typed comparisons
/// from `g` and optional explicit `hints` (such as `open` definitions in
/// `by bv([WrapSum::op])`) into `ReifiedBv`.
pub fn reify_bv_goal(g: &Goal, hints: &[Hint]) -> (r: Result<ReifiedBv, TacFail>) with Prover
    ensures true
{
    Steps::tick(1u64);
    let raw = reify_bv(g, hints)?;
    let atom_count = u32::narrow(raw.atoms.len());
    let mut max_atom_bits: u8 = 0u8;
    let mut i: usize = 0usize;
    while i < raw.atom_widths.len()
        invariant i <= raw.atom_widths.len()
        decreases raw.atom_widths.len() - i
    {
        let bits = u8::narrow(raw.atom_widths[i].copy().bits());
        if bits > max_atom_bits {
            max_atom_bits = bits;
        }
        i += 1usize;
    }

    let is_pure_bitwise_eq = if raw.prob.hyp_count == 0u32 {
        match raw.prob.nodes.get(raw.prob.goal as usize).copied() {
            Option::Some(BvNode::Eq(w, lhs, rhs)) if lhs < raw.prob.goal && rhs < raw.prob.goal => {
                exec_is_pure_bitwise(&raw.prob, lhs, w.copy(), atom_count)
                    && exec_is_pure_bitwise(&raw.prob, rhs, w, atom_count)
            }
            _ => false,
        }
    } else {
        false
    };

    Result::Ok(ReifiedBv {
        prob: raw.prob,
        atoms: raw.atoms,
        hyps: raw.hyps,
        atom_count,
        max_atom_bits,
        is_pure_bitwise_eq,
    })
}

/// Checks whether closed sub-DAG `i` is tree-shaped (no shared non-leaf nodes, matching
/// `bv_check::bv_is_closed` and `bv_check::bv_tree_only_check`).
fn exec_closed_tree_walk(prob: &BvProblem, i: u32, seen: &mut Vec<bool>) -> bool
    decreases i
{
    match prob.nodes.get(i as usize).copied() {
        Option::Some(BvNode::Const(_, _)) => true,
        Option::Some(BvNode::Not(_, x))
        | Option::Some(BvNode::Neg(_, x))
        | Option::Some(BvNode::Zext(_, x))
        | Option::Some(BvNode::Trunc(_, x)) if x < i => {
            if (i as usize) >= seen.len() || seen[i as usize] {
                false
            } else {
                seen.update(i as usize, |b| {
                    *b = true;
                });
                exec_closed_tree_walk(prob, x, seen)
            }
        }
        Option::Some(BvNode::Add(_, x, y))
        | Option::Some(BvNode::Sub(_, x, y))
        | Option::Some(BvNode::Mul(_, x, y))
        | Option::Some(BvNode::And(_, x, y))
        | Option::Some(BvNode::Or(_, x, y))
        | Option::Some(BvNode::Xor(_, x, y))
        | Option::Some(BvNode::Shl(_, x, y))
        | Option::Some(BvNode::Lshr(_, x, y))
        | Option::Some(BvNode::Ashr(_, x, y)) if x < i && y < i => {
            if (i as usize) >= seen.len() || seen[i as usize] {
                false
            } else {
                seen.update(i as usize, |b| {
                    *b = true;
                });
                exec_closed_tree_walk(prob, x, seen) && exec_closed_tree_walk(prob, y, seen)
            }
        }
        _ => false,
    }
}

/// Evaluates a closed word node `i` matching `bv_check::bv_val_packed(prob, i, 0, 1)`.
fn exec_eval_closed_word(prob: &BvProblem, i: u32) -> u64
    decreases i
{
    match prob.nodes.get(i as usize).copied() {
        Option::Some(BvNode::Const(k, w)) => exec_bv_mask(w, k),
        Option::Some(BvNode::Not(w, x)) if x < i => exec_bv_not(w, exec_eval_closed_word(prob, x)),
        Option::Some(BvNode::Neg(w, x)) if x < i => exec_bv_neg(w, exec_eval_closed_word(prob, x)),
        Option::Some(BvNode::Add(w, x, y)) if x < i && y < i => exec_bv_mask(
            w,
            exec_bv_mask(w, exec_eval_closed_word(prob, x))
                .wrapping_add(exec_bv_mask(w, exec_eval_closed_word(prob, y))),
        ),
        Option::Some(BvNode::Sub(w, x, y)) if x < i && y < i => exec_bv_mask(
            w,
            exec_bv_mask(w, exec_eval_closed_word(prob, x))
                .wrapping_sub(exec_bv_mask(w, exec_eval_closed_word(prob, y))),
        ),
        Option::Some(BvNode::Mul(w, x, y)) if x < i && y < i => exec_bv_mask(
            w,
            exec_bv_mask(w, exec_eval_closed_word(prob, x))
                .wrapping_mul(exec_bv_mask(w, exec_eval_closed_word(prob, y))),
        ),
        Option::Some(BvNode::And(w, x, y)) if x < i && y < i => {
            exec_bv_mask(w, exec_eval_closed_word(prob, x))
                & exec_bv_mask(w, exec_eval_closed_word(prob, y))
        }
        Option::Some(BvNode::Or(w, x, y)) if x < i && y < i => {
            exec_bv_mask(w, exec_eval_closed_word(prob, x))
                | exec_bv_mask(w, exec_eval_closed_word(prob, y))
        }
        Option::Some(BvNode::Xor(w, x, y)) if x < i && y < i => {
            exec_bv_mask(w, exec_eval_closed_word(prob, x))
                ^ exec_bv_mask(w, exec_eval_closed_word(prob, y))
        }
        Option::Some(BvNode::Shl(w, x, k)) if x < i && k < i => {
            exec_bv_shl(w, exec_eval_closed_word(prob, x), exec_eval_closed_word(prob, k))
        }
        Option::Some(BvNode::Lshr(w, x, k)) if x < i && k < i => {
            exec_bv_lshr(w, exec_eval_closed_word(prob, x), exec_eval_closed_word(prob, k))
        }
        Option::Some(BvNode::Ashr(w, x, k)) if x < i && k < i => {
            exec_bv_ashr(w, exec_eval_closed_word(prob, x), exec_eval_closed_word(prob, k))
        }
        Option::Some(BvNode::Zext(w_to, x)) if x < i => {
            exec_bv_mask(w_to, exec_eval_closed_word(prob, x))
        }
        Option::Some(BvNode::Trunc(w_to, x)) if x < i => {
            exec_bv_mask(w_to, exec_eval_closed_word(prob, x))
        }
        _ => 0u64,
    }
}

/// Incremental builder for a topological `BvProof` DAG with fact deduplication.
struct BvProofBuilder {
    steps: Vec<BvStep>,
    word_eqs: HashMap<(u32, u32), u32>,
    word_eq_list: Vec<(u32, u32, u32)>,
    prop_trues: HashMap<u32, u32>,
    max_steps: u32,
}

impl Drop for BvProofBuilder {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let BvProofBuilder {
            steps,
            word_eqs,
            word_eq_list,
            prop_trues,
            max_steps: _,
        } = self;
        let _ = (steps, word_eqs, word_eq_list, prop_trues);
    }
}

impl BvProofBuilder {
    fn new(max_steps: u32) -> BvProofBuilder {
        BvProofBuilder {
            steps: Vec::new(),
            word_eqs: HashMap::new(),
            word_eq_list: Vec::new(),
            prop_trues: HashMap::new(),
            max_steps,
        }
    }

    fn has_room(&self) -> bool {
        self.steps.len() < (self.max_steps as usize) && self.steps.len() < (u32::MAX as usize)
    }

    fn record_word_eq(&mut self, a: u32, b: u32, step: BvStep) -> Option<u32> with Steps + Alloc {
        if let Option::Some(existing) = self.word_eqs.get(&(a, b)) {
            return Option::Some(*existing);
        }
        if !self.has_room() {
            return Option::None;
        }
        Steps::tick(1u64);
        let idx = u32::narrow(self.steps.len());
        self.steps.push(step);
        let _ = self.word_eqs.insert((a, b), idx);
        self.word_eq_list.push((a, b, idx));
        Option::Some(idx)
    }

    fn record_prop_true(&mut self, u: u32, step: BvStep) -> Option<u32> with Steps + Alloc {
        if let Option::Some(existing) = self.prop_trues.get(&u) {
            return Option::Some(*existing);
        }
        if !self.has_room() {
            return Option::None;
        }
        Steps::tick(1u64);
        let idx = u32::narrow(self.steps.len());
        self.steps.push(step);
        let _ = self.prop_trues.insert(u, idx);
        Option::Some(idx)
    }

    fn ensure_word_eq_or_refl(&mut self, a: u32, b: u32) -> Option<u32> with Steps + Alloc {
        if a == b {
            self.record_word_eq(a, a, BvStep::Refl(a))
        } else {
            match self.word_eqs.get(&(a, b)) {
                Option::Some(s) => Option::Some(*s),
                Option::None => Option::None,
            }
        }
    }
}

/// Checks whether two unary word nodes have the same operator and width (`Cong1` eligible).
fn same_unary_bv_op(n1: BvNode, n2: BvNode) -> Option<(u32, u32)> {
    match (n1, n2) {
        (BvNode::Not(w1, x1), BvNode::Not(w2, x2)) if w1.eq(&w2) => Option::Some((x1, x2)),
        (BvNode::Neg(w1, x1), BvNode::Neg(w2, x2)) if w1.eq(&w2) => Option::Some((x1, x2)),
        (BvNode::Zext(w1, x1), BvNode::Zext(w2, x2)) if w1.eq(&w2) => Option::Some((x1, x2)),
        (BvNode::Trunc(w1, x1), BvNode::Trunc(w2, x2)) if w1.eq(&w2) => Option::Some((x1, x2)),
        _ => Option::None,
    }
}

/// Checks whether two binary word nodes have the same operator and width (`Cong2` eligible).
fn same_binary_bv_op(n1: BvNode, n2: BvNode) -> Option<(u32, u32, u32, u32)> {
    match (n1, n2) {
        (BvNode::Add(w1, x1, y1), BvNode::Add(w2, x2, y2)) if w1.eq(&w2) => {
            Option::Some((x1, x2, y1, y2))
        }
        (BvNode::Sub(w1, x1, y1), BvNode::Sub(w2, x2, y2)) if w1.eq(&w2) => {
            Option::Some((x1, x2, y1, y2))
        }
        (BvNode::Mul(w1, x1, y1), BvNode::Mul(w2, x2, y2)) if w1.eq(&w2) => {
            Option::Some((x1, x2, y1, y2))
        }
        (BvNode::And(w1, x1, y1), BvNode::And(w2, x2, y2)) if w1.eq(&w2) => {
            Option::Some((x1, x2, y1, y2))
        }
        (BvNode::Or(w1, x1, y1), BvNode::Or(w2, x2, y2)) if w1.eq(&w2) => {
            Option::Some((x1, x2, y1, y2))
        }
        (BvNode::Xor(w1, x1, y1), BvNode::Xor(w2, x2, y2)) if w1.eq(&w2) => {
            Option::Some((x1, x2, y1, y2))
        }
        (BvNode::Shl(w1, x1, y1), BvNode::Shl(w2, x2, y2)) if w1.eq(&w2) => {
            Option::Some((x1, x2, y1, y2))
        }
        (BvNode::Lshr(w1, x1, y1), BvNode::Lshr(w2, x2, y2)) if w1.eq(&w2) => {
            Option::Some((x1, x2, y1, y2))
        }
        (BvNode::Ashr(w1, x1, y1), BvNode::Ashr(w2, x2, y2)) if w1.eq(&w2) => {
            Option::Some((x1, x2, y1, y2))
        }
        _ => Option::None,
    }
}

/// Synthesizes a bottom-up algebraic/bitwise proof DAG (`BvProof`) over `prob` using `BvStep`
/// normalization rules (`MulPow2IsShl`, `BitAndLeLeft`/`Right`, `LshrLe`, commutativity,
/// cancellation, constant folding, and congruence) under `cfg.max_proof_steps`.
pub fn synthesize_bv_proof(
    prob: &BvProblem,
    cfg: &BvConfig,
) -> (r: Result<Option<BvProof>, TacFail>) with Steps + Alloc + div + trap
    ensures true
{
    Steps::tick(1u64);
    let n = prob.nodes.len();
    if n == 0usize || (prob.goal as usize) >= n || n > (u32::MAX as usize) || cfg.max_proof_steps == 0u32 {
        return Result::Ok(Option::None);
    }

    let mut b = BvProofBuilder::new(cfg.max_proof_steps);

    // Phase 1: Seed hypothesis facts (`Hyp` + `EqFromProp`) and direct propositional rules.
    let mut hi: u32 = 0u32;
    while hi < prob.hyp_count && b.has_room()
        invariant hi <= prob.hyp_count
        decreases prob.hyp_count - hi
    {
        Steps::tick(1u64);
        if let Option::Some(hyp_node) = prob.hyps.get(hi as usize).copied() {
            if let Option::Some(s_hyp) = b.record_prop_true(hyp_node, BvStep::Hyp(hi)) {
                if hyp_node == prob.goal {
                    return Result::Ok(Option::Some(BvProof {
                        steps: Radix::from_vec(b.steps),
                        root: s_hyp,
                    }));
                }
                if let Option::Some(BvNode::Eq(w, a, rhs)) = prob.nodes.get(hyp_node as usize).copied() {
                    if a < hyp_node
                        && rhs < hyp_node
                        && exec_node_has_width(prob, a, w.copy())
                        && exec_node_has_width(prob, rhs, w)
                    {
                        let _ = b.record_word_eq(a, rhs, BvStep::EqFromProp(s_hyp));
                    }
                }
            }
        }
        hi += 1u32;
    }

    // Index `Const(val, w)` nodes for `ConstFold` and `XorSelf` / `AddZero` matching.
    let mut const_nodes: Vec<(u32, W, u64)> = Vec::new();
    let mut ule_nodes: Vec<(u32, W, u32, u32)> = Vec::new();

    let mut ni: usize = 0usize;
    while ni < n && b.has_room()
        invariant ni <= n
        decreases n - ni
    {
        Steps::tick(1u64);
        let u = u32::narrow(ni);
        match prob.nodes.get(ni).copied() {
            Option::Some(BvNode::Const(val, w)) => {
                const_nodes.push((u, w.copy(), exec_bv_mask(w, val)));
            }
            Option::Some(BvNode::Ule(w, x, y)) if x < u && y < u => {
                ule_nodes.push((u, w.copy(), x, y));
                if x == y {
                    let _ = b.record_prop_true(u, BvStep::UleRefl(u));
                }
                match prob.nodes.get(x as usize).copied() {
                    Option::Some(BvNode::And(wa, ax, ay))
                        if wa.eq(&w) && ax < x && ay < x =>
                    {
                        if ax == y {
                            let _ = b.record_prop_true(u, BvStep::BitAndLeLeft(u));
                        } else if ay == y {
                            let _ = b.record_prop_true(u, BvStep::BitAndLeRight(u));
                        }
                    }
                    Option::Some(BvNode::Lshr(ws, sx, sh))
                        if ws.eq(&w) && sx < x && sh < x && sx == y =>
                    {
                        let _ = b.record_prop_true(u, BvStep::LshrLe(u));
                    }
                    _ => {}
                }
                if let (
                    Option::Some(BvNode::Const(a, wx)),
                    Option::Some(BvNode::Const(c, wy)),
                ) = (
                    prob.nodes.get(x as usize).copied(),
                    prob.nodes.get(y as usize).copied(),
                ) {
                    if exec_bv_mask(w.copy(), exec_bv_mask(wx, a))
                        <= exec_bv_mask(w, exec_bv_mask(wy, c))
                    {
                        let _ = b.record_prop_true(u, BvStep::CmpConst(u));
                    }
                }
            }
            Option::Some(BvNode::Ult(w, x, y)) if x < u && y < u => {
                if let (
                    Option::Some(BvNode::Const(a, wx)),
                    Option::Some(BvNode::Const(c, wy)),
                ) = (
                    prob.nodes.get(x as usize).copied(),
                    prob.nodes.get(y as usize).copied(),
                ) {
                    if exec_bv_mask(w.copy(), exec_bv_mask(wx, a))
                        < exec_bv_mask(w, exec_bv_mask(wy, c))
                    {
                        let _ = b.record_prop_true(u, BvStep::CmpConst(u));
                    }
                }
            }
            Option::Some(BvNode::Eq(w, x, y)) if x < u && y < u => {
                if x == y {
                    if let Option::Some(sr) = b.record_word_eq(x, x, BvStep::Refl(x)) {
                        let _ = b.record_prop_true(u, BvStep::PropFromEq(u, sr));
                    }
                }
                if let (
                    Option::Some(BvNode::Const(a, wx)),
                    Option::Some(BvNode::Const(c, wy)),
                ) = (
                    prob.nodes.get(x as usize).copied(),
                    prob.nodes.get(y as usize).copied(),
                ) {
                    if exec_bv_mask(w.copy(), exec_bv_mask(wx, a))
                        == exec_bv_mask(w, exec_bv_mask(wy, c))
                    {
                        let _ = b.record_prop_true(u, BvStep::CmpConst(u));
                    }
                }
            }
            _ => {}
        }
        if let Option::Some(root_ref) = b.prop_trues.get(&prob.goal) {
            let root = *root_ref;
            return Result::Ok(Option::Some(BvProof {
                steps: Radix::from_vec(b.steps),
                root,
            }));
        }
        ni += 1usize;
    }

    // Phase 2: Seed algebraic, bitwise, and constant-folding word equalities.
    let mut i: usize = 0usize;
    while i < n && b.has_room()
        invariant i <= n
        decreases n - i
    {
        Steps::tick(1u64);
        let n1 = u32::narrow(i);
        let node1 = prob.nodes.get(i).copied();

        // Constant folding on closed tree-shaped non-Const nodes.
        match node1 {
            Option::Some(BvNode::Const(_, _))
            | Option::Some(BvNode::Atom(_, _))
            | Option::Some(BvNode::Tt)
            | Option::Some(BvNode::Ule(_, _, _))
            | Option::Some(BvNode::Ult(_, _, _))
            | Option::Some(BvNode::Sle(_, _, _))
            | Option::Some(BvNode::Slt(_, _, _))
            | Option::Some(BvNode::Eq(_, _, _))
            | Option::Some(BvNode::BoolNot(_))
            | Option::Some(BvNode::BoolAnd(_, _))
            | Option::Some(BvNode::BoolOr(_, _))
            | Option::None => {}
            _ => {
                let mut seen: Vec<bool> = Vec::filled(n, false);
                if exec_closed_tree_walk(prob, n1, &mut seen) {
                    let val = exec_eval_closed_word(prob, n1);
                    let mut ci: usize = 0usize;
                    while ci < const_nodes.len()
                        invariant ci <= const_nodes.len()
                        decreases const_nodes.len() - ci
                    {
                        if const_nodes[ci].2 == val {
                            let c_node = const_nodes[ci].0;
                            let _ = b.record_word_eq(n1, c_node, BvStep::ConstFold(n1, c_node));
                            break;
                        }
                        ci += 1usize;
                    }
                }
            }
        }

        // Single-node algebraic identities (`AddZero`, `NotNot`, `XorSelf`).
        match node1 {
            Option::Some(BvNode::Add(w, a, z)) if a < n1 && z < n1 => {
                if let Option::Some(BvNode::Const(0u64, wz)) = prob.nodes.get(z as usize).copied() {
                    if wz.eq(&w) && exec_node_has_width(prob, a, w) {
                        let _ = b.record_word_eq(n1, a, BvStep::AddZero(n1, a));
                    }
                }
            }
            Option::Some(BvNode::Not(w1, inner)) if inner < n1 => {
                if let Option::Some(BvNode::Not(w2, x)) = prob.nodes.get(inner as usize).copied() {
                    if w1.eq(&w2) && x < inner && exec_node_has_width(prob, x, w1) {
                        let _ = b.record_word_eq(n1, x, BvStep::NotNot(n1, x));
                    }
                }
            }
            Option::Some(BvNode::Xor(w, x, y)) if x < n1 && y < n1 && x == y => {
                let mut ci: usize = 0usize;
                while ci < const_nodes.len()
                    invariant ci <= const_nodes.len()
                    decreases const_nodes.len() - ci
                {
                    if const_nodes[ci].1.eq(&w) && const_nodes[ci].2 == 0u64 {
                        let z = const_nodes[ci].0;
                        let _ = b.record_word_eq(n1, z, BvStep::XorSelf(n1, z));
                        break;
                    }
                    ci += 1usize;
                }
            }
            _ => {}
        }

        // Pairwise commutativity and `MulPow2IsShl`.
        let mut j: usize = 0usize;
        while j < n && b.has_room()
            invariant j <= n
            decreases n - j
        {
            if i != j {
                let n2 = u32::narrow(j);
                match (node1, prob.nodes.get(j).copied()) {
                    (Option::Some(BvNode::Add(w1, x1, y1)), Option::Some(BvNode::Add(w2, x2, y2)))
                        if w1.eq(&w2) && x1 < n1 && y1 < n1 && x2 < n2 && y2 < n2
                            && x1 == y2 && y1 == x2 =>
                    {
                        let _ = b.record_word_eq(n1, n2, BvStep::AddComm(n1, n2));
                    }
                    (Option::Some(BvNode::Mul(w1, x1, y1)), Option::Some(BvNode::Mul(w2, x2, y2)))
                        if w1.eq(&w2) && x1 < n1 && y1 < n1 && x2 < n2 && y2 < n2
                            && x1 == y2 && y1 == x2 =>
                    {
                        let _ = b.record_word_eq(n1, n2, BvStep::MulComm(n1, n2));
                    }
                    (Option::Some(BvNode::And(w1, x1, y1)), Option::Some(BvNode::And(w2, x2, y2)))
                        if w1.eq(&w2) && x1 < n1 && y1 < n1 && x2 < n2 && y2 < n2
                            && x1 == y2 && y1 == x2 =>
                    {
                        let _ = b.record_word_eq(n1, n2, BvStep::AndComm(n1, n2));
                    }
                    (Option::Some(BvNode::Or(w1, x1, y1)), Option::Some(BvNode::Or(w2, x2, y2)))
                        if w1.eq(&w2) && x1 < n1 && y1 < n1 && x2 < n2 && y2 < n2
                            && x1 == y2 && y1 == x2 =>
                    {
                        let _ = b.record_word_eq(n1, n2, BvStep::OrComm(n1, n2));
                    }
                    (Option::Some(BvNode::Xor(w1, x1, y1)), Option::Some(BvNode::Xor(w2, x2, y2)))
                        if w1.eq(&w2) && x1 < n1 && y1 < n1 && x2 < n2 && y2 < n2
                            && x1 == y2 && y1 == x2 =>
                    {
                        let _ = b.record_word_eq(n1, n2, BvStep::XorComm(n1, n2));
                    }
                    (
                        Option::Some(BvNode::Mul(w1, x1, p_node)),
                        Option::Some(BvNode::Shl(w2, x2, k_node)),
                    ) if w1.eq(&w2)
                        && x1 < n1
                        && p_node < n1
                        && x2 < n2
                        && k_node < n2
                        && x1 == x2 =>
                    {
                        if let (
                            Option::Some(BvNode::Const(pv, wp)),
                            Option::Some(BvNode::Const(kv, wk)),
                        ) = (
                            prob.nodes.get(p_node as usize).copied(),
                            prob.nodes.get(k_node as usize).copied(),
                        ) {
                            if wp.eq(&w1)
                                && wk.eq(&w1)
                                && kv < (w1.copy().bits() as u64)
                                && exec_bv_mask(w1, pv) == (1u64.wrapping_shl(u32::truncate(kv)))
                            {
                                let _ = b.record_word_eq(n1, n2, BvStep::MulPow2IsShl(n1, n2));
                            }
                        }
                    }
                    _ => {}
                }
            }
            j += 1usize;
        }
        i += 1usize;
    }

    // Phase 3: Bounded fixed-point closure over `Sym`, `Trans`, `Cong1`, `Cong2`, `UleTrans`, `PropFromEq`.
    let max_rounds: u32 = 32u32;
    let mut round: u32 = 0u32;
    while round < max_rounds && b.has_room()
        invariant round <= max_rounds
        decreases max_rounds - round
    {
        let start_len = b.steps.len();

        // Check `Eq` goal directly against derived word equalities.
        if let Option::Some(BvNode::Eq(_, ga, gb)) = prob.nodes.get(prob.goal as usize).copied() {
            if ga < prob.goal && gb < prob.goal {
                if let Option::Some(s_eq) = b.ensure_word_eq_or_refl(ga, gb) {
                    if let Option::Some(root) =
                        b.record_prop_true(prob.goal, BvStep::PropFromEq(prob.goal, s_eq))
                    {
                        return Result::Ok(Option::Some(BvProof {
                            steps: Radix::from_vec(b.steps),
                            root,
                        }));
                    }
                }
            }
        }

        // Symmetry closure (`Sym`).
        let eq_snap_len = b.word_eq_list.len();
        let mut ei: usize = 0usize;
        while ei < eq_snap_len && b.has_room()
            invariant ei <= eq_snap_len
            decreases eq_snap_len - ei
        {
            let (a, c, s) = b.word_eq_list[ei];
            if a != c {
                let _ = b.record_word_eq(c, a, BvStep::Sym(s));
            }
            ei += 1usize;
        }

        // Transitivity closure (`Trans`).
        let eq_snap2 = b.word_eq_list.len();
        let mut e1: usize = 0usize;
        while e1 < eq_snap2 && b.has_room()
            invariant e1 <= eq_snap2
            decreases eq_snap2 - e1
        {
            let (a, mid, s1) = b.word_eq_list[e1];
            let mut e2: usize = 0usize;
            while e2 < eq_snap2 && b.has_room()
                invariant e2 <= eq_snap2
                decreases eq_snap2 - e2
            {
                let (mid2, c, s2) = b.word_eq_list[e2];
                if mid == mid2 && a != c {
                    let _ = b.record_word_eq(a, c, BvStep::Trans(s1, s2));
                }
                e2 += 1usize;
            }
            e1 += 1usize;
        }

        // Congruence closure (`Cong1` and `Cong2`) over all same-op pairs.
        let mut c1: usize = 0usize;
        while c1 < n && b.has_room()
            invariant c1 <= n
            decreases n - c1
        {
            let id1 = u32::narrow(c1);
            if let Option::Some(nd1) = prob.nodes.get(c1).copied() {
                let mut c2: usize = c1 + 1usize;
                while c2 < n && b.has_room()
                    invariant c2 <= n
                    decreases n - c2
                {
                    let id2 = u32::narrow(c2);
                    if !b.word_eqs.contains_key(&(id1, id2)) {
                        if let Option::Some(nd2) = prob.nodes.get(c2).copied() {
                            if let Option::Some((x1, x2)) = same_unary_bv_op(nd1, nd2) {
                                if x1 < id1 && x2 < id2 {
                                    if let Option::Some(sx) = b.ensure_word_eq_or_refl(x1, x2) {
                                        let _ = b.record_word_eq(id1, id2, BvStep::Cong1(id1, id2, sx));
                                    }
                                }
                            } else if let Option::Some((x1, x2, y1, y2)) =
                                same_binary_bv_op(nd1, nd2)
                            {
                                if x1 < id1 && y1 < id1 && x2 < id2 && y2 < id2 {
                                    let sx_opt = if x1 == x2 {
                                        b.ensure_word_eq_or_refl(x1, x2)
                                    } else {
                                        match b.word_eqs.get(&(x1, x2)) {
                                            Option::Some(s) => Option::Some(*s),
                                            Option::None => Option::None,
                                        }
                                    };
                                    let sy_opt = if y1 == y2 {
                                        b.ensure_word_eq_or_refl(y1, y2)
                                    } else {
                                        match b.word_eqs.get(&(y1, y2)) {
                                            Option::Some(s) => Option::Some(*s),
                                            Option::None => Option::None,
                                        }
                                    };
                                    if let (Option::Some(sx), Option::Some(sy)) = (sx_opt, sy_opt) {
                                        let _ = b.record_word_eq(
                                            id1,
                                            id2,
                                            BvStep::Cong2(id1, id2, sx, sy),
                                        );
                                    }
                                }
                            }
                        }
                    }
                    c2 += 1usize;
                }
            }
            c1 += 1usize;
        }

        // Unsigned inequality transitivity (`UleTrans`).
        let mut ui: usize = 0usize;
        while ui < ule_nodes.len() && b.has_room()
            invariant ui <= ule_nodes.len()
            decreases ule_nodes.len() - ui
        {
            let (u, w, a, c) = ule_nodes[ui];
            if !b.prop_trues.contains_key(&u) {
                let mut u1i: usize = 0usize;
                while u1i < ule_nodes.len() && !b.prop_trues.contains_key(&u)
                    invariant u1i <= ule_nodes.len()
                    decreases ule_nodes.len() - u1i
                {
                    let (u1, w1, a1, mid) = ule_nodes[u1i];
                    if w1.eq(&w) && a1 == a {
                        if let Option::Some(s1_ref) = b.prop_trues.get(&u1) {
                            let s1 = *s1_ref;
                            let mut u2i: usize = 0usize;
                            while u2i < ule_nodes.len() && !b.prop_trues.contains_key(&u)
                                invariant u2i <= ule_nodes.len()
                                decreases ule_nodes.len() - u2i
                            {
                                let (u2, w2, mid2, c2) = ule_nodes[u2i];
                                if w2.eq(&w) && mid2 == mid && c2 == c {
                                    if let Option::Some(s2_ref) = b.prop_trues.get(&u2) {
                                        let s2 = *s2_ref;
                                        let _ = b.record_prop_true(u, BvStep::UleTrans(u, s1, s2));
                                    }
                                }
                                u2i += 1usize;
                            }
                        }
                    }
                    u1i += 1usize;
                }
            }
            ui += 1usize;
        }

        if let Option::Some(root_ref) = b.prop_trues.get(&prob.goal) {
            let root = *root_ref;
            return Result::Ok(Option::Some(BvProof {
                steps: Radix::from_vec(b.steps),
                root,
            }));
        }

        if b.steps.len() == start_len {
            break;
        }
        round += 1u32;
    }

    // Final check for `Eq` target after the last closure round.
    if let Option::Some(BvNode::Eq(_, ga, gb)) = prob.nodes.get(prob.goal as usize).copied() {
        if ga < prob.goal && gb < prob.goal {
            if let Option::Some(s_eq) = b.ensure_word_eq_or_refl(ga, gb) {
                if let Option::Some(root) =
                    b.record_prop_true(prob.goal, BvStep::PropFromEq(prob.goal, s_eq))
                {
                    return Result::Ok(Option::Some(BvProof {
                        steps: Radix::from_vec(b.steps),
                        root,
                    }));
                }
            }
        }
    }

    match b.prop_trues.get(&prob.goal) {
        Option::Some(root_ref) => {
            let root = *root_ref;
            Result::Ok(Option::Some(BvProof {
                steps: Radix::from_vec(b.steps),
                root,
            }))
        }
        Option::None => Result::Ok(Option::None),
    }
}

/// Selects and synthesizes the tightest sound `BvCert` for `reified` according to `cfg.strategy`.
pub fn select_bv_cert(
    reified: &ReifiedBv,
    cfg: &BvConfig,
) -> (r: Result<Option<BvCert>, TacFail>) with Steps + Alloc + div + trap
    ensures true
{
    Steps::tick(1u64);
    match cfg.strategy {
        BvStrategy::BitwiseOnly => {
            if can_use_bitwise(reified) {
                Result::Ok(Option::Some(BvCert::Bitwise {
                    num_atoms: u8::narrow(reified.atom_count),
                }))
            } else {
                Result::Ok(Option::None)
            }
        }
        BvStrategy::ExhaustiveOnly => {
            if can_use_exhaustive(reified) {
                Result::Ok(Option::Some(BvCert::Exhaustive {
                    num_atoms: u8::narrow(reified.atom_count),
                    atom_bits: reified.max_atom_bits,
                }))
            } else {
                Result::Ok(Option::None)
            }
        }
        BvStrategy::ProofDagOnly => match synthesize_bv_proof(&reified.prob, cfg)? {
            Option::Some(proof) => Result::Ok(Option::Some(BvCert::Proof(proof))),
            Option::None => Result::Ok(Option::None),
        },
        BvStrategy::Auto => {
            if can_use_bitwise(reified) {
                return Result::Ok(Option::Some(BvCert::Bitwise {
                    num_atoms: u8::narrow(reified.atom_count),
                }));
            }
            if can_use_exhaustive(reified) {
                return Result::Ok(Option::Some(BvCert::Exhaustive {
                    num_atoms: u8::narrow(reified.atom_count),
                    atom_bits: reified.max_atom_bits,
                }));
            }
            match synthesize_bv_proof(&reified.prob, cfg)? {
                Option::Some(proof) => Result::Ok(Option::Some(BvCert::Proof(proof))),
                Option::None => Result::Ok(Option::None),
            }
        }
    }
}

/// Executes the full reflective `bv` pipeline under `cfg`:
/// 1. Reifies `g` (plus any explicit `hints`) into `BvProblem` (`reify_bv_goal`).
/// 2. Synthesizes a `BvCert` (`Bitwise`, `Exhaustive`, or `Proof`).
/// 3. Pre-evaluates `Bv::check(quote(prob), quote(cert))` via `door::reflect::eval_check::<Bv>`.
/// 4. Closes `g` via `door::reflect::close::<Bv>`.
pub fn bv_with_config(g: &Goal, hints: &[Hint], cfg: &BvConfig) -> (r: TacResult) with Prover
    ensures match r {
        Result::Ok(cand) => cand.is_closed(),
        Result::Err(_) => true,
    }
{
    Steps::tick(1u64);
    Trace::emit(TRACE_BV_START, g.hyps().len() as u64);
    let reified = reify_bv_goal(g, hints)?;
    let Option::Some(cert) = select_bv_cert(&reified, cfg)? else {
        return Result::Err(TacFail::NoCertificate);
    };
    if cfg.precheck_in_kernel {
        Steps::tick(1u64);
        match reflect::eval_check::<Bv>(&reified.prob, &cert) {
            Option::Some(true) => {}
            Option::Some(false) => {
                return Result::Err(TacFail::ReflectCheckFailed {
                    checker: reflect::check_decl_hash::<Bv>(),
                });
            }
            Option::None => return Result::Err(TacFail::Budget),
        }
    }
    let mode_tag: u64 = match &cert {
        BvCert::Exhaustive { .. } => 1u64,
        BvCert::Bitwise { .. } => 2u64,
        BvCert::Proof(_) => 3u64,
    };
    let env_term = reflect::build_radix_env(reified.atoms.as_slice());
    let cand = reflect::close::<Bv>(
        g,
        &reified.prob,
        &cert,
        env_term,
        &[],
        reified.hyps.as_slice(),
    )?;
    Trace::emit(TRACE_BV_CLOSED, mode_tag);
    Result::Ok(cand)
}

// ---- Public `#[tactic]` Entry Point -----------------------------------------------------------------

/// Reflective fixed-width bit-vector decision procedure (`by bv` or `by bv([hints..])`).
///
/// Decides small-width domains by pure kernel-reduced bit-blasting, arbitrary-width bitwise
/// identities by per-bit truth tables, and general word arithmetic/shift/mask goals by bottom-up
/// algebraic proof DAGs — with zero `bv_decide` / `Lean.ofReduceBool` — closing via
/// `door::reflect::close::<Bv>` under a deterministic `10^6` `Steps` budget. The trailing
/// `hints: &[Hint]` slice is omitted when empty (`by bv`).
#[tactic]
pub fn bv(g: &Goal, hints: &[Hint]) -> (r: TacResult) with Prover
    ensures match r {
        Result::Ok(cand) => cand.is_closed(),
        Result::Err(_) => true,
    }
{
    let cfg = BvConfig::default_bv();
    bv_with_config(g, hints, &cfg)
}

// ---- Configuration Laws -----------------------------------------------------------------------------

/// Default `bv` configuration uses `Auto` strategy, `10^6` steps, and kernel pre-evaluation.
#[simp]
pub law bv_default_config_valid()
    ensures BvConfig::default_bv().step_budget == BV_STEP_BUDGET
        && BvConfig::default_bv().strategy == BvStrategy::Auto
        && BvConfig::default_bv().precheck_in_kernel
    by crush([BvConfig::default_bv]);
