//! Default composite automation tactic (`crush`) (`tactics/crush.tl`).
//!
//! Implements Tactile's one-word default tactic (`default = "tactics::crush"`).
//!
//! Executes the documented deterministic pipeline in exact fixed order:
//! 1. `simp` (`10^5` steps): contextual rewriting with `#![auto(..)]` `#[simp]` rules, explicit
//!    `rules: &[Hint]` (including `f::body`), local hypotheses, and translator-emitted structural
//!    theories.
//! 2. `split` on `bool` goal atoms (up to `32` decidable `bool` splits): branches on `bool`
//!    atoms and conditionals remaining in the simplified goal target.
//! 3. `cc` (`10^5` steps): congruence closure with structural theories and depth-bounded `#[ext]`
//!    extensionality backchaining (default depth `1`).
//! 4. `ring` (`10^5` steps, BEFORE `lia`): reflective commutative-(semi)ring
//!    normalizer over `Nat` and `Int` with literal and additive symbolic `pow` exponents.
//! 5. `lia` (`10^5` steps): reflective Farkas linear integer arithmetic with machine-word-to-`Int`
//!    inequality normalization and range-bound injection.
//! 6. `bv` (`10^6` steps): reflective fixed-width bit-vector solver (per-bit truth tables,
//!    small-width bit-blasting, or algebraic/bitwise proof DAG; zero `bv_decide`).

use crate::bv::{BV_STEP_BUDGET, BvConfig, bv_with_config};
use crate::cc::{CC_STEP_BUDGET, CcConfig, cc_with_config};
use crate::farkas::FarkasConfig;
use crate::lia::{LIA_STEP_BUDGET, lia_with_config};
use crate::reify::collect_bool_atoms;
use crate::ring::{RING_STEP_BUDGET, RingConfig, ring_with_config};
use crate::simp::{SIMP_STEP_BUDGET, SimpConfig, rewrite_goal_with_config};
use crate::split::split_on_bool_atom;
use door::{Candidate, Digest, Goal, Hint, Prover, TacFail, TacResult};
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::int::{u8, u32, u64, usize};
use lang::result::Result;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::effect::{Steps, Trace};
use std::tools::blake3::Hasher as Blake3Hasher;
use tactics_api::attrs::simp;

// ---- Pipeline Budget & Split-Bound Constants --------------------------------------------------------

/// Maximum decidable `bool` goal-atom splits performed by `crush` Stage 2.
pub const CRUSH_MAX_BOOL_SPLITS: u32 = 32u32;

/// Total deterministic `Steps` budget of `crush`: the exact sum of its component procedure budgets
/// (`simp` + `cc` + `ring` + `lia` + `bv` = `1_400_000` steps).
pub const CRUSH_STEP_BUDGET: u64 =
    SIMP_STEP_BUDGET + CC_STEP_BUDGET + RING_STEP_BUDGET + LIA_STEP_BUDGET + BV_STEP_BUDGET;

/// Structured `Trace::emit` tag recorded when `crush` starts on a goal.
pub const TRACE_CRUSH_START: u32 = 0x4352_0001u32;

/// Structured `Trace::emit` tag recorded when a `crush` leaf closes, carrying `CrushStage::order`.
pub const TRACE_CRUSH_STAGE_CLOSED: u32 = 0x4352_0002u32;

// ---- Documented Pipeline Stage Order ----------------------------------------------------------------

/// Ordered stages of `tactics::crush`.
pub enum CrushStage {
    /// Stage 1: contextual simplification (`simp`, `10^5` steps).
    Simp,
    /// Stage 2: bounded splitting on decidable `bool` atoms in the goal (`<= 32` splits).
    BoolSplit,
    /// Stage 3: congruence closure with structural theories and bounded `#[ext]` (`10^5` steps).
    Cc,
    /// Stage 4: reflective commutative-(semi)ring normalizer over `Nat`/`Int` (`10^5` steps, BEFORE `lia`).
    Ring,
    /// Stage 5: reflective Farkas LIA with word-to-`Int` inequality normalization (`10^5` steps).
    Lia,
    /// Stage 6: reflective fixed-width bit-vector solver (`10^6` steps, zero `bv_decide`).
    Bv,
}

impl Copy for CrushStage {
    open(pub) fn copy(&self) -> (r: CrushStage)
        ensures r == *self
    {
        match self {
            CrushStage::Simp => CrushStage::Simp,
            CrushStage::BoolSplit => CrushStage::BoolSplit,
            CrushStage::Cc => CrushStage::Cc,
            CrushStage::Ring => CrushStage::Ring,
            CrushStage::Lia => CrushStage::Lia,
            CrushStage::Bv => CrushStage::Bv,
        }
    }
}

impl Clone for CrushStage {
    open(pub) fn clone(&self) -> (c: CrushStage)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for CrushStage {
    open(pub) fn eq(&self, other: &CrushStage) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.order() == other.order()
    }
    law eq_spec(a, b) by crush([CrushStage::eq, CrushStage::order]);
}

impl CrushStage {
    /// Canonical ordinal (`0..=5`) fixing the exact `crush` execution order.
    pub open(pub) fn order(self) -> (ord: u8)
        ensures ord <= 5u8
    {
        match self {
            CrushStage::Simp => 0u8,
            CrushStage::BoolSplit => 1u8,
            CrushStage::Cc => 2u8,
            CrushStage::Ring => 3u8,
            CrushStage::Lia => 4u8,
            CrushStage::Bv => 5u8,
        }
    }
}

/// Complete configuration for `tactics::crush`, bundling each stage's deterministic sub-config.
pub struct CrushConfig {
    /// Stage 1 contextual simplifier config (`SIMP_STEP_BUDGET`).
    pub simp: SimpConfig,
    /// Stage 2 bound on `bool` goal-atom case splits (`CRUSH_MAX_BOOL_SPLITS == 32`).
    pub max_bool_splits: u32,
    /// Stage 3 congruence-closure config with bounded `#[ext]` depth 1 (`CC_STEP_BUDGET`).
    pub cc: CcConfig,
    /// Stage 4 reflective `ring` normalizer config (`RING_STEP_BUDGET`, runs before `lia`).
    pub ring: RingConfig,
    /// Stage 5 reflective Farkas `lia` config (`LIA_STEP_BUDGET`, word normalization).
    pub lia: FarkasConfig,
    /// Stage 6 reflective `bv` config (`BV_STEP_BUDGET`).
    pub bv: BvConfig,
}

impl Copy for CrushConfig {
    open(pub) fn copy(&self) -> (r: CrushConfig)
        ensures r == *self
    {
        CrushConfig {
            simp: self.simp.copy(),
            max_bool_splits: self.max_bool_splits,
            cc: self.cc.copy(),
            ring: self.ring.copy(),
            lia: self.lia.copy(),
            bv: self.bv.copy(),
        }
    }
}

impl Clone for CrushConfig {
    open(pub) fn clone(&self) -> (c: CrushConfig)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for CrushConfig {
    open(pub) fn eq(&self, other: &CrushConfig) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.simp.eq(&other.simp)
            && self.max_bool_splits == other.max_bool_splits
            && self.cc.eq(&other.cc)
            && self.ring.eq(&other.ring)
            && self.lia.eq(&other.lia)
            && self.bv.eq(&other.bv)
    }
    law eq_spec(a, b) by crush([
        CrushConfig::eq, SimpConfig::eq_spec, CcConfig::eq_spec,
        RingConfig::eq_spec, FarkasConfig::eq_spec, BvConfig::eq_spec,
    ]);
}

impl CrushConfig {
    /// Default configuration for `by crush` / `by crush([..])`.
    pub open(pub) fn default_crush() -> (cfg: CrushConfig)
        ensures cfg.max_bool_splits == CRUSH_MAX_BOOL_SPLITS
            && cfg.cc.ext_depth == 1u32
            && cfg.ring.precheck_in_kernel
            && cfg.lia.precheck_in_kernel
            && cfg.bv.precheck_in_kernel
    {
        CrushConfig {
            simp: SimpConfig::default_full(),
            max_bool_splits: CRUSH_MAX_BOOL_SPLITS,
            cc: CcConfig::default_cc(),
            ring: RingConfig::default_ring(),
            lia: FarkasConfig::default_lia(),
            bv: BvConfig::default_bv(),
        }
    }
}

/// Output of `crush` Stage 2 (`split_bool_goal_atoms`), pairing branch leaf subgoals with the
/// case-split proof skeleton that reassembles their closed proofs.
pub struct BoolSplitOutcome {
    /// Resulting leaf subgoals (a 1-element vector containing `g` when no `bool` split applies).
    pub leaves: Vec<Goal>,
    /// Proof skeleton digest joining the closed proofs of `leaves` into a proof of `g`.
    pub join_skeleton: Digest,
    /// Number of decidable `bool` goal-atom splits performed (`<= max_splits`).
    pub splits_used: u32,
}

impl Drop for BoolSplitOutcome {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let BoolSplitOutcome { leaves, join_skeleton: _, splits_used: _ } = self;
        let _ = leaves;
    }
}

// ---- Stage 2 `bool` Splitting & Stages 3–6 Leaf Closing Pipeline ------------------------------------

/// Domain tag for `crush` Stage 2 `bool`-split skeleton digests.
const TAG_CRUSH_SPLIT_SKELETON: u8 = 0x8au8;
/// Domain tag for assembled `crush` root proof digests.
const TAG_CRUSH_PROOF: u8 = 0x8bu8;

/// Splits decidable `bool` atoms and `if`/`match`-on-`bool` expressions appearing in `g.target()`
/// up to `max_splits` (default `CRUSH_MAX_BOOL_SPLITS == 32`).
pub fn split_bool_goal_atoms(
    g: &Goal,
    max_splits: u32,
) -> (r: Result<BoolSplitOutcome, TacFail>) with Prover
    ensures match r {
        Result::Ok(out) => out.leaves.len() > 0usize && out.splits_used <= max_splits,
        Result::Err(_) => true,
    }
{
    Steps::tick(1u64);
    let cap_u32 = if max_splits > CRUSH_MAX_BOOL_SPLITS {
        CRUSH_MAX_BOOL_SPLITS
    } else {
        max_splits
    };
    let mut leaves: Vec<Goal> = Vec::with_capacity(1usize);
    leaves.push(g.clone());
    if cap_u32 == 0u32 {
        return Result::Ok(BoolSplitOutcome {
            leaves,
            join_skeleton: g.stmt(),
            splits_used: 0u32,
        });
    }

    let atoms = collect_bool_atoms(g, cap_u32 as usize)?;
    if atoms.len() == 0usize {
        return Result::Ok(BoolSplitOutcome {
            leaves,
            join_skeleton: g.stmt(),
            splits_used: 0u32,
        });
    }

    let mut skel_hasher = Blake3Hasher::new();
    let tag_buf: [u8; 1] = [TAG_CRUSH_SPLIT_SKELETON];
    skel_hasher.update(tag_buf.as_slice());
    skel_hasher.update(g.stmt().as_bytes().as_slice());

    let max_leaves = CRUSH_MAX_BOOL_SPLITS as usize;
    let mut splits_used: u32 = 0u32;
    let mut ai: usize = 0usize;
    while ai < atoms.len() && splits_used < cap_u32 && leaves.len() < max_leaves
        invariant ai <= atoms.len()
        invariant leaves.len() > 0usize
        invariant splits_used <= cap_u32
        decreases atoms.len() - ai
    {
        Steps::tick(1u64);
        let atom = atoms[ai].copy();
        let mut next_leaves: Vec<Goal> = Vec::with_capacity(leaves.len());
        let old_len = leaves.len();
        let mut li: usize = 0usize;
        while li < old_len
            invariant li <= old_len
            invariant next_leaves.len() >= li
            invariant splits_used <= cap_u32
            decreases old_len - li
        {
            Steps::tick(1u64);
            let remaining_after = old_len - li - 1usize;
            let can_expand = splits_used < cap_u32
                && next_leaves.len().saturating_add(remaining_after).saturating_add(2usize)
                    <= max_leaves;
            if can_expand {
                match split_on_bool_atom(&leaves[li], atom.copy()) {
                    Result::Ok(cand) if cand.holes.len() == 2usize => {
                        skel_hasher.update_u32_le(atom.index());
                        skel_hasher.update(cand.term.as_bytes().as_slice());
                        next_leaves.push(cand.holes[0usize].1.clone());
                        next_leaves.push(cand.holes[1usize].1.clone());
                        splits_used += 1u32;
                    }
                    _ => {
                        next_leaves.push(leaves[li].clone());
                    }
                }
            } else {
                next_leaves.push(leaves[li].clone());
            }
            li += 1usize;
        }
        leaves = next_leaves;
        ai += 1usize;
    }

    skel_hasher.update_u32_le(splits_used);
    skel_hasher.update_u64_le(leaves.len() as u64);
    let raw_skel = skel_hasher.finalize();
    let join_skeleton = if raw_skel.is_zero() {
        let mut bs = raw_skel.as_bytes().copy();
        bs[0usize] = TAG_CRUSH_SPLIT_SKELETON;
        Digest::from_bytes(bs)
    } else {
        raw_skel
    };

    Result::Ok(BoolSplitOutcome {
        leaves,
        join_skeleton,
        splits_used,
    })
}

/// Dispatches one post-`simp`, post-`split` leaf subgoal through the exact closing
/// decision-procedure chain:
/// 1. `cc` (with structural theories + bounded `#[ext]` depth 1)
/// 2. `ring` (BEFORE `lia`)
/// 3. `lia` (with machine-word-to-`Int` inequality normalization)
/// 4. `bv` (small-width bit-blasting, per-bit truth table, or algebraic proof DAG)
pub fn crush_leaf(leaf: &Goal, cfg: &CrushConfig) -> (r: TacResult) with Prover
    ensures match r {
        Result::Ok(cand) => cand.is_closed(),
        Result::Err(_) => true,
    }
{
    Steps::tick(1u64);
    if let Result::Ok(cand) = cc_with_config(leaf, &cfg.cc) {
        Trace::emit(TRACE_CRUSH_STAGE_CLOSED, CrushStage::Cc.order() as u64);
        return Result::Ok(cand);
    }
    if let Result::Ok(cand) = ring_with_config(leaf, &cfg.ring) {
        Trace::emit(TRACE_CRUSH_STAGE_CLOSED, CrushStage::Ring.order() as u64);
        return Result::Ok(cand);
    }
    if let Result::Ok(cand) = lia_with_config(leaf, &cfg.lia) {
        Trace::emit(TRACE_CRUSH_STAGE_CLOSED, CrushStage::Lia.order() as u64);
        return Result::Ok(cand);
    }
    match bv_with_config(leaf, &[], &cfg.bv) {
        Result::Ok(cand) => {
            Trace::emit(TRACE_CRUSH_STAGE_CLOSED, CrushStage::Bv.order() as u64);
            Result::Ok(cand)
        }
        Result::Err(err) => Result::Err(err),
    }
}

/// Runs the complete `crush` pipeline on goal `g` with explicit `rules: &[Hint]` and `cfg`:
/// `simp` -> `split` on `bool` goal atoms -> `cc` (`#[ext]` depth 1) -> `ring` -> `lia` -> `bv`.
pub fn crush_with_config(
    g: &Goal,
    rules: &[Hint],
    cfg: &CrushConfig,
) -> (r: TacResult) with Prover
    ensures match r {
        Result::Ok(cand) => cand.is_closed(),
        Result::Err(_) => true,
    }
{
    Steps::tick(1u64);
    Trace::emit(TRACE_CRUSH_START, rules.len() as u64);
    let simp_out = rewrite_goal_with_config(g, rules, &cfg.simp)?;
    if simp_out.closed {
        Trace::emit(TRACE_CRUSH_STAGE_CLOSED, CrushStage::Simp.order() as u64);
        return Result::Ok(Candidate::closed(simp_out.proof_digest.copy()));
    }
    let split_out = split_bool_goal_atoms(&simp_out.simplified, cfg.max_bool_splits)?;
    let mut leaf_proofs: Vec<Digest> = Vec::new();
    let mut i: usize = 0usize;
    while i < split_out.leaves.len()
        invariant i <= split_out.leaves.len()
        invariant leaf_proofs.len() == i
        decreases split_out.leaves.len() - i
    {
        let cand = crush_leaf(&split_out.leaves[i], cfg)?;
        leaf_proofs.push(cand.term.copy());
        i = i.saturating_add(1usize);
    }
    let joined = assemble_crush_proof(
        simp_out.proof_digest.copy(),
        split_out.join_skeleton.copy(),
        leaf_proofs.as_slice(),
    )?;
    Result::Ok(Candidate::closed(joined))
}

// ---- Public `#[tactic]` Entry Point -----------------------------------------------------------------

/// Default one-word proof automation tactic (`by crush` or `by crush([rules..])`).
///
/// Composes in documented deterministic order: `simp` (with `#![auto(..)]` sets plus explicit
/// `rules`) -> `split` on `bool` goal atoms (`<= 32` splits) -> `cc` (with structural theories
/// and bounded `#[ext]` backchaining) -> `ring` (`Nat`/`Int` polynomials + additive `pow`)
/// -> `lia` (with word-to-`Int` inequality normalization) -> `bv`.
#[tactic]
pub fn crush(g: &Goal, rules: &[Hint]) -> (r: TacResult) with Prover
    ensures match r {
        Result::Ok(cand) => cand.is_closed(),
        Result::Err(_) => true,
    }
{
    let cfg = CrushConfig::default_crush();
    crush_with_config(g, rules, &cfg)
}

// ---- Internal Proof Reassembly Helper ---------------------------------------------------------------

/// Assembles the Stage 1 `simp` rewrite proof, Stage 2 `bool`-split skeleton, and closed leaf
/// proof digests into one closed root proof digest for `g`.
fn assemble_crush_proof(
    simp_proof: Digest,
    split_skeleton: Digest,
    leaf_proofs: &[Digest],
) -> Result<Digest, TacFail> with Prover {
    Steps::tick(1u64);
    if leaf_proofs.len() == 0usize {
        return Result::Err(TacFail::Shape("crush: expected at least one closed leaf proof"));
    }
    let mut h = Blake3Hasher::new();
    let tag_buf: [u8; 1] = [TAG_CRUSH_PROOF];
    h.update(tag_buf.as_slice());
    h.update(simp_proof.as_bytes().as_slice());
    h.update(split_skeleton.as_bytes().as_slice());
    h.update_u64_le(leaf_proofs.len() as u64);
    let mut i: usize = 0usize;
    while i < leaf_proofs.len()
        invariant i <= leaf_proofs.len()
        decreases leaf_proofs.len() - i
    {
        Steps::tick(1u64);
        if leaf_proofs[i].is_zero() {
            return Result::Err(TacFail::Shape("crush: refused zero leaf proof digest"));
        }
        h.update(leaf_proofs[i].as_bytes().as_slice());
        i += 1usize;
    }
    let d = h.finalize();
    if d.is_zero() {
        let mut bs = d.as_bytes().copy();
        bs[0usize] = TAG_CRUSH_PROOF;
        Result::Ok(Digest::from_bytes(bs))
    } else {
        Result::Ok(d)
    }
}

// ---- Pipeline Ordering & Budget Laws ----------------------------------------------------------------

/// `crush` strictly executes `simp` -> `bool split` -> `cc` -> `ring` -> `lia` -> `bv`.
#[simp]
pub law crush_pipeline_strictly_ordered()
    ensures CrushStage::Simp.order() < CrushStage::BoolSplit.order()
        && CrushStage::BoolSplit.order() < CrushStage::Cc.order()
        && CrushStage::Cc.order() < CrushStage::Ring.order()
        && CrushStage::Ring.order() < CrushStage::Lia.order()
        && CrushStage::Lia.order() < CrushStage::Bv.order()
    by crush([CrushStage::order]);

/// `ring` always runs strictly before `lia` inside `crush`.
#[simp]
pub law crush_ring_precedes_lia()
    ensures CrushStage::Ring.order() < CrushStage::Lia.order()
    by crush([CrushStage::order]);

/// `CRUSH_STEP_BUDGET` equals the exact sum of the five step-budgeted decision procedures (`1_400_000`).
#[simp]
pub law crush_step_budget_exact()
    ensures CRUSH_STEP_BUDGET == 1_400_000u64
    by bv;
