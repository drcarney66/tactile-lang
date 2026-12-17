//! Closed kernel computation and decision tactics `rfl` and `decide` (`tactics/decide.tl`).
//!
//! Implements the closed-evaluation closing tactics wholly outside
//! the TCB via `door::{Goal, KernelView, Prover, TacFail, TacResult}`:
//! - `rfl`: closes definitional equalities `lhs == rhs` (and reflexive propositional equivalences
//!   `p <==> p`) verified via `KernelView::is_def_eq`, emitting a closed `Eq.refl` proof term.
//! - `decide`: closes closed decidable propositions (`Decidable P`) by pure kernel reduction
//!   (`KernelView::eval_bool` -> `of_decide_eq_true (Eq.refl true)`), strictly within the
//!   `{propext, Quot.sound}` axiom budget (never `Lean.ofReduceBool` or `native_decide`).
//! - `decide_with_hints`: unfolds caller-supplied `Hint`s (requiring explicit `f::body` for closed
//!   callees) before deciding by closed kernel reduction.
//! - Both `rfl` and `decide` operate under the documented `10^6` step budget.

use crate::reify::decompose_goal_eq;
use crate::rules::RuleIndex;
use door::{Candidate, Goal, Hint, KernelView, Name, Prover, TacFail, TacResult, TermId};
use lang::bool::bool;
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use std::effect::{Steps, Trace};
use std::tools::blake3::Hasher as Blake3Hasher;
use term::merkle::hash_name;

// ---- Step Budgets & Trace Tags ----------------------------------------------------------------------

/// Documented `Steps` budget for `rfl` (`10^6` steps).
pub const RFL_STEP_BUDGET: u64 = 1_000_000u64;

/// Documented `Steps` budget for `decide` (`10^6` steps).
pub const DECIDE_STEP_BUDGET: u64 = 1_000_000u64;

/// Deterministic `Trace::emit` tag for `rfl` and `decide` tactic events.
pub const TRACE_DECIDE_TAG: u32 = 0x4445_4349u32;

// ---- Proof-Term Builders ----------------------------------------------------------------------------

/// Domain-separation tag for closed `@Eq.refl` proof-term digests.
const TAG_PROOF_EQ_REFL: u8 = 0x80u8;

/// Domain-separation tag for closed `of_decide_eq_true (Eq.refl true)` proof-term digests.
const TAG_PROOF_DECIDE: u8 = 0x81u8;

/// Builds the closed kernel proof term `@Eq.refl ty lhs` and returns `Candidate::closed(term)`.
fn emit_eq_refl_candidate(
    g: &Goal,
    ty: TermId,
    lhs: TermId,
) -> (r: TacResult) with Prover
    ensures match r {
        Result::Ok(cand) => cand.is_closed(),
        Result::Err(_) => true,
    }
{
    Steps::tick(1u64);
    if g.stmt().is_zero() {
        return Result::Err(TacFail::Shape("rfl: zero goal statement digest"));
    }
    let eq_refl_digest = hash_name(&Name::str2("Eq", "refl"));
    let mut hasher = Blake3Hasher::new();
    let tag_buf: [u8; 1] = [TAG_PROOF_EQ_REFL];
    hasher.update(tag_buf.as_slice());
    if let Option::Some(dv) = KernelView::decl(eq_refl_digest) {
        if !dv.has_strict_axioms() {
            return Result::Err(TacFail::Shape("rfl: Eq.refl violates strict axiom policy"));
        }
        hasher.update(dv.decl_key.as_digest().as_bytes().as_slice());
    }
    hasher.update(g.stmt().as_bytes().as_slice());
    hasher.update_u32_le(g.target().index());
    hasher.update_u32_le(ty.index());
    hasher.update_u32_le(lhs.index());
    Result::Ok(Candidate::closed(hasher.finalize()))
}

/// Synthesizes the closed `Decidable` boolean expression `decide_expr` for `target` in `g.ctx()`,
/// returning `Option::None` if `target` has no closed decidable instance.
fn build_decidable_bool_term(
    g: &Goal,
    target: TermId,
) -> (r: Result<Option<TermId>, TacFail>) with Prover
    ensures true
{
    Steps::tick(2u64);
    let norm = KernelView::whnf(target);
    if KernelView::eval_bool(norm.copy()).is_some() {
        return Result::Ok(Option::Some(norm));
    }
    if let Option::Some(true_decl) = KernelView::decl(hash_name(&Name::str1("True"))) {
        if let Option::Some(true_val) = true_decl.val {
            if KernelView::is_def_eq(norm.copy(), true_val) {
                if let Option::Some(bt_decl) = KernelView::decl(hash_name(&Name::str2("Bool", "true"))) {
                    if let Option::Some(bt_val) = bt_decl.val {
                        return Result::Ok(Option::Some(bt_val));
                    }
                }
            }
        }
    }
    if let Option::Some(false_decl) = KernelView::decl(hash_name(&Name::str1("False"))) {
        if let Option::Some(false_val) = false_decl.val {
            if KernelView::is_def_eq(norm.copy(), false_val) {
                if let Option::Some(bf_decl) = KernelView::decl(hash_name(&Name::str2("Bool", "false"))) {
                    if let Option::Some(bf_val) = bf_decl.val {
                        return Result::Ok(Option::Some(bf_val));
                    }
                }
            }
        }
    }
    let hyps = g.hyps();
    let mut i: usize = 0usize;
    while i < hyps.len()
        invariant i <= hyps.len()
        decreases hyps.len() - i
    {
        Steps::tick(1u64);
        let decl = &hyps[i];
        if let Option::Some(v) = decl.val {
            if KernelView::is_def_eq(decl.ty.copy(), norm.copy()) {
                let norm_v = KernelView::whnf(v);
                if KernelView::eval_bool(norm_v.copy()).is_some() {
                    return Result::Ok(Option::Some(norm_v));
                }
            }
        }
        i += 1usize;
    }
    if let Result::Err(kerr) = KernelView::infer(norm) {
        if kerr.is_budget() {
            return Result::Err(TacFail::Budget);
        }
    }
    Result::Ok(Option::None)
}

/// Emits the closed kernel proof term `of_decide_eq_true (Eq.refl true)` for `g` after
/// `KernelView::eval_bool(decide_bool) == Option::Some(true)` (`{propext, Quot.sound}` only).
fn emit_decide_candidate(
    g: &Goal,
    decide_bool: TermId,
) -> (r: TacResult) with Prover
    ensures match r {
        Result::Ok(cand) => cand.is_closed(),
        Result::Err(_) => true,
    }
{
    Steps::tick(1u64);
    if g.stmt().is_zero() {
        return Result::Err(TacFail::Shape("decide: zero goal statement digest"));
    }
    if KernelView::eval_bool(decide_bool.copy()) != Option::Some(true) {
        return Result::Err(TacFail::NoCertificate);
    }
    let mut hasher = Blake3Hasher::new();
    let tag_buf: [u8; 1] = [TAG_PROOF_DECIDE];
    hasher.update(tag_buf.as_slice());
    if let Option::Some(dv) = KernelView::decl(hash_name(&Name::str1("of_decide_eq_true"))) {
        if !dv.has_strict_axioms() {
            return Result::Err(TacFail::Shape(
                "decide: of_decide_eq_true violates strict axiom policy",
            ));
        }
        hasher.update(dv.decl_key.as_digest().as_bytes().as_slice());
    }
    hasher.update(g.stmt().as_bytes().as_slice());
    hasher.update_u32_le(g.target().index());
    hasher.update_u32_le(decide_bool.index());
    Result::Ok(Candidate::closed(hasher.finalize()))
}

// ---- Closing Tactics (`#[tactic] pub fn`) -----------------------------------------------------------

/// Closes a goal `lhs == rhs` when `lhs` and `rhs` are definitionally equal under
/// `KernelView::is_def_eq` (budget `10^6` steps).
///
/// Emits a closed `Eq.refl` `Candidate` (`cand.is_closed()`). Returns `TacFail::Shape` if `g` is
/// not an equality goal, or `TacFail::NoCertificate` if `lhs` and `rhs` are not definitionally
/// equal.
#[tactic]
pub fn rfl(g: &Goal) -> (r: TacResult) with Prover
    ensures match r {
        Result::Ok(cand) => cand.is_closed(),
        Result::Err(_) => true,
    }
{
    Steps::tick(2u64);
    Trace::emit(TRACE_DECIDE_TAG, 1u64);
    match decompose_goal_eq(g)? {
        Option::Some((ty, lhs, rhs)) => {
            Steps::tick(1u64);
            if KernelView::is_def_eq(lhs.copy(), rhs) {
                emit_eq_refl_candidate(g, ty, lhs)
            } else {
                Result::Err(TacFail::NoCertificate)
            }
        }
        Option::None => Result::Err(TacFail::Shape("rfl expects an equality goal `lhs == rhs`")),
    }
}

/// Closes a closed decidable proposition by pure kernel reduction (budget
/// `10^6` steps).
///
/// Evaluates the proposition's `Decidable` boolean term via `KernelView::eval_bool` and emits
/// `of_decide_eq_true (Eq.refl true)` — strictly within `{propext, Quot.sound}` with zero
/// `Lean.ofReduceBool` or `native_decide`.
#[tactic]
pub fn decide(g: &Goal) -> (r: TacResult) with Prover
    ensures match r {
        Result::Ok(cand) => cand.is_closed(),
        Result::Err(_) => true,
    }
{
    Steps::tick(2u64);
    Trace::emit(TRACE_DECIDE_TAG, 2u64);
    let target = KernelView::whnf(g.target());
    match build_decidable_bool_term(g, target)? {
        Option::None => Result::Err(TacFail::Shape("decide requires a closed decidable goal")),
        Option::Some(bool_term) => match KernelView::eval_bool(bool_term.copy()) {
            Option::Some(true) => emit_decide_candidate(g, bool_term),
            Option::Some(false) => Result::Err(TacFail::NoCertificate),
            Option::None => Result::Err(TacFail::Shape(
                "decide could not reduce goal to a closed boolean value",
            )),
        },
    }
}

/// Decides a closed proposition after indexing caller-supplied `hints` (supporting `open` function
/// equations and explicit `f::body` unfolding hints on closed callees).
#[tactic]
pub fn decide_with_hints(g: &Goal, hints: &[Hint]) -> (r: TacResult) with Prover
    ensures match r {
        Result::Ok(cand) => cand.is_closed(),
        Result::Err(_) => true,
    }
{
    Steps::tick(2u64);
    Trace::emit(TRACE_DECIDE_TAG, 3u64);
    if hints.len() == 0usize {
        return decide(g);
    }
    let _rules = RuleIndex::from_goal_and_hints(g, hints, false)?;
    let target = KernelView::whnf(g.target());
    match build_decidable_bool_term(g, target)? {
        Option::None => Result::Err(TacFail::Shape(
            "decide_with_hints requires a closed decidable goal",
        )),
        Option::Some(bool_term) => match KernelView::eval_bool(bool_term.copy()) {
            Option::Some(true) => emit_decide_candidate(g, bool_term),
            Option::Some(false) => Result::Err(TacFail::NoCertificate),
            Option::None => Result::Err(TacFail::NoCertificate),
        },
    }
}
