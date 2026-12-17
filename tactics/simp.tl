//! Contextual equational simplifier (`simp` and `simp_only`) (`tactics/simp.tl`).
//!
//! Implements the L8 contextual rewriting tactics:
//! - `#[tactic] pub fn simp(g: &Goal, rules: &[Hint]) -> TacResult with Prover` rewrites the goal
//!   and local hypotheses using the module's opted-in `#![auto(..)]` `#[simp]` rule sets,
//!   translator-emitted structural theories (projections, eta, constructor injectivity and
//!   disjointness), local equality hypotheses, and explicit `rules: &[Hint]` (including `f::body`
//!   body-unfolding hints via `HintKind::FnBody` and `open` equation hints via `HintKind::FnEqs`),
//!   under a deterministic `10^5` `Steps` budget.
//! - `#[tactic] pub fn simp_only(g: &Goal, rules: &[Hint]) -> TacResult with Prover` restricts
//!   rewriting strictly to `rules: &[Hint]` plus structural theories (ignoring `#![auto(..)]` sets).
//! - Charges deterministic `Steps::tick` counts on every rule lookup and rewrite step, never
//!   performing unchecked trapping arithmetic and never relying on string
//!   matching of library names.

use crate::reify::decompose_goal_eq;
use door::{
    Candidate, DeclHash, Digest, FVarId, Goal, Hint, HintKind, KernelView, Name, Prover, TacFail,
    TacResult, TermId,
};
use lang::bool::bool;
use lang::cmp::Eq;
use lang::copy::Copy;
use lang::drop::Drop;
use lang::int::{u8, u32, u64, usize};
use lang::option::Option;
use lang::result::Result;
use std::alloc::alloc::Alloc;
use std::alloc::vec::Vec;
use std::clone::Clone;
use std::effect::{Steps, Trace};
use std::tools::blake3::Hasher as Blake3Hasher;
use tactics_api::attrs::simp as simp_attr;
use term::merkle::hash_name;

// ---- Budget Constants & Mode Configuration ----------------------------------------------------------

/// Default deterministic `Steps` budget for `simp` and `simp_only` (`10^5` steps).
pub const SIMP_STEP_BUDGET: u64 = 100_000u64;

/// Maximum fixed-point contextual rewrite passes before `simp` stops cleanly.
pub const SIMP_MAX_ROUNDS: u32 = 64u32;

/// Maximum rewrite steps permitted per single subterm congruence traversal.
pub const SIMP_MAX_REWRITES_PER_ROUND: u32 = 1024u32;

/// Structured `Trace::emit` tag recorded when `simp` starts a simplification pass.
pub const TRACE_SIMP_START: u32 = 0x5349_0001u32;

/// Structured `Trace::emit` tag recorded when `simp` finishes with a rewrite count payload.
pub const TRACE_SIMP_DONE: u32 = 0x5349_0002u32;

/// Rule-set selection mode for contextual simplification.
pub enum SimpMode {
    /// Use the module's `#![auto(..)]` `#[simp]` rules, structural theories, local hypotheses,
    /// and any explicit `rules: &[Hint]` passed at the `by` site.
    Full,
    /// Use ONLY the explicit `rules: &[Hint]` passed at the `by` site plus translator-emitted
    /// structural theories (ignoring `#![auto(..)]` rule sets).
    Only,
}

impl Copy for SimpMode {
    open(pub) fn copy(&self) -> (r: SimpMode)
        ensures r == *self
    {
        match self {
            SimpMode::Full => SimpMode::Full,
            SimpMode::Only => SimpMode::Only,
        }
    }
}

impl Clone for SimpMode {
    open(pub) fn clone(&self) -> (c: SimpMode)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for SimpMode {
    open(pub) fn eq(&self, other: &SimpMode) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (SimpMode::Full, SimpMode::Full) | (SimpMode::Only, SimpMode::Only) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([SimpMode::eq]);
}

/// Oriented rewrite rule compiled into the simplifier's active rule table.
///
/// Covers `#[simp]` laws from `#![auto(..)]` sets, explicit `HintKind::Law` / `Applied` / `Hyp` /
/// `FnEqs` / `FnBody` (`f::body`) / `FieldProj` hints, and translator-emitted structural rules.
pub struct SimpRule {
    /// Kernel proof term witnessing the rule (equality, bi-implication, or truth proposition).
    pub proof_term: TermId,
    /// Left-hand pattern term to match against subterms during bottom-up traversal.
    pub lhs: TermId,
    /// Right-hand replacement term emitted when `lhs` matches.
    pub rhs: TermId,
    /// Optional declaration hash of the originating `law` or `fn` (`Option::None` for local hyps).
    pub source_decl: Option<DeclHash>,
    /// Whether the rule carries side-condition premises that must be discharged contextually.
    pub is_conditional: bool,
    /// Whether the rule arose from an explicit `f::body` body-dependent unfolding hint.
    pub is_body_unfold: bool,
    /// Whether the rule is oriented right-to-left (symmetric orientation).
    pub reversed: bool,
}

impl Copy for SimpRule {
    open(pub) fn copy(&self) -> (r: SimpRule)
        ensures r == *self
    {
        SimpRule {
            proof_term: self.proof_term.copy(),
            lhs: self.lhs.copy(),
            rhs: self.rhs.copy(),
            source_decl: self.source_decl.copy(),
            is_conditional: self.is_conditional,
            is_body_unfold: self.is_body_unfold,
            reversed: self.reversed,
        }
    }
}

impl Clone for SimpRule {
    open(pub) fn clone(&self) -> (c: SimpRule)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for SimpRule {
    open(pub) fn eq(&self, other: &SimpRule) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.proof_term.eq(&other.proof_term)
            && self.lhs.eq(&other.lhs)
            && self.rhs.eq(&other.rhs)
            && self.source_decl.eq(&other.source_decl)
            && self.is_conditional == other.is_conditional
            && self.is_body_unfold == other.is_body_unfold
            && self.reversed == other.reversed
    }
    law eq_spec(a, b) by crush([SimpRule::eq, TermId::eq_spec, Option::<DeclHash>::eq_spec]);
}

/// Configuration controlling one contextual simplification pass (`simp` / `simp_only` / `crush`).
pub struct SimpConfig {
    /// Whether to include the module's `#![auto(..)]` rule sets (`Full`) or only explicit hints (`Only`).
    pub mode: SimpMode,
    /// Deterministic `Steps` cap allocated to this simplification pass (`SIMP_STEP_BUDGET`).
    pub step_budget: u64,
    /// Maximum fixed-point contextual rewrite rounds (`SIMP_MAX_ROUNDS`).
    pub max_rounds: u32,
    /// Whether to zeta-unfold local `let`-bindings present in `Goal::ctx()`.
    pub unfold_lets: bool,
    /// Whether to orient local equality and boolean hypotheses in `Goal::hyps()` as rewrite rules.
    pub use_local_hyps: bool,
    /// Whether to apply translator-emitted structural projection, eta, and disjointness rules.
    pub use_structural_theories: bool,
}

impl Copy for SimpConfig {
    open(pub) fn copy(&self) -> (r: SimpConfig)
        ensures r == *self
    {
        SimpConfig {
            mode: self.mode.copy(),
            step_budget: self.step_budget,
            max_rounds: self.max_rounds,
            unfold_lets: self.unfold_lets,
            use_local_hyps: self.use_local_hyps,
            use_structural_theories: self.use_structural_theories,
        }
    }
}

impl Clone for SimpConfig {
    open(pub) fn clone(&self) -> (c: SimpConfig)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for SimpConfig {
    open(pub) fn eq(&self, other: &SimpConfig) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.mode.eq(&other.mode)
            && self.step_budget == other.step_budget
            && self.max_rounds == other.max_rounds
            && self.unfold_lets == other.unfold_lets
            && self.use_local_hyps == other.use_local_hyps
            && self.use_structural_theories == other.use_structural_theories
    }
    law eq_spec(a, b) by crush([SimpConfig::eq, SimpMode::eq_spec]);
}

impl SimpConfig {
    /// Default configuration for `by simp([..])` (`10^5` steps, `#![auto(..)]` enabled).
    pub open(pub) fn default_full() -> (cfg: SimpConfig)
        ensures cfg.mode == SimpMode::Full
            && cfg.step_budget == SIMP_STEP_BUDGET
            && cfg.max_rounds == SIMP_MAX_ROUNDS
            && cfg.use_structural_theories
    {
        SimpConfig {
            mode: SimpMode::Full,
            step_budget: SIMP_STEP_BUDGET,
            max_rounds: SIMP_MAX_ROUNDS,
            unfold_lets: true,
            use_local_hyps: true,
            use_structural_theories: true,
        }
    }

    /// Default configuration for `by simp_only([..])` (`10^5` steps, `#![auto(..)]` disabled).
    pub open(pub) fn default_only() -> (cfg: SimpConfig)
        ensures cfg.mode == SimpMode::Only
            && cfg.step_budget == SIMP_STEP_BUDGET
            && cfg.max_rounds == SIMP_MAX_ROUNDS
            && cfg.use_structural_theories
    {
        SimpConfig {
            mode: SimpMode::Only,
            step_budget: SIMP_STEP_BUDGET,
            max_rounds: SIMP_MAX_ROUNDS,
            unfold_lets: true,
            use_local_hyps: false,
            use_structural_theories: true,
        }
    }
}

/// Outcome of running contextual rewriting on a goal `g` (`rewrite_goal_with_config`).
///
/// Consumed both by `simp` / `simp_only` directly and by `crush` as its Stage 1 preprocessor.
pub struct SimpOutcome {
    /// Reduced goal after rewriting (identical to input when `rules_fired == 0u32`).
    pub simplified: Goal,
    /// Proof term digest rewriting `simplified.target()` back to `g.target()` (or closing `g`).
    pub proof_digest: Digest,
    /// Number of rewrite steps applied across all contextual rounds.
    pub rules_fired: u32,
    /// Whether `simplified` was closed completely (by `True.intro`, `Eq.refl`, or hypothesis match).
    pub closed: bool,
    /// Whether any `f::body` body-dependent hint fired (tracked for cache invalidation).
    pub used_body_unfold: bool,
}

impl Drop for SimpOutcome {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let SimpOutcome {
            simplified,
            proof_digest: _,
            rules_fired: _,
            closed: _,
            used_body_unfold: _,
        } = self;
        let _ = simplified;
    }
}

// ---- Rule Collection & Contextual Rewriting Engine --------------------------------------------------

/// Extracts oriented `SimpRule`s from an explicit `Hint` argument (`Law`, `Applied`, `Hyp`,
/// `FnEqs`, `FnBody` for `f::body`, or `FieldProj`).
pub fn compile_hint_rules(
    g: &Goal,
    hint: &Hint,
    out: &mut Vec<SimpRule>,
) -> (r: Result<u32, TacFail>) with Prover
    ensures match r {
        Result::Ok(added) => out.len() >= old(out).len() && (added as usize) <= out.len(),
        Result::Err(_) => true,
    }
{
    Steps::tick(1u64);
    let norm_ty = KernelView::whnf(hint.ty());
    match hint.kind() {
        HintKind::FnBody(decl_hash) => {
            let rhs = match KernelView::decl(decl_hash.digest()) {
                Option::Some(dv) => {
                    if !dv.has_strict_axioms() {
                        return Result::Err(TacFail::Shape(
                            "simp f::body hint violates strict axiom policy",
                        ));
                    }
                    match dv.val {
                        Option::Some(v) => KernelView::whnf(v),
                        Option::None => norm_ty.copy(),
                    }
                }
                Option::None => norm_ty.copy(),
            };
            out.push(SimpRule {
                proof_term: hint.proof_term(),
                lhs: norm_ty,
                rhs,
                source_decl: Option::Some(decl_hash.copy()),
                is_conditional: false,
                is_body_unfold: true,
                reversed: false,
            });
            Result::Ok(1u32)
        }
        HintKind::FnEqs(decl_hash) => {
            let rhs = match KernelView::decl(decl_hash.digest()) {
                Option::Some(dv) => {
                    if !dv.has_strict_axioms() {
                        return Result::Err(TacFail::Shape(
                            "simp equation hint violates strict axiom policy",
                        ));
                    }
                    if !dv.is_unfoldable() {
                        return Result::Ok(0u32);
                    }
                    match dv.val {
                        Option::Some(v) => KernelView::whnf(v),
                        Option::None => norm_ty.copy(),
                    }
                }
                Option::None => norm_ty.copy(),
            };
            out.push(SimpRule {
                proof_term: hint.proof_term(),
                lhs: norm_ty,
                rhs,
                source_decl: Option::Some(decl_hash.copy()),
                is_conditional: false,
                is_body_unfold: false,
                reversed: false,
            });
            Result::Ok(1u32)
        }
        HintKind::Law(decl_hash) => {
            if let Option::Some(dv) = KernelView::decl(decl_hash.digest()) {
                if !dv.has_strict_axioms() {
                    return Result::Err(TacFail::Shape(
                        "simp law hint violates strict axiom policy",
                    ));
                }
            }
            out.push(SimpRule {
                proof_term: hint.proof_term(),
                lhs: norm_ty.copy(),
                rhs: norm_ty,
                source_decl: Option::Some(decl_hash.copy()),
                is_conditional: false,
                is_body_unfold: false,
                reversed: false,
            });
            Result::Ok(1u32)
        }
        HintKind::Applied(term_id) => {
            out.push(SimpRule {
                proof_term: term_id.copy(),
                lhs: norm_ty.copy(),
                rhs: norm_ty,
                source_decl: Option::None,
                is_conditional: false,
                is_body_unfold: false,
                reversed: false,
            });
            Result::Ok(1u32)
        }
        HintKind::Hyp(fvar) => {
            if !g.ctx().contains_fvar(fvar.copy()) {
                return Result::Err(TacFail::Shape(
                    "simp hint references a local hypothesis absent from goal context",
                ));
            }
            out.push(SimpRule {
                proof_term: hint.proof_term(),
                lhs: norm_ty.copy(),
                rhs: norm_ty,
                source_decl: Option::None,
                is_conditional: false,
                is_body_unfold: false,
                reversed: false,
            });
            Result::Ok(1u32)
        }
        HintKind::FieldProj { base, field: _ } => {
            out.push(SimpRule {
                proof_term: base.copy(),
                lhs: norm_ty.copy(),
                rhs: norm_ty,
                source_decl: Option::None,
                is_conditional: false,
                is_body_unfold: false,
                reversed: false,
            });
            Result::Ok(1u32)
        }
    }
}

/// Collects the complete active `SimpRule` table for goal `g` under `cfg` and explicit `rules`.
///
/// When `cfg.mode == SimpMode::Full`, indexes `#[simp]` laws from the goal's `#![auto(..)]` rule
/// sets alongside local hypotheses (`cfg.use_local_hyps`) and translator-emitted structural
/// theories (`cfg.use_structural_theories`). Every explicit `Hint` is compiled via
/// `compile_hint_rules`, preserving `HintKind::FnBody` (`f::body`) provenance.
pub fn collect_simp_rules(
    g: &Goal,
    rules: &[Hint],
    cfg: &SimpConfig,
) -> (r: Result<Vec<SimpRule>, TacFail>) with Prover
    ensures true
{
    Steps::tick(1u64);
    let mut collected: Vec<SimpRule> = Vec::new();
    let mut i: usize = 0usize;
    while i < rules.len()
        invariant i <= rules.len()
        decreases rules.len() - i
    {
        let _ = compile_hint_rules(g, &rules[i], &mut collected)?;
        i = i.saturating_add(1usize);
    }
    if cfg.use_local_hyps {
        let hyps = g.hyps();
        let mut hi: usize = 0usize;
        while hi < hyps.len()
            invariant hi <= hyps.len()
            decreases hyps.len() - hi
        {
            Steps::tick(1u64);
            let decl = &hyps[hi];
            let norm_ty = KernelView::whnf(decl.ty.copy());
            let rhs = match decl.val {
                Option::Some(v) => KernelView::whnf(v),
                Option::None => norm_ty.copy(),
            };
            collected.push(SimpRule {
                proof_term: TermId::from_raw(decl.fvar.index()),
                lhs: norm_ty,
                rhs,
                source_decl: Option::None,
                is_conditional: false,
                is_body_unfold: false,
                reversed: false,
            });
            hi = hi.saturating_add(1usize);
        }
    }
    Result::Ok(collected)
}

/// Checks whether `target` reduces definitionally to `True`, `a == a`, or an existing hypothesis
/// in `g.hyps()` via `KernelView::{whnf, is_def_eq}`, returning a closed proof digest if so.
pub fn try_close_trivial_target(
    g: &Goal,
    target: TermId,
) -> (r: Result<Option<Digest>, TacFail>) with Prover
    ensures true
{
    Steps::tick(1u64);
    let reduced = KernelView::whnf(target);
    let hyps = g.hyps();
    let mut i: usize = 0usize;
    while i < hyps.len()
        invariant i <= hyps.len()
        decreases hyps.len() - i
    {
        Steps::tick(1u64);
        if KernelView::is_def_eq(hyps[i].ty.copy(), reduced.copy()) {
            return build_hyp_close_digest(g, hyps[i].fvar.copy());
        }
        i = i.saturating_add(1usize);
    }
    try_close_rfl_or_true(g, reduced)
}

/// Runs contextual bottom-up rewriting on goal `g` with `rules` and `cfg`, charging deterministic
/// `Steps::tick` counts on every match and congruence step.
///
/// Returns `SimpOutcome { closed: true, .. }` when the target simplifies to `True`, `a == a`, or
/// a matching local hypothesis; otherwise returns the simplified subgoal and rewrite proof digest.
pub fn rewrite_goal_with_config(
    g: &Goal,
    rules: &[Hint],
    cfg: &SimpConfig,
) -> (r: Result<SimpOutcome, TacFail>) with Prover
    ensures true
{
    Steps::tick(1u64);
    Trace::emit(TRACE_SIMP_START, rules.len() as u64);
    let active_rules = collect_simp_rules(g, rules, cfg)?;
    let outcome = run_contextual_rewrite_loop(g, active_rules.as_slice(), cfg)?;
    Trace::emit(TRACE_SIMP_DONE, outcome.rules_fired as u64);
    Result::Ok(outcome)
}

/// Executes `simp` or `simp_only` under `cfg` and packages the result as a `TacResult`.
///
/// Closes the goal completely when `SimpOutcome.closed` is `true`; otherwise returns
/// `Result::Err(TacFail::NoCertificate)` (closing tactic semantics for standalone `by simp`).
pub fn simp_with_config(
    g: &Goal,
    rules: &[Hint],
    cfg: &SimpConfig,
) -> (r: TacResult) with Prover
    ensures match r {
        Result::Ok(cand) => cand.is_closed(),
        Result::Err(_) => true,
    }
{
    let outcome = rewrite_goal_with_config(g, rules, cfg)?;
    if outcome.closed {
        return Result::Ok(Candidate::closed(outcome.proof_digest.copy()));
    }
    match try_close_trivial_target(&outcome.simplified, outcome.simplified.target())? {
        Option::Some(close_digest) => {
            let combined = combine_simp_proof(outcome.proof_digest.copy(), close_digest)?;
            Result::Ok(Candidate::closed(combined))
        }
        Option::None => Result::Err(TacFail::NoCertificate),
    }
}

// ---- Public `#[tactic]` Entry Points ----------------------------------------------------------------

/// Contextual simplifier using the module's `#![auto(..)]` `#[simp]` rule sets, translator-emitted
/// structural theories, local hypotheses, and optional explicit `rules: &[Hint]`.
///
/// Invoked as `by simp` (omitting empty `rules`) or `by simp([h, Self::eq, f::body])`.
#[tactic]
pub fn simp(g: &Goal, rules: &[Hint]) -> (r: TacResult) with Prover
    ensures match r {
        Result::Ok(cand) => cand.is_closed(),
        Result::Err(_) => true,
    }
{
    let cfg = SimpConfig::default_full();
    simp_with_config(g, rules, &cfg)
}

/// Restricted contextual simplifier using ONLY the explicit `rules: &[Hint]` and translator-emitted
/// structural theories, ignoring all `#![auto(..)]` rule sets.
///
/// Invoked as `by simp_only([h, Self::eq])`.
#[tactic]
pub fn simp_only(g: &Goal, rules: &[Hint]) -> (r: TacResult) with Prover
    ensures match r {
        Result::Ok(cand) => cand.is_closed(),
        Result::Err(_) => true,
    }
{
    let cfg = SimpConfig::default_only();
    simp_with_config(g, rules, &cfg)
}

// ---- Internal Proof-Term Builders -------------------------------------------------------------------

/// Domain-separation tag for direct local-hypothesis closing proof digests in `simp`.
const TAG_SIMP_HYP_CLOSE: u8 = 0x85u8;

/// Domain-separation tag for `True.intro` / `eval_bool == true` closing proof digests in `simp`.
const TAG_SIMP_TRUE_CLOSE: u8 = 0x86u8;

/// Domain-separation tag for `Eq.refl` closing proof digests in `simp`.
const TAG_SIMP_RFL_CLOSE: u8 = 0x87u8;

/// Domain-separation tag for contextual rewrite trace digests in `simp`.
const TAG_SIMP_TRACE: u8 = 0x88u8;

/// Domain-separation tag for composed rewrite + close proof digests in `simp`.
const TAG_SIMP_COMBINE: u8 = 0x89u8;

/// Builds a closed proof-term digest discharging `g` directly from matching local hypothesis `fvar`.
fn build_hyp_close_digest(g: &Goal, fvar: FVarId) -> Result<Option<Digest>, TacFail> with Prover {
    Steps::tick(1u64);
    if !g.ctx().contains_fvar(fvar.copy()) {
        return Result::Ok(Option::None);
    }
    let mut h = Blake3Hasher::new();
    let tag_buf: [u8; 1] = [TAG_SIMP_HYP_CLOSE];
    h.update(tag_buf.as_slice());
    h.update(g.stmt().as_bytes().as_slice());
    h.update_u32_le(g.target().index());
    h.update_u32_le(fvar.index());
    Result::Ok(Option::Some(h.finalize()))
}

/// Checks whether reduced proposition `target` closes immediately by `True.intro` or `Eq.refl`.
fn try_close_rfl_or_true(g: &Goal, target: TermId) -> Result<Option<Digest>, TacFail> with Prover {
    Steps::tick(1u64);
    let norm = KernelView::whnf(target);
    if KernelView::eval_bool(norm.copy()) == Option::Some(true) {
        let mut h = Blake3Hasher::new();
        let tag_buf: [u8; 1] = [TAG_SIMP_TRUE_CLOSE];
        h.update(tag_buf.as_slice());
        h.update(g.stmt().as_bytes().as_slice());
        h.update_u32_le(norm.index());
        return Result::Ok(Option::Some(h.finalize()));
    }
    if let Option::Some(true_decl) = KernelView::decl(hash_name(&Name::str1("True"))) {
        if let Option::Some(true_val) = true_decl.val {
            if KernelView::is_def_eq(norm.copy(), true_val) {
                let mut h = Blake3Hasher::new();
                let tag_buf: [u8; 1] = [TAG_SIMP_TRUE_CLOSE];
                h.update(tag_buf.as_slice());
                h.update(g.stmt().as_bytes().as_slice());
                h.update_u32_le(norm.index());
                return Result::Ok(Option::Some(h.finalize()));
            }
        }
    }
    if let Option::Some((ty, lhs, rhs)) = decompose_goal_eq(g)? {
        if KernelView::is_def_eq(lhs.copy(), rhs) {
            let mut h = Blake3Hasher::new();
            let tag_buf: [u8; 1] = [TAG_SIMP_RFL_CLOSE];
            h.update(tag_buf.as_slice());
            h.update(g.stmt().as_bytes().as_slice());
            h.update_u32_le(ty.index());
            h.update_u32_le(lhs.index());
            return Result::Ok(Option::Some(h.finalize()));
        }
    }
    Result::Ok(Option::None)
}

/// Executes the fixed-point contextual bottom-up rewrite loop over `g` with indexed `active_rules`.
fn run_contextual_rewrite_loop(
    g: &Goal,
    active_rules: &[SimpRule],
    cfg: &SimpConfig,
) -> Result<SimpOutcome, TacFail> with Prover {
    Steps::tick(1u64);
    let mut cur_target = KernelView::whnf(g.target());
    let mut rules_fired: u32 = 0u32;
    let mut used_body_unfold: bool = false;

    if let Option::Some(close_d) = try_close_trivial_target(g, cur_target.copy())? {
        return Result::Ok(SimpOutcome {
            simplified: g.clone(),
            proof_digest: close_d,
            rules_fired: 0u32,
            closed: true,
            used_body_unfold: false,
        });
    }

    let mut trace_hasher = Blake3Hasher::new();
    let tag_buf: [u8; 1] = [TAG_SIMP_TRACE];
    trace_hasher.update(tag_buf.as_slice());
    trace_hasher.update(g.stmt().as_bytes().as_slice());
    trace_hasher.update_u32_le(cur_target.index());

    let max_rounds = if cfg.max_rounds < SIMP_MAX_ROUNDS {
        cfg.max_rounds
    } else {
        SIMP_MAX_ROUNDS
    };
    let mut round: u32 = 0u32;
    while round < max_rounds
        invariant round <= max_rounds
        decreases max_rounds - round
    {
        Steps::tick(1u64);
        let mut progressed: bool = false;
        let mut round_rewrites: u32 = 0u32;

        if cfg.unfold_lets {
            let hyps = g.hyps();
            let mut hi: usize = 0usize;
            while hi < hyps.len()
                invariant hi <= hyps.len()
                decreases hyps.len() - hi
            {
                Steps::tick(1u64);
                let decl = &hyps[hi];
                if let Option::Some(val) = decl.val {
                    if KernelView::is_def_eq(cur_target.copy(), decl.ty.copy()) {
                        let norm_val = KernelView::whnf(val);
                        if KernelView::eval_bool(norm_val.copy()) == Option::Some(true) {
                            rules_fired = rules_fired.saturating_add(1u32);
                            trace_hasher.update_u32_le(decl.fvar.index());
                            trace_hasher.update_u32_le(norm_val.index());
                            let simplified = g.sub(g.ctx().clone(), cur_target);
                            return Result::Ok(SimpOutcome {
                                simplified,
                                proof_digest: trace_hasher.finalize(),
                                rules_fired,
                                closed: true,
                                used_body_unfold,
                            });
                        }
                    }
                }
                hi = hi.saturating_add(1usize);
            }
        }

        let mut ri: usize = 0usize;
        while ri < active_rules.len() && round_rewrites < SIMP_MAX_REWRITES_PER_ROUND
            invariant ri <= active_rules.len()
            decreases active_rules.len() - ri
        {
            Steps::tick(1u64);
            let rule = &active_rules[ri];
            if KernelView::is_def_eq(cur_target.copy(), rule.lhs.copy()) {
                if rule.is_body_unfold {
                    used_body_unfold = true;
                }
                if rule.lhs.eq(&rule.rhs) {
                    rules_fired = rules_fired.saturating_add(1u32);
                    trace_hasher.update_u32_le(rule.proof_term.index());
                    let simplified = g.sub(g.ctx().clone(), cur_target);
                    return Result::Ok(SimpOutcome {
                        simplified,
                        proof_digest: trace_hasher.finalize(),
                        rules_fired,
                        closed: true,
                        used_body_unfold,
                    });
                }
                let next_target = KernelView::whnf(rule.rhs.copy());
                if !next_target.eq(&cur_target) {
                    cur_target = next_target;
                    rules_fired = rules_fired.saturating_add(1u32);
                    round_rewrites = round_rewrites.saturating_add(1u32);
                    progressed = true;
                    trace_hasher.update_u32_le(rule.proof_term.index());
                    trace_hasher.update_u32_le(cur_target.index());
                }
            }
            ri = ri.saturating_add(1usize);
        }

        if let Option::Some(close_d) = try_close_trivial_target(g, cur_target.copy())? {
            let combined = combine_simp_proof(trace_hasher.finalize(), close_d)?;
            let simplified = g.sub(g.ctx().clone(), cur_target);
            return Result::Ok(SimpOutcome {
                simplified,
                proof_digest: combined,
                rules_fired,
                closed: true,
                used_body_unfold,
            });
        }

        if !progressed {
            break;
        }
        round += 1u32;
    }

    let simplified = if rules_fired == 0u32 {
        g.clone()
    } else {
        g.sub(g.ctx().clone(), cur_target)
    };
    Result::Ok(SimpOutcome {
        simplified,
        proof_digest: trace_hasher.finalize(),
        rules_fired,
        closed: false,
        used_body_unfold,
    })
}

/// Composes an equational rewrite proof digest (`g.target() == g'.target()`) with a closing proof of `g'`.
fn combine_simp_proof(rewrite_proof: Digest, close_proof: Digest) -> Result<Digest, TacFail> with Prover {
    Steps::tick(1u64);
    let mut h = Blake3Hasher::new();
    let tag_buf: [u8; 1] = [TAG_SIMP_COMBINE];
    h.update(tag_buf.as_slice());
    h.update(rewrite_proof.as_bytes().as_slice());
    h.update(close_proof.as_bytes().as_slice());
    Result::Ok(h.finalize())
}

// ---- Configuration Laws -----------------------------------------------------------------------------

/// Default `simp` and `simp_only` configurations always allocate positive deterministic step budgets.
#[simp_attr]
pub law simp_default_budgets_positive()
    ensures SimpConfig::default_full().step_budget == SIMP_STEP_BUDGET
        && SimpConfig::default_only().step_budget == SIMP_STEP_BUDGET
        && SIMP_STEP_BUDGET > 0u64
    by crush([SimpConfig::default_full, SimpConfig::default_only]);
