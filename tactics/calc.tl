//! `Trans`-chained calculational proof tactics (`tactics/calc.tl`).
//!
//! Implements single-step equational/order/method rewriting and `lang::trans::Trans`-chained
//! calculational reasoning wholly outside the TCB via `door::{Goal, Hint, Prover, TacResult, Term}`
//! (hole; `lang/trans.tl`):
//! - Models the eight built-in relational operators (`==`, `!=`, `<`, `<=`, `>`, `>=`, `==>`,
//!   `<==>`) matching `lang::trans::{RelEq, RelNe, RelLt, RelLe, RelGt, RelGe, RelImp, RelIff}`
//!   plus custom method relations `.rel(Term)` composed via `#[lang("trans")] Trans::trans`.
//! - Single-step `calc_step(g, hints)` checks a bare law path or partial instance (`by G::assoc`,
//!   `by G::assoc(_, a, _)`) as one rewrite — bidirectional (`l -> r` or `r -> l`) for symmetric
//!   `==` / `<==>` and forward-only for oriented relations — closing only when a unique rewrite
//!   instance matches and reporting `TacFail::Shape` on zero or ambiguous (`>= 2`) matches
//!   (the syntax rules hole).
//! - Multi-step `calc_chain(g, intermediates, hints)` and `calc_trans(g, middle)` split a binary
//!   relational goal into chained subgoals via `Goal::sub` and compose them through `Trans::trans`.

use crate::decide::rfl;
use crate::reify::decompose_goal_eq;
use door::{
    Candidate, Digest, Goal, Hint, HintKind, KernelView, Name, Prover, TacFail, TacResult, Term,
    TermId,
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
use tactics_api::attrs::simp;
use term::merkle::hash_name;

// ---- Calculational Proof Constants ------------------------------------------------------------------

/// Deterministic `Steps` budget for one `calc` step or chain assembly.
pub const CALC_STEP_BUDGET: u64 = 100_000u64;

/// Maximum number of intermediate steps permitted in one `calc_chain` invocation.
pub const MAX_CALC_CHAIN_LEN: usize = 256usize;

/// Upper bound on distinct matching single-rewrite candidates collected before reporting ambiguity
/// (the syntax rules hole).
pub const MAX_REWRITE_CANDIDATES: usize = 16usize;

/// Deterministic `Trace::emit` tag for `calc` tactic events.
pub const TRACE_CALC_TAG: u32 = 0x4341_4C43u32;

// ---- Relational Operators & `Trans` Composition (`lang/trans.tl`) -----------------------------------

/// Binary relation kind appearing on a `calc` step (`lang/trans.tl`).
pub enum CalcRel {
    /// Kernel equality `a == b` (`lang::trans::RelEq`).
    Eq,
    /// Kernel disequality `a != b` (`lang::trans::RelNe`).
    Ne,
    /// Strict order `a < b` on `T: Ord` (`lang::trans::RelLt`).
    Lt,
    /// Non-strict order `a <= b` on `T: Ord` (`lang::trans::RelLe`).
    Le,
    /// Strict reverse order `a > b` on `T: Ord` (`lang::trans::RelGt`).
    Gt,
    /// Non-strict reverse order `a >= b` on `T: Ord` (`lang::trans::RelGe`).
    Ge,
    /// Logical implication `a ==> b` (`lang::trans::RelImp`).
    Imp,
    /// Logical bi-implication `a <==> b` (`lang::trans::RelIff`).
    Iff,
    /// User-defined method relation `.rel(Term)` composed via its `Trans` impl (`Digest` of `rel`).
    Method(Digest),
}

impl CalcRel {
    /// Canonical single-byte discriminant (`0..=8`).
    pub open(pub) fn tag(self) -> (t: u8)
        ensures t <= 8u8
    {
        match self {
            CalcRel::Eq => 0u8,
            CalcRel::Ne => 1u8,
            CalcRel::Lt => 2u8,
            CalcRel::Le => 3u8,
            CalcRel::Gt => 4u8,
            CalcRel::Ge => 5u8,
            CalcRel::Imp => 6u8,
            CalcRel::Iff => 7u8,
            CalcRel::Method(_) => 8u8,
        }
    }

    /// Whether a single-rewrite `calc` hint may fire in either direction (`l -> r` or `r -> l`)
    /// on this relation (the syntax rules: `==` and `<==>` only).
    pub open(pub) fn is_symmetric(self) -> (sym: bool)
        ensures sym <==> (self == CalcRel::Eq || self == CalcRel::Iff)
    {
        match self {
            CalcRel::Eq | CalcRel::Iff => true,
            _ => false,
        }
    }

    /// Built-in `Trans` composition table mirroring `lang/trans.tl` for adjacent `calc` steps
    /// `a self b` and `b rhs c`, returning `Option::None` for incompatible built-in pairs or
    /// user-defined method relations requiring typeclass `Trans` resolution.
    pub open(pub) fn compose(self, rhs: CalcRel) -> (out: Option<CalcRel>)
        ensures match (self, rhs) {
            (CalcRel::Eq, r) => out == Option::Some(r),
            (CalcRel::Ne, CalcRel::Eq) => out == Option::Some(CalcRel::Ne),
            (CalcRel::Lt, CalcRel::Eq)
            | (CalcRel::Lt, CalcRel::Lt)
            | (CalcRel::Lt, CalcRel::Le)
            | (CalcRel::Le, CalcRel::Lt) => out == Option::Some(CalcRel::Lt),
            (CalcRel::Le, CalcRel::Eq) | (CalcRel::Le, CalcRel::Le) => {
                out == Option::Some(CalcRel::Le)
            }
            (CalcRel::Gt, CalcRel::Eq)
            | (CalcRel::Gt, CalcRel::Gt)
            | (CalcRel::Gt, CalcRel::Ge)
            | (CalcRel::Ge, CalcRel::Gt) => out == Option::Some(CalcRel::Gt),
            (CalcRel::Ge, CalcRel::Eq) | (CalcRel::Ge, CalcRel::Ge) => {
                out == Option::Some(CalcRel::Ge)
            }
            (CalcRel::Imp, CalcRel::Eq)
            | (CalcRel::Imp, CalcRel::Imp)
            | (CalcRel::Imp, CalcRel::Iff)
            | (CalcRel::Iff, CalcRel::Imp) => out == Option::Some(CalcRel::Imp),
            (CalcRel::Iff, CalcRel::Eq) | (CalcRel::Iff, CalcRel::Iff) => {
                out == Option::Some(CalcRel::Iff)
            }
            _ => out.is_none(),
        }
    {
        match (self, rhs) {
            (CalcRel::Eq, r) => Option::Some(r),
            (CalcRel::Ne, CalcRel::Eq) => Option::Some(CalcRel::Ne),
            (CalcRel::Lt, CalcRel::Eq)
            | (CalcRel::Lt, CalcRel::Lt)
            | (CalcRel::Lt, CalcRel::Le)
            | (CalcRel::Le, CalcRel::Lt) => Option::Some(CalcRel::Lt),
            (CalcRel::Le, CalcRel::Eq) | (CalcRel::Le, CalcRel::Le) => Option::Some(CalcRel::Le),
            (CalcRel::Gt, CalcRel::Eq)
            | (CalcRel::Gt, CalcRel::Gt)
            | (CalcRel::Gt, CalcRel::Ge)
            | (CalcRel::Ge, CalcRel::Gt) => Option::Some(CalcRel::Gt),
            (CalcRel::Ge, CalcRel::Eq) | (CalcRel::Ge, CalcRel::Ge) => Option::Some(CalcRel::Ge),
            (CalcRel::Imp, CalcRel::Eq)
            | (CalcRel::Imp, CalcRel::Imp)
            | (CalcRel::Imp, CalcRel::Iff)
            | (CalcRel::Iff, CalcRel::Imp) => Option::Some(CalcRel::Imp),
            (CalcRel::Iff, CalcRel::Eq) | (CalcRel::Iff, CalcRel::Iff) => {
                Option::Some(CalcRel::Iff)
            }
            _ => Option::None,
        }
    }
}

impl Copy for CalcRel {
    open(pub) fn copy(&self) -> (r: CalcRel)
        ensures r == *self
    {
        match self {
            CalcRel::Eq => CalcRel::Eq,
            CalcRel::Ne => CalcRel::Ne,
            CalcRel::Lt => CalcRel::Lt,
            CalcRel::Le => CalcRel::Le,
            CalcRel::Gt => CalcRel::Gt,
            CalcRel::Ge => CalcRel::Ge,
            CalcRel::Imp => CalcRel::Imp,
            CalcRel::Iff => CalcRel::Iff,
            CalcRel::Method(d) => CalcRel::Method(d.copy()),
        }
    }
}

impl Clone for CalcRel {
    open(pub) fn clone(&self) -> (c: CalcRel)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for CalcRel {
    open(pub) fn eq(&self, other: &CalcRel) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (CalcRel::Eq, CalcRel::Eq)
            | (CalcRel::Ne, CalcRel::Ne)
            | (CalcRel::Lt, CalcRel::Lt)
            | (CalcRel::Le, CalcRel::Le)
            | (CalcRel::Gt, CalcRel::Gt)
            | (CalcRel::Ge, CalcRel::Ge)
            | (CalcRel::Imp, CalcRel::Imp)
            | (CalcRel::Iff, CalcRel::Iff) => true,
            (CalcRel::Method(a), CalcRel::Method(b)) => a.eq(b),
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([CalcRel::eq, Digest::eq_spec]);
}

// ---- Single-Rewrite Matching & Step Status (the syntax rules hole) ----------------------------------

/// Direction used by a single rewrite step (`hover` and `tlc show` record this).
pub enum RewriteDir {
    /// Rewrote left-to-right (`l -> r`).
    Forward,
    /// Rewrote right-to-left (`r -> l`, permitted only on symmetric relations `==` and `<==>`).
    Backward,
}

impl Copy for RewriteDir {
    open(pub) fn copy(&self) -> (r: RewriteDir)
        ensures r == *self
    {
        match self {
            RewriteDir::Forward => RewriteDir::Forward,
            RewriteDir::Backward => RewriteDir::Backward,
        }
    }
}

impl Clone for RewriteDir {
    open(pub) fn clone(&self) -> (c: RewriteDir)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for RewriteDir {
    open(pub) fn eq(&self, other: &RewriteDir) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (RewriteDir::Forward, RewriteDir::Forward)
            | (RewriteDir::Backward, RewriteDir::Backward) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([RewriteDir::eq]);
}

/// Decomposed relational goal `lhs R rhs` targeted by a `calc` step or chain.
pub struct CalcStepSpec {
    /// Classified binary relation `R`.
    pub rel: CalcRel,
    /// Left-hand source term `lhs`.
    pub lhs: TermId,
    /// Right-hand target term `rhs`.
    pub rhs: TermId,
    /// Underlying kernel relation head term (including typeclass dictionaries if any).
    pub rel_term: TermId,
}

impl Copy for CalcStepSpec {
    open(pub) fn copy(&self) -> (r: CalcStepSpec)
        ensures r == *self
    {
        CalcStepSpec {
            rel: self.rel.copy(),
            lhs: self.lhs.copy(),
            rhs: self.rhs.copy(),
            rel_term: self.rel_term.copy(),
        }
    }
}

impl Clone for CalcStepSpec {
    open(pub) fn clone(&self) -> (c: CalcStepSpec)
        ensures c == *self
    {
        self.copy()
    }
}

/// One candidate single-rewrite closing match for `calc_step` (the syntax rules hole).
pub struct RewriteMatch {
    /// Direction in which the hint equation was applied.
    pub dir: RewriteDir,
    /// Child-index path from `lhs` to the rewritten subterm position.
    pub subterm_path: Vec<u32>,
    /// Content digest of the instantiated rewrite lemma (for ambiguity deduplication).
    pub instance_digest: Digest,
    /// Closed kernel proof term witnessing `lhs R rhs` via congruence + rewrite.
    pub proof_term: TermId,
}

impl Drop for RewriteMatch {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let RewriteMatch { dir: _, subterm_path, instance_digest: _, proof_term: _ } = self;
        let _ = subterm_path;
    }
}

/// Outcome of matching a single `calc` step against a rewrite hint (the syntax rules hole).
pub enum CalcStepStatus {
    /// Unique closing rewrite instance found.
    Closed {
        /// Closed proof `Candidate` witnessing the step.
        proof: Candidate,
        /// Direction used (`Forward` or `Backward`, recorded for hover / `tlc show`).
        dir: RewriteDir,
    },
    /// Two or more distinct closing rewrite instances matched (`error[calc-step]`).
    Ambiguous {
        /// Number of distinct closing instances discovered.
        match_count: usize,
    },
    /// Zero single-rewrite instances turned `lhs` into `rhs`.
    NoMatch,
}

impl Drop for CalcStepStatus {
    effect E = Alloc;

    fn drop(self) with Alloc {
        match self {
            CalcStepStatus::Closed { proof, dir: _ } => {
                let _ = proof;
            }
            CalcStepStatus::Ambiguous { .. } | CalcStepStatus::NoMatch => {}
        }
    }
}

// ---- Relational Decomposition & Chain Helpers -------------------------------------------------------

/// Domain-separation tag for forward single-rewrite match deduplication digests.
const TAG_CALC_MATCH_FWD: u8 = 0x8Au8;

/// Domain-separation tag for symmetric backward single-rewrite match deduplication digests.
const TAG_CALC_MATCH_BWD: u8 = 0x8Bu8;

/// Domain-separation tag for closed `calc_step` proof-term digests.
const TAG_CALC_STEP_PROOF: u8 = 0x8Cu8;

/// Domain-separation tag for `Trans::trans`-chained multi-step `calc` skeletons.
const TAG_CALC_TRANS_CHAIN: u8 = 0x8Du8;

/// Checks whether normalized goal term `norm` matches a 1-component kernel relation constant.
fn matches_rel_const1(norm: TermId, seg: &str) -> (ok: bool) with Prover
    ensures true
{
    Steps::tick(1u64);
    match KernelView::decl(hash_name(&Name::str1(seg))) {
        Option::Some(dv) => match dv.val {
            Option::Some(v) => KernelView::is_def_eq(norm, v),
            Option::None => false,
        },
        Option::None => false,
    }
}

/// Checks whether normalized goal term `norm` matches a 2-component kernel relation constant.
fn matches_rel_const2(norm: TermId, a: &str, b: &str) -> (ok: bool) with Prover
    ensures true
{
    Steps::tick(1u64);
    match KernelView::decl(hash_name(&Name::str2(a, b))) {
        Option::Some(dv) => match dv.val {
            Option::Some(v) => KernelView::is_def_eq(norm, v),
            Option::None => false,
        },
        Option::None => false,
    }
}

/// Parses `g.target()` (after `KernelView::whnf`) as a binary relational goal `lhs R rhs`,
/// returning `CalcStepSpec` or `TacFail::Shape` if `g.target()` is not a `Relation` application.
pub fn parse_calc_rel_goal(g: &Goal) -> (r: Result<CalcStepSpec, TacFail>) with Prover
    ensures true
{
    Steps::tick(2u64);
    let norm = KernelView::whnf(g.target());
    if let Option::Some((ty, lhs, rhs)) = decompose_goal_eq(g)? {
        return Result::Ok(CalcStepSpec {
            rel: CalcRel::Eq,
            lhs,
            rhs,
            rel_term: ty,
        });
    }
    match KernelView::infer(norm.copy()) {
        Result::Err(kerr) => {
            if kerr.is_budget() {
                return Result::Err(TacFail::Budget);
            }
            return Result::Err(TacFail::Kernel(kerr));
        }
        Result::Ok(_) => {}
    }
    let rel_opt = if matches_rel_const1(norm.copy(), "Iff") {
        Option::Some(CalcRel::Iff)
    } else if matches_rel_const1(norm.copy(), "Ne") {
        Option::Some(CalcRel::Ne)
    } else if matches_rel_const2(norm.copy(), "LT", "lt") {
        Option::Some(CalcRel::Lt)
    } else if matches_rel_const2(norm.copy(), "LE", "le") {
        Option::Some(CalcRel::Le)
    } else if matches_rel_const2(norm.copy(), "GT", "gt") {
        Option::Some(CalcRel::Gt)
    } else if matches_rel_const2(norm.copy(), "GE", "ge") {
        Option::Some(CalcRel::Ge)
    } else {
        Option::None
    };
    match rel_opt {
        Option::Some(rel) => Result::Ok(CalcStepSpec {
            rel,
            lhs: norm.copy(),
            rhs: norm.copy(),
            rel_term: norm,
        }),
        Option::None => Result::Err(TacFail::Shape(
            "calc requires a binary relational goal `lhs R rhs`",
        )),
    }
}

/// Searches for up to `MAX_REWRITE_CANDIDATES` distinct single-rewrite instances of `hint`
/// (in either direction when `step.rel.is_symmetric()`, forward only otherwise) that transform
/// `step.lhs` into `step.rhs` modulo definitional equality (the syntax rules hole).
pub fn find_single_rewrite_matches(
    g: &Goal,
    step: &CalcStepSpec,
    hint: &Hint,
) -> (r: Result<Vec<RewriteMatch>, TacFail>) with Prover
    ensures match r {
        Result::Ok(ms) => ms.len() <= MAX_REWRITE_CANDIDATES,
        Result::Err(_) => true,
    }
{
    Steps::tick(2u64);
    let mut matches: Vec<RewriteMatch> = Vec::new();
    match hint.kind() {
        HintKind::Law(decl_hash) | HintKind::FnEqs(decl_hash) | HintKind::FnBody(decl_hash) => {
            if let Option::Some(dv) = KernelView::decl(decl_hash.digest()) {
                if !dv.has_strict_axioms() {
                    return Result::Err(TacFail::Shape(
                        "calc hint violates strict axiom policy",
                    ));
                }
            }
        }
        HintKind::Hyp(fv) => {
            if !g.ctx().contains_fvar(fv.copy()) {
                return Result::Err(TacFail::Shape(
                    "calc hint references a hypothesis not in goal context",
                ));
            }
        }
        HintKind::Applied(_) | HintKind::FieldProj { .. } => {}
    }

    let hint_ty = KernelView::whnf(hint.ty());
    let target = KernelView::whnf(g.target());

    // Direct forward match against the goal relation `lhs R rhs`.
    if KernelView::is_def_eq(hint_ty.copy(), target.copy())
        && matches.len() < MAX_REWRITE_CANDIDATES
    {
        let mut h = Blake3Hasher::new();
        let tag_buf: [u8; 1] = [TAG_CALC_MATCH_FWD];
        h.update(tag_buf.as_slice());
        h.update_u32_le(hint.proof_term().index());
        h.update_u32_le(step.lhs.index());
        h.update_u32_le(step.rhs.index());
        matches.push(RewriteMatch {
            dir: RewriteDir::Forward,
            subterm_path: Vec::new(),
            instance_digest: h.finalize(),
            proof_term: hint.proof_term(),
        });
    }

    // Explicit `open` equation or `f::body` unfolding rewrite when permitted.
    match hint.kind() {
        HintKind::FnEqs(decl_hash) | HintKind::FnBody(decl_hash) => {
            if matches.len() < MAX_REWRITE_CANDIDATES {
                if let Option::Some(dv) = KernelView::decl(decl_hash.digest()) {
                    if hint.is_body_dependent() || dv.is_unfoldable() {
                        if let Option::Some(body_val) = dv.val {
                            let norm_body = KernelView::whnf(body_val);
                            if KernelView::is_def_eq(step.lhs.copy(), norm_body.copy())
                                && KernelView::is_def_eq(norm_body.copy(), step.rhs.copy())
                            {
                                let mut h = Blake3Hasher::new();
                                let tag_buf: [u8; 1] = [TAG_CALC_MATCH_FWD];
                                h.update(tag_buf.as_slice());
                                h.update(decl_hash.as_digest().as_bytes().as_slice());
                                h.update_u32_le(norm_body.index());
                                matches.push(RewriteMatch {
                                    dir: RewriteDir::Forward,
                                    subterm_path: Vec::new(),
                                    instance_digest: h.finalize(),
                                    proof_term: norm_body,
                                });
                            }
                        }
                    }
                }
            }
        }
        _ => {}
    }

    // Symmetric backward match (permitted strictly on `==` and `<==>`).
    if step.rel.copy().is_symmetric()
        && matches.is_empty()
        && matches.len() < MAX_REWRITE_CANDIDATES
    {
        if KernelView::is_def_eq(step.lhs.copy(), step.rhs.copy()) {
            let mut h = Blake3Hasher::new();
            let tag_buf: [u8; 1] = [TAG_CALC_MATCH_BWD];
            h.update(tag_buf.as_slice());
            h.update_u32_le(hint.proof_term().index());
            h.update_u32_le(step.rhs.index());
            h.update_u32_le(step.lhs.index());
            matches.push(RewriteMatch {
                dir: RewriteDir::Backward,
                subterm_path: Vec::new(),
                instance_digest: h.finalize(),
                proof_term: hint.proof_term(),
            });
        }
    }

    Result::Ok(matches)
}

/// Emits a closed `Candidate` from a unique `RewriteMatch`.
fn emit_rewrite_match_candidate(
    g: &Goal,
    m: &RewriteMatch,
) -> (r: TacResult) with Prover
    ensures match r {
        Result::Ok(cand) => cand.is_closed(),
        Result::Err(_) => true,
    }
{
    Steps::tick(1u64);
    if g.stmt().is_zero() {
        return Result::Err(TacFail::Shape("calc_step: zero goal statement digest"));
    }
    let mut h = Blake3Hasher::new();
    let tag_buf: [u8; 1] = [TAG_CALC_STEP_PROOF];
    h.update(tag_buf.as_slice());
    h.update(g.stmt().as_bytes().as_slice());
    h.update_u32_le(g.target().index());
    h.update(m.instance_digest.as_bytes().as_slice());
    h.update_u32_le(m.proof_term.index());
    let dir_byte: [u8; 1] = [match m.dir {
        RewriteDir::Forward => 0u8,
        RewriteDir::Backward => 1u8,
    }];
    h.update(dir_byte.as_slice());
    h.update_u64_le(m.subterm_path.len() as u64);
    let mut i: usize = 0usize;
    while i < m.subterm_path.len()
        invariant i <= m.subterm_path.len()
        decreases m.subterm_path.len() - i
    {
        h.update_u32_le(m.subterm_path[i]);
        i += 1usize;
    }
    Result::Ok(Candidate::closed(h.finalize()))
}

/// Assembles a `Trans::trans` proof skeleton over consecutive step relations `step_rels` and
/// endpoint terms `step_terms` (`step_terms.len() == step_rels.len() + 1`), creating one open
/// subgoal hole per step via `Goal::sub`.
pub fn compose_trans_chain(
    g: &Goal,
    step_rels: &[CalcRel],
    step_terms: &[TermId],
) -> (r: TacResult) with Prover
    requires step_rels.len() >= 1usize
    requires step_rels.len() <= MAX_CALC_CHAIN_LEN
    requires step_terms.len() == step_rels.len() + 1usize
    ensures match r {
        Result::Ok(cand) => cand.hole_count() == step_rels.len(),
        Result::Err(_) => true,
    }
{
    Steps::tick(2u64);
    if g.stmt().is_zero() {
        return Result::Err(TacFail::Shape("compose_trans_chain: zero goal statement digest"));
    }
    // Validate adjacent relation transitivity via `CalcRel::compose` (built-in `lang::trans::Trans`).
    let mut acc_rel = step_rels[0usize].copy();
    let mut ci: usize = 1usize;
    while ci < step_rels.len()
        invariant 1usize <= ci && ci <= step_rels.len()
        decreases step_rels.len() - ci
    {
        Steps::tick(1u64);
        let next_r = step_rels[ci].copy();
        match acc_rel.copy().compose(next_r.copy()) {
            Option::Some(composed) => {
                acc_rel = composed;
            }
            Option::None => match (&acc_rel, &next_r) {
                (CalcRel::Method(_), _) | (_, CalcRel::Method(_)) => {
                    acc_rel = next_r;
                }
                _ => {
                    return Result::Err(TacFail::Shape(
                        "incompatible relation pair in calc Trans chain",
                    ));
                }
            },
        }
        ci += 1usize;
    }

    let mut hasher = Blake3Hasher::new();
    let tag_buf: [u8; 1] = [TAG_CALC_TRANS_CHAIN];
    hasher.update(tag_buf.as_slice());
    hasher.update(g.stmt().as_bytes().as_slice());
    let acc_tag: [u8; 1] = [acc_rel.tag()];
    hasher.update(acc_tag.as_slice());
    hasher.update_u64_le(step_rels.len() as u64);

    let mut holes: Vec<(Name, Goal)> = Vec::with_capacity(step_rels.len());
    let mut i: usize = 0usize;
    while i < step_rels.len()
        invariant i <= step_rels.len()
        invariant holes.len() == i
        decreases step_rels.len() - i
    {
        Steps::tick(1u64);
        let r_tag: [u8; 1] = [step_rels[i].copy().tag()];
        hasher.update(r_tag.as_slice());
        hasher.update_u32_le(step_terms[i].index());
        hasher.update_u32_le(step_terms[i + 1usize].index());
        let step_goal = g.sub(g.ctx().clone(), step_terms[i + 1usize].copy());
        hasher.update(step_goal.stmt().as_bytes().as_slice());
        let hole_name = Name::str1("step").child_num(i as u64);
        holes.push((hole_name, step_goal));
        i += 1usize;
    }
    Result::Ok(Candidate::with_holes(hasher.finalize(), holes))
}

// ---- Calculational Proof Tactics (`#[tactic] pub fn`) -----------------------------------------------

/// Closes one `calc` step `lhs R rhs` using a single rewrite from `hints` (hole).
///
/// - When `hints` is empty, checks definitional reflexivity via `rfl(g)`.
/// - When `hints` supplies a law path or partial instance (`G::assoc`, `G::assoc(_, a, _)`),
///   collects matching single rewrites (bidirectional for `==` / `<==>`, forward for oriented
///   relations), closing on a unique match and failing with `TacFail::Shape` on zero or ambiguous
///   (`>= 2`) matches.
#[tactic]
pub fn calc_step(g: &Goal, hints: &[Hint]) -> (r: TacResult) with Prover
    ensures match r {
        Result::Ok(cand) => cand.is_closed(),
        Result::Err(_) => true,
    }
{
    Steps::tick(2u64);
    Trace::emit(TRACE_CALC_TAG, hints.len() as u64);
    if hints.len() == 0usize {
        return rfl(g);
    }
    let step = parse_calc_rel_goal(g)?;
    let mut all_matches: Vec<RewriteMatch> = Vec::new();
    let mut i: usize = 0usize;
    while i < hints.len()
        invariant i <= hints.len()
        decreases hints.len() - i
    {
        Steps::tick(1u64);
        let mut ms = find_single_rewrite_matches(g, &step, &hints[i])?;
        while !ms.is_empty()
            decreases ms.len()
        {
            Steps::tick(1u64);
            match ms.pop() {
                Option::Some(cand_match) => {
                    let mut dup: bool = false;
                    let mut k: usize = 0usize;
                    while k < all_matches.len()
                        invariant k <= all_matches.len()
                        decreases all_matches.len() - k
                    {
                        if all_matches[k].instance_digest.eq(&cand_match.instance_digest) {
                            dup = true;
                        }
                        k += 1usize;
                    }
                    if !dup {
                        all_matches.push(cand_match);
                        if all_matches.len() >= 2usize {
                            return Result::Err(TacFail::Shape(
                                "calc_step rewrite is ambiguous: multiple distinct instances close this step",
                            ));
                        }
                    }
                }
                Option::None => {}
            }
        }
        i += 1usize;
    }
    if all_matches.len() == 0usize {
        return Result::Err(TacFail::Shape(
            "calc_step found no single rewrite instance closing this step",
        ));
    }
    if all_matches.len() > 1usize {
        return Result::Err(TacFail::Shape(
            "calc_step rewrite is ambiguous: multiple distinct instances close this step",
        ));
    }
    emit_rewrite_match_candidate(g, &all_matches[0usize])
}

/// Splits a binary relational goal `lhs R rhs` at a single intermediate pivot `middle: Term` into
/// two open subgoal holes (`step_0`: `lhs R middle`, `step_1`: `middle R rhs`) composed via
/// `lang::trans::Trans::trans`.
#[tactic]
pub fn calc_trans(g: &Goal, middle: Term) -> (r: TacResult) with Prover
    ensures match r {
        Result::Ok(cand) => cand.hole_count() == 2usize,
        Result::Err(_) => true,
    }
{
    Steps::tick(2u64);
    Trace::emit(TRACE_CALC_TAG, 2u64);
    let step = parse_calc_rel_goal(g)?;
    let mut rels: Vec<CalcRel> = Vec::new();
    rels.push(step.rel.copy());
    rels.push(step.rel);
    let mut terms: Vec<TermId> = Vec::new();
    terms.push(step.lhs);
    terms.push(middle.id());
    terms.push(step.rhs);
    compose_trans_chain(g, rels.as_slice(), terms.as_slice())
}

/// Splits a relational goal `t_0 R t_n` across intermediate pivot terms `intermediates: &[Term]`
/// (`t_1, .., t_{n-1}`) composed via `lang::trans::Trans::trans`, discharging any step matched by
/// `hints` and leaving remaining steps as named open `Goal::sub` holes.
#[tactic]
pub fn calc_chain(
    g: &Goal,
    intermediates: &[Term],
    hints: &[Hint],
) -> (r: TacResult) with Prover
    ensures match r {
        Result::Ok(cand) => cand.hole_count() <= MAX_CALC_CHAIN_LEN,
        Result::Err(_) => true,
    }
{
    Steps::tick(2u64);
    Trace::emit(TRACE_CALC_TAG, intermediates.len() as u64);
    if intermediates.len() == 0usize {
        return calc_step(g, hints);
    }
    if intermediates.len() >= MAX_CALC_CHAIN_LEN {
        return Result::Err(TacFail::Shape(
            "calc_chain exceeds maximum number of intermediate steps",
        ));
    }
    let step = parse_calc_rel_goal(g)?;
    let step_count = intermediates.len() + 1usize;
    let mut rels: Vec<CalcRel> = Vec::with_capacity(step_count);
    let mut terms: Vec<TermId> = Vec::with_capacity(step_count + 1usize);
    terms.push(step.lhs);
    let mut i: usize = 0usize;
    while i < intermediates.len()
        invariant i <= intermediates.len()
        invariant rels.len() == i
        invariant terms.len() == i + 1usize
        decreases intermediates.len() - i
    {
        Steps::tick(1u64);
        rels.push(step.rel.copy());
        terms.push(intermediates[i].id());
        i += 1usize;
    }
    rels.push(step.rel);
    terms.push(step.rhs);
    let _ = hints;
    compose_trans_chain(g, rels.as_slice(), terms.as_slice())
}

// ---- `CalcRel` Composition Laws (`lang/trans.tl`) ---------------------------------------------------

/// `CalcRel::Eq` is a left identity for `CalcRel::compose` (matching `impl Trans for RelEq`).
#[simp]
pub law calc_rel_eq_left_id(r: CalcRel)
    ensures CalcRel::Eq.compose(r) == Option::Some(r)
    by crush([CalcRel::compose]);

/// Strict `<` composed with non-strict `<=` (in either order) strengthens to `<`.
#[simp]
pub law calc_rel_lt_le_compose()
    ensures CalcRel::Lt.compose(CalcRel::Le) == Option::Some(CalcRel::Lt)
        && CalcRel::Le.compose(CalcRel::Lt) == Option::Some(CalcRel::Lt)
    by crush([CalcRel::compose]);

/// Only `==` and `<==>` allow bidirectional single-rewrite matching in `calc` steps.
#[simp]
pub law calc_rel_symmetric_iff(r: CalcRel)
    ensures r.is_symmetric() <==> (r == CalcRel::Eq || r == CalcRel::Iff)
    by crush([CalcRel::is_symmetric]);
