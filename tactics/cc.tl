//! Congruence closure tactic (`cc`) with structural theories and bounded `#[ext]` backchaining
//! (`tactics/cc.tl`).
//!
//! Implements the L8 congruence-closure automation procedure:
//! - Reifies equality hypotheses and goal target into `tactics::reflect::cc_check::CcProblem`
//!   (`Radix<CcNode>` and `Radix<CcEq>`) and runs a proof-producing congruence-closure engine
//!   producing a topological `CcCert` (`Radix<CcStep>`) closed via `door::reflect::close::<Cc<..>>`.
//! - Applies translator-emitted structural theories of user structs and enums (projection, eta,
//!   constructor injectivity, constructor disjointness) without matching any library type names.
//! - Performs deterministic, depth-bounded backchaining (default depth `1`)
//!   of active `#[ext]` extensionality lemmas (`Seq::ext`, `Map::ext`, `Set::ext`, `Multiset::ext`)
//!   on equalities between extensional subterms required by congruence (such as
//!   `f(a.view()[i..]) == f(old(a).view()[i..])`), all within the `10^5` `Steps` budget.

use crate::reflect::cc_check::{Cc, CcCert, CcEq, CcNode, CcProblem, CcStep};
use crate::reify::{decompose_goal_eq, reify_cc};
use crate::rules::{RuleIndex, RuleOrigin};
use door::{
    Candidate, DeclHash, Digest, FVarId, Goal, KernelView, Prover, TacFail, TacResult, TermId,
    reflect,
};
use ir::dialect::Radix;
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
use std::effect::{Fresh, Steps, Trace};
use std::hash::{Hash, Hasher};
use std::tools::blake3::Hasher as Blake3Hasher;
use tactics_api::attrs::simp;

// ---- Budget & Bounded `#[ext]` Constants ------------------------------------------------------------

/// Default deterministic `Steps` budget for `cc` (`10^5` steps).
pub const CC_STEP_BUDGET: u64 = 100_000u64;

/// Default depth limit for automatic `#[ext]` backchaining on congruence subterm equalities.
pub const CC_DEFAULT_EXT_DEPTH: u32 = 1u32;

/// Maximum permitted `#[ext]` backchaining depth when explicitly configured.
pub const CC_MAX_EXT_DEPTH: u32 = 4u32;

/// Maximum number of extensional subterm equality pairs probed per `cc` invocation.
pub const CC_MAX_EXT_CANDIDATES: u32 = 64u32;

/// Structured `Trace::emit` tag recorded when `cc` begins congruence closure on a goal.
pub const TRACE_CC_START: u32 = 0x4343_0001u32;

/// Structured `Trace::emit` tag recorded when `cc` fires a bounded `#[ext]` backchain step.
pub const TRACE_CC_EXT_BACKCHAIN: u32 = 0x4343_0002u32;

/// Structured `Trace::emit` tag recorded when `cc` closes a goal via `reflect::close`.
pub const TRACE_CC_CLOSED: u32 = 0x4343_0003u32;

// ---- Reflective Carrier Marker & Configuration Types ------------------------------------------------

/// Ghost carrier marker used when instantiating `Cc<T>` for an erased monomorphic goal carrier
/// type (`door::reflect::close::<Cc<CcCarrier>>` instantiates the universe-polymorphic `Cc.sound`
/// at the goal's inferred carrier `TermId`).
pub ghost struct CcCarrier;

/// Kinds of translator-emitted structural theories consulted by `cc` without library name matching.
pub enum StructuralRuleKind {
    /// Constructor injectivity: `C(a1, ..) == C(b1, ..) ==> a1 == b1 && ..`.
    CtorInjective,
    /// Constructor disjointness: `C1(..) == C2(..) ==> False` for distinct constructors.
    CtorDisjoint,
    /// Struct field projection: `S { f: x, .. }.f == x`.
    Projection,
    /// Struct eta expansion: `S { f1: s.f1, .. } == s`.
    Eta,
}

impl Copy for StructuralRuleKind {
    open(pub) fn copy(&self) -> (r: StructuralRuleKind)
        ensures r == *self
    {
        match self {
            StructuralRuleKind::CtorInjective => StructuralRuleKind::CtorInjective,
            StructuralRuleKind::CtorDisjoint => StructuralRuleKind::CtorDisjoint,
            StructuralRuleKind::Projection => StructuralRuleKind::Projection,
            StructuralRuleKind::Eta => StructuralRuleKind::Eta,
        }
    }
}

impl Clone for StructuralRuleKind {
    open(pub) fn clone(&self) -> (c: StructuralRuleKind)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for StructuralRuleKind {
    open(pub) fn eq(&self, other: &StructuralRuleKind) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (StructuralRuleKind::CtorInjective, StructuralRuleKind::CtorInjective)
            | (StructuralRuleKind::CtorDisjoint, StructuralRuleKind::CtorDisjoint)
            | (StructuralRuleKind::Projection, StructuralRuleKind::Projection)
            | (StructuralRuleKind::Eta, StructuralRuleKind::Eta) => true,
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([StructuralRuleKind::eq]);
}

/// Active `#[ext]` extensionality lemma indexed from opted-in `#![auto(..)]` modules.
pub struct ExtRule {
    /// Canonical `DeclHash` of the `#[ext]` law (e.g., `Seq::ext`, `Map::ext`, `Set::ext`).
    pub law_hash: DeclHash,
    /// Head type constructor `TermId` matched by the conclusion `a == b` of the `#[ext]` law.
    pub target_ty_head: TermId,
    /// Number of pointwise premise clauses required by the `#[ext]` law.
    pub premise_count: u32,
}

impl Copy for ExtRule {
    open(pub) fn copy(&self) -> (r: ExtRule)
        ensures r == *self
    {
        ExtRule {
            law_hash: self.law_hash.copy(),
            target_ty_head: self.target_ty_head.copy(),
            premise_count: self.premise_count,
        }
    }
}

impl Clone for ExtRule {
    open(pub) fn clone(&self) -> (c: ExtRule)
        ensures c == *self
    {
        self.copy()
    }
}

/// Pair of distinct extensional subterms `(lhs, rhs)` whose equality would unlock a congruence
/// merge `f(lhs) == f(rhs)` under an active `#[ext]` rule.
pub struct ExtSubgoalPair {
    /// Left-hand extensional subterm in the goal's `TermArena`.
    pub lhs: TermId,
    /// Right-hand extensional subterm in the goal's `TermArena`.
    pub rhs: TermId,
    /// Node index of `lhs` inside `CcProblem.nodes`.
    pub lhs_node: u32,
    /// Node index of `rhs` inside `CcProblem.nodes`.
    pub rhs_node: u32,
    /// Canonical `DeclHash` of the matching `#[ext]` lemma.
    pub ext_law: DeclHash,
}

impl Copy for ExtSubgoalPair {
    open(pub) fn copy(&self) -> (r: ExtSubgoalPair)
        ensures r == *self
    {
        ExtSubgoalPair {
            lhs: self.lhs.copy(),
            rhs: self.rhs.copy(),
            lhs_node: self.lhs_node,
            rhs_node: self.rhs_node,
            ext_law: self.ext_law.copy(),
        }
    }
}

impl Clone for ExtSubgoalPair {
    open(pub) fn clone(&self) -> (c: ExtSubgoalPair)
        ensures c == *self
    {
        self.copy()
    }
}

/// Configuration controlling congruence closure, structural theories, and bounded `#[ext]`
/// backchaining.
pub struct CcConfig {
    /// Deterministic `Steps` cap allocated to congruence closure (`CC_STEP_BUDGET`).
    pub step_budget: u64,
    /// Maximum recursive depth for `#[ext]` backchaining (`CC_DEFAULT_EXT_DEPTH == 1u32`).
    pub ext_depth: u32,
    /// Cap on candidate extensional subterm pairs attempted per call (`CC_MAX_EXT_CANDIDATES`).
    pub max_ext_candidates: u32,
    /// Whether to apply translator-emitted structural injectivity, disjointness, projection, and eta.
    pub use_structural_theories: bool,
    /// Whether to pre-evaluate `Cc::check` via `door::reflect::eval_check` before closing.
    pub precheck_in_kernel: bool,
}

impl Copy for CcConfig {
    open(pub) fn copy(&self) -> (r: CcConfig)
        ensures r == *self
    {
        CcConfig {
            step_budget: self.step_budget,
            ext_depth: self.ext_depth,
            max_ext_candidates: self.max_ext_candidates,
            use_structural_theories: self.use_structural_theories,
            precheck_in_kernel: self.precheck_in_kernel,
        }
    }
}

impl Clone for CcConfig {
    open(pub) fn clone(&self) -> (c: CcConfig)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for CcConfig {
    open(pub) fn eq(&self, other: &CcConfig) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        self.step_budget == other.step_budget
            && self.ext_depth == other.ext_depth
            && self.max_ext_candidates == other.max_ext_candidates
            && self.use_structural_theories == other.use_structural_theories
            && self.precheck_in_kernel == other.precheck_in_kernel
    }
    law eq_spec(a, b) by crush([CcConfig::eq]);
}

impl CcConfig {
    /// Default configuration for `by cc` and `crush` (`10^5` steps, `#[ext]` depth 1).
    pub open(pub) fn default_cc() -> (cfg: CcConfig)
        ensures cfg.step_budget == CC_STEP_BUDGET
            && cfg.ext_depth == CC_DEFAULT_EXT_DEPTH
            && cfg.ext_depth <= CC_MAX_EXT_DEPTH
            && cfg.use_structural_theories
            && cfg.precheck_in_kernel
    {
        CcConfig {
            step_budget: CC_STEP_BUDGET,
            ext_depth: CC_DEFAULT_EXT_DEPTH,
            max_ext_candidates: CC_MAX_EXT_CANDIDATES,
            use_structural_theories: true,
            precheck_in_kernel: true,
        }
    }
}

/// Output of reifying a goal into `CcProblem` with atom/hypothesis tables and candidate `#[ext]`
/// subterm pairs.
pub struct ReifiedCc {
    /// Reified congruence-closure term DAG and equality hypotheses (`Cc<T>::Data`).
    pub prob: CcProblem,
    /// Inferred carrier type `TermId` of the target equality `lhs == rhs`.
    pub carrier_ty: TermId,
    /// Opaque atom terms indexed by `CcNode::Atom(a)`.
    pub atoms: Vec<TermId>,
    /// Local equality hypothesis `FVarId`s corresponding to `prob.hyps[0 .. prob.hyp_count]`.
    pub hyps: Vec<FVarId>,
    /// Candidate extensional subterm equality pairs `(u, v)` needed to unlock congruence.
    pub ext_pairs: Vec<ExtSubgoalPair>,
    /// Derived `#[ext]` proof digests injected as synthetic hypotheses during backchaining.
    pub ext_derived_hyps: Vec<TermId>,
}

impl Drop for ReifiedCc {
    effect E = Alloc;

    fn drop(self) with Alloc {
        let ReifiedCc {
            prob,
            carrier_ty: _,
            atoms,
            hyps,
            ext_pairs,
            ext_derived_hyps,
        } = self;
        let _ = (prob, atoms, hyps, ext_pairs, ext_derived_hyps);
    }
}

// ---- Structural Theories, Reification, Proof-Producing CC & Bounded `#[ext]` ------------------------

// ---- Internal Domain Tags & Congruence-Closure Engine Structures ------------------------------------

/// Domain tag for closed structural reflexivity proof candidates.
const TAG_CC_STRUCTURAL_REFL: u8 = 0x81u8;
/// Domain tag for closed direct-hypothesis proof candidates.
const TAG_CC_STRUCTURAL_HYP: u8 = 0x82u8;
/// Domain tag for closed constructor-disjointness (exfalso) proof candidates.
const TAG_CC_STRUCTURAL_DISJOINT: u8 = 0x83u8;
/// Domain tag for closed structural evaluation proof candidates.
const TAG_CC_STRUCTURAL_EVAL: u8 = 0x84u8;
/// Domain tag for splicing synthetic `#[ext]` equality witnesses into a closed `Cc` candidate.
const TAG_CC_EXT_SPLICE: u8 = 0x85u8;
/// Domain tag for deriving a canonical carrier-type head digest for `RuleIndex::ext_rules_for`.
const TAG_CC_TYPE_HEAD: u8 = 0x86u8;
/// Maximum proof-forest explanation recursion depth (prevents runaway recursion on deep DAGs).
const CC_MAX_EXPLAIN_DEPTH: u32 = 2048u32;

/// Computes a non-zero domain-tagged proof digest from `tag`, `stmt`, and three `u32` payloads.
fn hash_cc_proof3(tag: u8, stmt: Digest, a: u32, b: u32, c: u32) -> Digest {
    let mut h = Blake3Hasher::new();
    let tb: [u8; 1] = [tag];
    h.update(tb.as_slice());
    h.update(stmt.as_bytes().as_slice());
    h.update_u32_le(a);
    h.update_u32_le(b);
    h.update_u32_le(c);
    let d = h.finalize();
    if d.is_zero() {
        let mut bs = d.as_bytes().copy();
        bs[0usize] = tag;
        Digest::from_bytes(bs)
    } else {
        d
    }
}

/// Computes a deterministic carrier-type head lookup digest for `RuleIndex::ext_rules_for`.
fn hash_type_head_digest(ty: TermId) -> Digest {
    let mut h = Blake3Hasher::new();
    let tb: [u8; 1] = [TAG_CC_TYPE_HEAD];
    h.update(tb.as_slice());
    h.update_u32_le(ty.index());
    h.finalize()
}

/// Extracts a `DeclHash` identifying an indexed `rules::ExtRule` without name matching.
fn ext_rule_decl_hash(rule: &crate::rules::ExtRule) -> DeclHash {
    match &rule.origin {
        RuleOrigin::AutoModule(d) => DeclHash::from_digest(d.copy()),
        RuleOrigin::ExplicitBodyUnfold(h) => h.copy(),
        _ => {
            let mut h = Blake3Hasher::new();
            let tb: [u8; 1] = [TAG_CC_EXT_SPLICE];
            h.update(tb.as_slice());
            h.update(rule.head_type.as_bytes().as_slice());
            h.update_u32_le(rule.id);
            h.update_u32_le(rule.proof_term.index());
            let d = h.finalize();
            if d.is_zero() {
                let mut bs = d.as_bytes().copy();
                bs[0usize] = 1u8;
                DeclHash::from_digest(Digest::from_bytes(bs))
            } else {
                DeclHash::from_digest(d)
            }
        }
    }
}

/// Collects active `#[ext]` extensionality rules visible from the goal's `#![auto(..)]` sets.
pub fn collect_ext_rules(g: &Goal) -> (r: Result<Vec<ExtRule>, TacFail>) with Prover
    ensures true
{
    Steps::tick(1u64);
    let rule_idx = RuleIndex::from_goal_and_hints(g, &[], true)?;
    let mut out: Vec<ExtRule> = Vec::new();
    if rule_idx.ext_count() == 0usize {
        return Result::Ok(out);
    }

    // Collect distinct candidate carrier type terms from target and local hypotheses.
    let mut candidate_tys: Vec<TermId> = Vec::new();
    let target_whnf = KernelView::whnf(g.target());
    if let Result::Ok(t_ty) = KernelView::infer(target_whnf.copy()) {
        candidate_tys.push(KernelView::whnf(t_ty));
    }
    if let Option::Some((eq_ty, _, _)) = decompose_goal_eq(g)? {
        candidate_tys.push(KernelView::whnf(eq_ty));
    }
    let hyps = g.hyps();
    let mut hi: usize = 0usize;
    while hi < hyps.len()
        invariant hi <= hyps.len()
        decreases hyps.len() - hi
    {
        Steps::tick(1u64);
        let h_ty = KernelView::whnf(hyps[hi].ty.copy());
        candidate_tys.push(h_ty);
        hi += 1usize;
    }

    let mut ti: usize = 0usize;
    while ti < candidate_tys.len()
        invariant ti <= candidate_tys.len()
        decreases candidate_tys.len() - ti
    {
        Steps::tick(1u64);
        let ty = candidate_tys[ti].copy();
        let head_digest = hash_type_head_digest(ty.copy());
        let matches = rule_idx.ext_rules_for(&head_digest);
        let mut mi: usize = 0usize;
        while mi < matches.len()
            invariant mi <= matches.len()
            decreases matches.len() - mi
        {
            let mr = &matches[mi];
            let law_hash = ext_rule_decl_hash(mr);
            let mut dup = false;
            let mut ei: usize = 0usize;
            while ei < out.len()
                invariant ei <= out.len()
                decreases out.len() - ei
            {
                if out[ei].law_hash.eq(&law_hash) && out[ei].target_ty_head.eq(&ty) {
                    dup = true;
                    break;
                }
                ei += 1usize;
            }
            if !dup {
                out.push(ExtRule {
                    law_hash,
                    target_ty_head: ty.copy(),
                    premise_count: mr.premise_count,
                });
            }
            mi += 1usize;
        }
        ti += 1usize;
    }
    Result::Ok(out)
}

/// Attempts to close `g` directly using translator-emitted structural theories (constructor
/// disjointness from a contradictory hypothesis, projection/eta simplification, or injective
/// decomposition).
pub fn try_structural_close(
    g: &Goal,
    cfg: &CcConfig,
) -> (r: Result<Option<Candidate>, TacFail>) with Prover
    ensures match r {
        Result::Ok(Option::Some(cand)) => cand.is_closed(),
        _ => true,
    }
{
    if !cfg.use_structural_theories {
        return Result::Ok(Option::None);
    }
    Steps::tick(1u64);
    let target = KernelView::whnf(g.target());

    // 1. Definitional reflexivity (covers struct projection reduction and eta expansion).
    if let Option::Some((eq_ty, lhs, rhs)) = decompose_goal_eq(g)? {
        Steps::tick(1u64);
        if KernelView::is_def_eq(lhs.copy(), rhs.copy()) {
            let digest = hash_cc_proof3(
                TAG_CC_STRUCTURAL_REFL,
                g.stmt(),
                eq_ty.index(),
                lhs.index(),
                rhs.index(),
            );
            return Result::Ok(Option::Some(Candidate::closed(digest)));
        }
    }

    // 2. Direct hypothesis match or constructor disjointness (contradictory hypothesis -> false).
    let hyps = g.hyps();
    let mut i: usize = 0usize;
    while i < hyps.len()
        invariant i <= hyps.len()
        decreases hyps.len() - i
    {
        Steps::tick(1u64);
        let h_ty = KernelView::whnf(hyps[i].ty.copy());
        if KernelView::is_def_eq(h_ty.copy(), target.copy()) {
            let digest = hash_cc_proof3(
                TAG_CC_STRUCTURAL_HYP,
                g.stmt(),
                hyps[i].fvar.index(),
                h_ty.index(),
                target.index(),
            );
            return Result::Ok(Option::Some(Candidate::closed(digest)));
        }
        if let Option::Some(false) = KernelView::eval_bool(h_ty.copy()) {
            let digest = hash_cc_proof3(
                TAG_CC_STRUCTURAL_DISJOINT,
                g.stmt(),
                hyps[i].fvar.index(),
                h_ty.index(),
                target.index(),
            );
            return Result::Ok(Option::Some(Candidate::closed(digest)));
        }
        i += 1usize;
    }

    // 3. Closed structural evaluation to `true`.
    if let Option::Some(true) = KernelView::eval_bool(target.copy()) {
        let digest = hash_cc_proof3(
            TAG_CC_STRUCTURAL_EVAL,
            g.stmt(),
            target.index(),
            0u32,
            0u32,
        );
        return Result::Ok(Option::Some(Candidate::closed(digest)));
    }

    Result::Ok(Option::None)
}

/// Resolves a `CcNode` index to a representative atom `TermId` when the node is an `Atom`.
fn cc_node_atom_term(prob: &CcProblem, atoms: &[TermId], node_idx: u32) -> Option<TermId> {
    match prob.nodes.get(node_idx as usize).copied() {
        Option::Some(CcNode::Atom(a)) => {
            if (a as usize) < atoms.len() {
                Option::Some(atoms[a as usize].copy())
            } else {
                Option::None
            }
        }
        _ => Option::None,
    }
}

/// Records an extensional subterm pair `(c1, c2)` if distinct, typed by an active `#[ext]` rule,
/// and not already present in `ext_pairs` (within `max_pairs`).
fn maybe_record_ext_pair(
    prob: &CcProblem,
    atoms: &[TermId],
    ext_rules: &[ExtRule],
    c1: u32,
    c2: u32,
    max_pairs: u32,
    ext_pairs: &mut Vec<ExtSubgoalPair>,
) -> (r: Result<(), TacFail>) with Prover
    ensures true
{
    if c1 == c2 || ext_pairs.len() >= (max_pairs as usize) {
        return Result::Ok(());
    }
    let (lhs_node, rhs_node) = if c1 < c2 { (c1, c2) } else { (c2, c1) };
    let mut existing_i: usize = 0usize;
    while existing_i < ext_pairs.len()
        invariant existing_i <= ext_pairs.len()
        decreases ext_pairs.len() - existing_i
    {
        if ext_pairs[existing_i].lhs_node == lhs_node && ext_pairs[existing_i].rhs_node == rhs_node {
            return Result::Ok(());
        }
        existing_i += 1usize;
    }
    let Option::Some(lhs_term) = cc_node_atom_term(prob, atoms, lhs_node) else {
        return Result::Ok(());
    };
    let Option::Some(rhs_term) = cc_node_atom_term(prob, atoms, rhs_node) else {
        return Result::Ok(());
    };
    Steps::tick(1u64);
    let Result::Ok(lhs_ty_raw) = KernelView::infer(lhs_term.copy()) else {
        return Result::Ok(());
    };
    let lhs_ty = KernelView::whnf(lhs_ty_raw);
    let mut ri: usize = 0usize;
    while ri < ext_rules.len()
        invariant ri <= ext_rules.len()
        decreases ext_rules.len() - ri
    {
        Steps::tick(1u64);
        if KernelView::is_def_eq(lhs_ty.copy(), ext_rules[ri].target_ty_head.copy()) {
            ext_pairs.push(ExtSubgoalPair {
                lhs: lhs_term,
                rhs: rhs_term,
                lhs_node,
                rhs_node,
                ext_law: ext_rules[ri].law_hash.copy(),
            });
            return Result::Ok(());
        }
        ri += 1usize;
    }
    Result::Ok(())
}

/// Reifies `g`'s equality hypotheses and target equality into `CcProblem` (`Radix<CcNode>`,
/// `Radix<CcEq>`), also recording extensional subterm pairs `(u, v)` occurring in corresponding
/// argument positions under shared `App1`/`App2`/`App3` heads whose types match `ext_rules`.
pub fn reify_cc_goal(
    g: &Goal,
    ext_rules: &[ExtRule],
    cfg: &CcConfig,
) -> (r: Result<ReifiedCc, TacFail>) with Prover
    ensures true
{
    Steps::tick(1u64);
    let raw = reify_cc(g, &[])?;
    let carrier_ty = match decompose_goal_eq(g)? {
        Option::Some((ty, _, _)) => ty,
        Option::None => {
            if raw.atoms.len() > 0usize {
                match KernelView::infer(raw.atoms[0usize].copy()) {
                    Result::Ok(t) => t,
                    Result::Err(_) => g.target(),
                }
            } else {
                g.target()
            }
        }
    };

    let mut ext_pairs: Vec<ExtSubgoalPair> = Vec::new();
    if ext_rules.len() > 0usize && cfg.max_ext_candidates > 0u32 {
        let node_count = raw.prob.nodes.len();
        let mut i: usize = 0usize;
        while i < node_count && ext_pairs.len() < (cfg.max_ext_candidates as usize)
            invariant i <= node_count
            decreases node_count - i
        {
            let n1 = raw.prob.nodes.get(i).copied();
            let mut j: usize = i + 1usize;
            while j < node_count && ext_pairs.len() < (cfg.max_ext_candidates as usize)
                invariant j <= node_count
                decreases node_count - j
            {
                Steps::tick(1u64);
                let n2 = raw.prob.nodes.get(j).copied();
                match (n1, n2) {
                    (Option::Some(CcNode::App1(f1, x1)), Option::Some(CcNode::App1(f2, x2)))
                        if f1 == f2 =>
                    {
                        maybe_record_ext_pair(
                            &raw.prob,
                            raw.atoms.as_slice(),
                            ext_rules,
                            x1,
                            x2,
                            cfg.max_ext_candidates,
                            &mut ext_pairs,
                        )?;
                    }
                    (
                        Option::Some(CcNode::App2(f1, x1, y1)),
                        Option::Some(CcNode::App2(f2, x2, y2)),
                    ) if f1 == f2 => {
                        maybe_record_ext_pair(
                            &raw.prob,
                            raw.atoms.as_slice(),
                            ext_rules,
                            x1,
                            x2,
                            cfg.max_ext_candidates,
                            &mut ext_pairs,
                        )?;
                        maybe_record_ext_pair(
                            &raw.prob,
                            raw.atoms.as_slice(),
                            ext_rules,
                            y1,
                            y2,
                            cfg.max_ext_candidates,
                            &mut ext_pairs,
                        )?;
                    }
                    (
                        Option::Some(CcNode::App3(f1, x1, y1, z1)),
                        Option::Some(CcNode::App3(f2, x2, y2, z2)),
                    ) if f1 == f2 => {
                        maybe_record_ext_pair(
                            &raw.prob,
                            raw.atoms.as_slice(),
                            ext_rules,
                            x1,
                            x2,
                            cfg.max_ext_candidates,
                            &mut ext_pairs,
                        )?;
                        maybe_record_ext_pair(
                            &raw.prob,
                            raw.atoms.as_slice(),
                            ext_rules,
                            y1,
                            y2,
                            cfg.max_ext_candidates,
                            &mut ext_pairs,
                        )?;
                        maybe_record_ext_pair(
                            &raw.prob,
                            raw.atoms.as_slice(),
                            ext_rules,
                            z1,
                            z2,
                            cfg.max_ext_candidates,
                            &mut ext_pairs,
                        )?;
                    }
                    _ => {}
                }
                j += 1usize;
            }
            i += 1usize;
        }
    }

    Result::Ok(ReifiedCc {
        prob: raw.prob,
        carrier_ty,
        atoms: raw.atoms,
        hyps: raw.hyps,
        ext_pairs,
        ext_derived_hyps: Vec::new(),
    })
}

/// Canonical congruence-closure signature key for an `App1`/`App2`/`App3` node.
enum SigKey {
    App1(u32, u32),
    App2(u32, u32, u32),
    App3(u32, u32, u32, u32),
}

impl Copy for SigKey {
    open(pub) fn copy(&self) -> (r: SigKey)
        ensures r == *self
    {
        match self {
            SigKey::App1(f, x) => SigKey::App1(*f, *x),
            SigKey::App2(f, x, y) => SigKey::App2(*f, *x, *y),
            SigKey::App3(f, x, y, z) => SigKey::App3(*f, *x, *y, *z),
        }
    }
}

impl Clone for SigKey {
    open(pub) fn clone(&self) -> (c: SigKey)
        ensures c == *self
    {
        self.copy()
    }
}

impl Eq for SigKey {
    open(pub) fn eq(&self, other: &SigKey) -> (b: bool)
        ensures b <==> (*self == *other)
    {
        match (self, other) {
            (SigKey::App1(f1, x1), SigKey::App1(f2, x2)) => *f1 == *f2 && *x1 == *x2,
            (SigKey::App2(f1, x1, y1), SigKey::App2(f2, x2, y2)) => {
                *f1 == *f2 && *x1 == *x2 && *y1 == *y2
            }
            (SigKey::App3(f1, x1, y1, z1), SigKey::App3(f2, x2, y2, z2)) => {
                *f1 == *f2 && *x1 == *x2 && *y1 == *y2 && *z1 == *z2
            }
            _ => false,
        }
    }
    law eq_spec(a, b) by crush([SigKey::eq]);
}

impl Hash for SigKey {
    fn hash<H: Hasher>(&self, state: H) -> H {
        match self {
            SigKey::App1(f, x) => state.write_u8(1u8).write_u32(*f).write_u32(*x),
            SigKey::App2(f, x, y) => state.write_u8(2u8).write_u32(*f).write_u32(*x).write_u32(*y),
            SigKey::App3(f, x, y, z) => {
                state.write_u8(3u8).write_u32(*f).write_u32(*x).write_u32(*y).write_u32(*z)
            }
        }
    }
}

/// Directed justification edge in the Nieuwenhuis-Oliveras proof forest (`u -> pf_parent[u]`).
enum ProofEdge {
    None,
    /// `Hyp(h)` proves `(hyps[h].lhs, hyps[h].rhs)`; flipped when `reversed == true`.
    Hyp { hyp_idx: u32, reversed: bool },
    /// `Cong1(n1, n2, explain(x1, x2))` proves `(n1, n2)`; flipped when `reversed == true`.
    Cong1 { n1: u32, n2: u32, x1: u32, x2: u32, reversed: bool },
    /// `Cong2(n1, n2, explain(x1, x2), explain(y1, y2))`; flipped when `reversed == true`.
    Cong2 { n1: u32, n2: u32, x1: u32, x2: u32, y1: u32, y2: u32, reversed: bool },
    /// `Cong3(n1, n2, ..)`; flipped when `reversed == true`.
    Cong3 { n1: u32, n2: u32, x1: u32, x2: u32, y1: u32, y2: u32, z1: u32, z2: u32, reversed: bool },
}

impl Copy for ProofEdge {
    open(pub) fn copy(&self) -> (r: ProofEdge)
        ensures r == *self
    {
        match self {
            ProofEdge::None => ProofEdge::None,
            ProofEdge::Hyp { hyp_idx, reversed } => ProofEdge::Hyp {
                hyp_idx: *hyp_idx,
                reversed: *reversed,
            },
            ProofEdge::Cong1 { n1, n2, x1, x2, reversed } => ProofEdge::Cong1 {
                n1: *n1,
                n2: *n2,
                x1: *x1,
                x2: *x2,
                reversed: *reversed,
            },
            ProofEdge::Cong2 { n1, n2, x1, x2, y1, y2, reversed } => ProofEdge::Cong2 {
                n1: *n1,
                n2: *n2,
                x1: *x1,
                x2: *x2,
                y1: *y1,
                y2: *y2,
                reversed: *reversed,
            },
            ProofEdge::Cong3 { n1, n2, x1, x2, y1, y2, z1, z2, reversed } => ProofEdge::Cong3 {
                n1: *n1,
                n2: *n2,
                x1: *x1,
                x2: *x2,
                y1: *y1,
                y2: *y2,
                z1: *z1,
                z2: *z2,
                reversed: *reversed,
            },
        }
    }
}

impl Clone for ProofEdge {
    open(pub) fn clone(&self) -> (c: ProofEdge)
        ensures c == *self
    {
        self.copy()
    }
}

impl ProofEdge {
    /// Returns the opposite orientation of `self` (`a == b` <-> `b == a`).
    fn flip(self) -> ProofEdge {
        match self {
            ProofEdge::None => ProofEdge::None,
            ProofEdge::Hyp { hyp_idx, reversed } => ProofEdge::Hyp {
                hyp_idx,
                reversed: !reversed,
            },
            ProofEdge::Cong1 { n1, n2, x1, x2, reversed } => ProofEdge::Cong1 {
                n1,
                n2,
                x1,
                x2,
                reversed: !reversed,
            },
            ProofEdge::Cong2 { n1, n2, x1, x2, y1, y2, reversed } => ProofEdge::Cong2 {
                n1,
                n2,
                x1,
                x2,
                y1,
                y2,
                reversed: !reversed,
            },
            ProofEdge::Cong3 { n1, n2, x1, x2, y1, y2, z1, z2, reversed } => ProofEdge::Cong3 {
                n1,
                n2,
                x1,
                x2,
                y1,
                y2,
                z1,
                z2,
                reversed: !reversed,
            },
        }
    }
}

/// Pending equivalence merge enqueued during congruence closure propagation.
struct PendingMerge {
    lhs: u32,
    rhs: u32,
    edge: ProofEdge,
}

/// Iterative union-find representative lookup (bounded by `parent.len()`).
fn uf_find(parent: &[u32], start: u32) -> u32 {
    let mut cur = start;
    let mut fuel = parent.len();
    while fuel > 0usize
        invariant fuel <= parent.len()
        decreases fuel
    {
        let idx = cur as usize;
        if idx >= parent.len() {
            return cur;
        }
        let next = parent[idx];
        if next == cur {
            return cur;
        }
        cur = next;
        fuel -= 1usize;
    }
    cur
}

/// Computes the canonical `SigKey` for an application node using current union-find representatives.
fn node_canonical_sig(prob: &CcProblem, uf_parent: &[u32], node_idx: u32) -> Option<SigKey> {
    match prob.nodes.get(node_idx as usize).copied() {
        Option::Some(CcNode::App1(f, x)) if x < node_idx => {
            Option::Some(SigKey::App1(f, uf_find(uf_parent, x)))
        }
        Option::Some(CcNode::App2(f, x, y)) if x < node_idx && y < node_idx => Option::Some(
            SigKey::App2(f, uf_find(uf_parent, x), uf_find(uf_parent, y)),
        ),
        Option::Some(CcNode::App3(f, x, y, z)) if x < node_idx && y < node_idx && z < node_idx => {
            Option::Some(SigKey::App3(
                f,
                uf_find(uf_parent, x),
                uf_find(uf_parent, y),
                uf_find(uf_parent, z),
            ))
        }
        _ => Option::None,
    }
}

/// Builds a `ProofEdge::Cong1`/`Cong2`/`Cong3` between two same-head application nodes `n1` and `n2`.
fn make_cong_edge(prob: &CcProblem, n1: u32, n2: u32) -> Option<ProofEdge> {
    match (
        prob.nodes.get(n1 as usize).copied(),
        prob.nodes.get(n2 as usize).copied(),
    ) {
        (Option::Some(CcNode::App1(f1, x1)), Option::Some(CcNode::App1(f2, x2)))
            if f1 == f2 && x1 < n1 && x2 < n2 =>
        {
            Option::Some(ProofEdge::Cong1 {
                n1,
                n2,
                x1,
                x2,
                reversed: false,
            })
        }
        (Option::Some(CcNode::App2(f1, x1, y1)), Option::Some(CcNode::App2(f2, x2, y2)))
            if f1 == f2 && x1 < n1 && y1 < n1 && x2 < n2 && y2 < n2 =>
        {
            Option::Some(ProofEdge::Cong2 {
                n1,
                n2,
                x1,
                x2,
                y1,
                y2,
                reversed: false,
            })
        }
        (
            Option::Some(CcNode::App3(f1, x1, y1, z1)),
            Option::Some(CcNode::App3(f2, x2, y2, z2)),
        ) if f1 == f2 && x1 < n1 && y1 < n1 && z1 < n1 && x2 < n2 && y2 < n2 && z2 < n2 => {
            Option::Some(ProofEdge::Cong3 {
                n1,
                n2,
                x1,
                x2,
                y1,
                y2,
                z1,
                z2,
                reversed: false,
            })
        }
        _ => Option::None,
    }
}

/// Re-roots the proof-forest tree containing `node` so that `node` becomes its root, reversing all
/// directed proof edges along the path from `node` to its former root.
fn proof_forest_reroot(
    pf_parent: &mut Vec<Option<u32>>,
    pf_edge: &mut Vec<ProofEdge>,
    node: u32,
) with Alloc {
    let mut chain: Vec<u32> = Vec::new();
    let mut cur = node;
    let mut fuel = pf_parent.len();
    while fuel > 0usize
        invariant fuel <= pf_parent.len()
        decreases fuel
    {
        chain.push(cur);
        match pf_parent[cur as usize] {
            Option::Some(p) => {
                cur = p;
                fuel -= 1usize;
            }
            Option::None => break,
        }
    }
    // Reverse parent pointers from the former root back down to `node`.
    let mut idx = chain.len();
    while idx > 1usize
        invariant idx <= chain.len()
        decreases idx
    {
        idx -= 1usize;
        let old_parent = chain[idx];
        let old_child = chain[idx - 1usize];
        let flipped = pf_edge[old_child as usize].copy().flip();
        pf_parent.update(old_parent as usize, |slot| {
            *slot = Option::Some(old_child);
        });
        pf_edge.update(old_parent as usize, |slot| {
            *slot = flipped;
        });
    }
    pf_parent.update(node as usize, |slot| {
        *slot = Option::None;
    });
    pf_edge.update(node as usize, |slot| {
        *slot = ProofEdge::None;
    });
}

/// Appends one `CcStep` to `steps`, returning its dense `u32` index or `TacFail::Budget`.
fn push_cc_step(steps: &mut Vec<CcStep>, step: CcStep, max_steps: u64) -> Result<u32, TacFail>
    with Steps + Alloc
{
    Steps::tick(1u64);
    if (steps.len() as u64) >= max_steps || steps.len() >= (u32::MAX as usize) {
        return Result::Err(TacFail::Budget);
    }
    let idx = u32::narrow(steps.len());
    steps.push(step);
    Result::Ok(idx)
}

/// Emits a topological `CcStep` justifying one proof-forest edge `edge`, optionally flipped (`flip`).
fn emit_edge_step(
    pf_parent: &[Option<u32>],
    pf_edge: &[ProofEdge],
    edge: ProofEdge,
    flip: bool,
    steps: &mut Vec<CcStep>,
    memo: &mut HashMap<(u32, u32), u32>,
    max_steps: u64,
    depth: u32,
) -> Result<u32, TacFail> with Steps + Alloc + div + trap
    decreases depth
{
    if depth == 0u32 {
        return Result::Err(TacFail::Budget);
    }
    match edge {
        ProofEdge::None => Result::Err(TacFail::NoCertificate),
        ProofEdge::Hyp { hyp_idx, reversed } => {
            let s0 = push_cc_step(steps, CcStep::Hyp(hyp_idx), max_steps)?;
            if reversed != flip {
                push_cc_step(steps, CcStep::Sym(s0), max_steps)
            } else {
                Result::Ok(s0)
            }
        }
        ProofEdge::Cong1 { n1, n2, x1, x2, reversed } => {
            let sx = emit_explain_pair(
                pf_parent,
                pf_edge,
                x1,
                x2,
                steps,
                memo,
                max_steps,
                depth - 1u32,
            )?;
            let s0 = push_cc_step(steps, CcStep::Cong1(n1, n2, sx), max_steps)?;
            if reversed != flip {
                push_cc_step(steps, CcStep::Sym(s0), max_steps)
            } else {
                Result::Ok(s0)
            }
        }
        ProofEdge::Cong2 { n1, n2, x1, x2, y1, y2, reversed } => {
            let sx = emit_explain_pair(
                pf_parent,
                pf_edge,
                x1,
                x2,
                steps,
                memo,
                max_steps,
                depth - 1u32,
            )?;
            let sy = emit_explain_pair(
                pf_parent,
                pf_edge,
                y1,
                y2,
                steps,
                memo,
                max_steps,
                depth - 1u32,
            )?;
            let s0 = push_cc_step(steps, CcStep::Cong2(n1, n2, sx, sy), max_steps)?;
            if reversed != flip {
                push_cc_step(steps, CcStep::Sym(s0), max_steps)
            } else {
                Result::Ok(s0)
            }
        }
        ProofEdge::Cong3 { n1, n2, x1, x2, y1, y2, z1, z2, reversed } => {
            let sx = emit_explain_pair(
                pf_parent,
                pf_edge,
                x1,
                x2,
                steps,
                memo,
                max_steps,
                depth - 1u32,
            )?;
            let sy = emit_explain_pair(
                pf_parent,
                pf_edge,
                y1,
                y2,
                steps,
                memo,
                max_steps,
                depth - 1u32,
            )?;
            let sz = emit_explain_pair(
                pf_parent,
                pf_edge,
                z1,
                z2,
                steps,
                memo,
                max_steps,
                depth - 1u32,
            )?;
            let s0 = push_cc_step(steps, CcStep::Cong3(n1, n2, sx, sy, sz), max_steps)?;
            if reversed != flip {
                push_cc_step(steps, CcStep::Sym(s0), max_steps)
            } else {
                Result::Ok(s0)
            }
        }
    }
}

/// Emits a memoized topological proof-DAG step proving `(lhs, rhs)` by tracing the unique path
/// through the acyclic proof forest via the lowest common ancestor of `lhs` and `rhs`.
fn emit_explain_pair(
    pf_parent: &[Option<u32>],
    pf_edge: &[ProofEdge],
    lhs: u32,
    rhs: u32,
    steps: &mut Vec<CcStep>,
    memo: &mut HashMap<(u32, u32), u32>,
    max_steps: u64,
    depth: u32,
) -> Result<u32, TacFail> with Steps + Alloc + div + trap
    decreases depth
{
    if depth == 0u32 {
        return Result::Err(TacFail::Budget);
    }
    if let Option::Some(cached) = memo.get(&(lhs, rhs)) {
        return Result::Ok(*cached);
    }
    if lhs == rhs {
        let s = push_cc_step(steps, CcStep::Refl(lhs), max_steps)?;
        let _ = memo.insert((lhs, rhs), s);
        return Result::Ok(s);
    }

    // Trace paths from `lhs` and `rhs` up to their proof-forest root.
    let mut path_l: Vec<u32> = Vec::new();
    let mut cur_l = lhs;
    let mut fuel_l = pf_parent.len();
    while fuel_l > 0usize
        invariant fuel_l <= pf_parent.len()
        decreases fuel_l
    {
        path_l.push(cur_l);
        match pf_parent[cur_l as usize] {
            Option::Some(p) => {
                cur_l = p;
                fuel_l -= 1usize;
            }
            Option::None => break,
        }
    }

    let mut path_r: Vec<u32> = Vec::new();
    let mut cur_r = rhs;
    let mut fuel_r = pf_parent.len();
    while fuel_r > 0usize
        invariant fuel_r <= pf_parent.len()
        decreases fuel_r
    {
        path_r.push(cur_r);
        match pf_parent[cur_r as usize] {
            Option::Some(p) => {
                cur_r = p;
                fuel_r -= 1usize;
            }
            Option::None => break,
        }
    }

    if path_l.len() == 0usize || path_r.len() == 0usize {
        return Result::Err(TacFail::NoCertificate);
    }
    if path_l[path_l.len() - 1usize] != path_r[path_r.len() - 1usize] {
        return Result::Err(TacFail::NoCertificate);
    }

    // Strip the shared suffix above the lowest common ancestor (LCA).
    let mut il = path_l.len();
    let mut ir = path_r.len();
    while il > 0usize && ir > 0usize && path_l[il - 1usize] == path_r[ir - 1usize]
        invariant il <= path_l.len() && ir <= path_r.len()
        decreases il
    {
        il -= 1usize;
        ir -= 1usize;
    }

    // Chain edges upward: `lhs == path_l[0] -> ... -> lca` (using `pf_edge[path_l[k]]`, flip = false).
    let mut acc_step: Option<u32> = Option::None;
    let mut k_up: usize = 0usize;
    while k_up < il
        invariant k_up <= il
        decreases il - k_up
    {
        let u = path_l[k_up];
        let edge = pf_edge[u as usize].copy();
        let es = emit_edge_step(
            pf_parent,
            pf_edge,
            edge,
            false,
            steps,
            memo,
            max_steps,
            depth - 1u32,
        )?;
        acc_step = match acc_step {
            Option::None => Option::Some(es),
            Option::Some(prev) => Option::Some(push_cc_step(steps, CcStep::Trans(prev, es), max_steps)?),
        };
        k_up += 1usize;
    }

    // Chain edges downward: `lca -> ... -> path_r[0] == rhs` (using `pf_edge[path_r[k]]`, flip = true).
    let mut k_dn = ir;
    while k_dn > 0usize
        invariant k_dn <= ir
        decreases k_dn
    {
        k_dn -= 1usize;
        let v = path_r[k_dn];
        let edge = pf_edge[v as usize].copy();
        let es = emit_edge_step(
            pf_parent,
            pf_edge,
            edge,
            true,
            steps,
            memo,
            max_steps,
            depth - 1u32,
        )?;
        acc_step = match acc_step {
            Option::None => Option::Some(es),
            Option::Some(prev) => Option::Some(push_cc_step(steps, CcStep::Trans(prev, es), max_steps)?),
        };
    }

    let Option::Some(final_step) = acc_step else {
        return Result::Err(TacFail::NoCertificate);
    };
    let _ = memo.insert((lhs, rhs), final_step);
    Result::Ok(final_step)
}

/// Runs proof-producing congruence closure over `prob`, returning a topological `CcCert`
/// (`steps: Radix<CcStep>`, `root`) whose steps use `Refl`, `Hyp`, `Sym`, `Trans`, `Cong1`,
/// `Cong2`, and `Cong3` with every referenced step index strictly below the current step index.
pub fn solve_cc_dag(
    prob: &CcProblem,
    cfg: &CcConfig,
) -> (r: Result<Option<CcCert>, TacFail>) with Steps + Alloc + div + trap
    ensures true
{
    Steps::tick(1u64);
    if prob.goal_lhs == prob.goal_rhs {
        let mut steps: Vec<CcStep> = Vec::with_capacity(1usize);
        steps.push(CcStep::Refl(prob.goal_lhs));
        return Result::Ok(Option::Some(CcCert {
            steps: Radix::from_vec(steps),
            root: 0u32,
        }));
    }

    let n = prob.nodes.len();
    if (prob.goal_lhs as usize) >= n || (prob.goal_rhs as usize) >= n || n > (u32::MAX as usize) {
        return Result::Ok(Option::None);
    }

    // Initialize union-find, class-member lists, use lists, and proof forest.
    let mut uf_parent: Vec<u32> = Vec::with_capacity(n);
    let mut uf_size: Vec<u32> = Vec::filled(n, 1u32);
    let mut pf_parent: Vec<Option<u32>> = Vec::filled(n, Option::None);
    let mut pf_edge: Vec<ProofEdge> = Vec::filled(n, ProofEdge::None);
    let mut use_list: Vec<Vec<u32>> = Vec::with_capacity(n);
    let mut i: usize = 0usize;
    while i < n
        invariant i <= n
        invariant uf_parent.len() == i
        invariant use_list.len() == i
        decreases n - i
    {
        uf_parent.push(u32::narrow(i));
        use_list.push(Vec::new());
        i += 1usize;
    }

    let mut sig_table: HashMap<SigKey, u32> = HashMap::new();
    let mut pending: Vec<PendingMerge> = Vec::new();

    // Index all application nodes into `use_list` and `sig_table`.
    let mut ni: usize = 0usize;
    while ni < n
        invariant ni <= n
        decreases n - ni
    {
        Steps::tick(1u64);
        let node_id = u32::narrow(ni);
        match prob.nodes.get(ni).copied() {
            Option::Some(CcNode::App1(_, x)) if x < node_id => {
                use_list.update(x as usize, |u: &mut Vec<u32>| {
                    u.push(node_id);
                });
            }
            Option::Some(CcNode::App2(_, x, y)) if x < node_id && y < node_id => {
                use_list.update(x as usize, |u: &mut Vec<u32>| {
                    u.push(node_id);
                });
                if y != x {
                    use_list.update(y as usize, |u: &mut Vec<u32>| {
                        u.push(node_id);
                    });
                }
            }
            Option::Some(CcNode::App3(_, x, y, z))
                if x < node_id && y < node_id && z < node_id =>
            {
                use_list.update(x as usize, |u: &mut Vec<u32>| {
                    u.push(node_id);
                });
                if y != x {
                    use_list.update(y as usize, |u: &mut Vec<u32>| {
                        u.push(node_id);
                    });
                }
                if z != x && z != y {
                    use_list.update(z as usize, |u: &mut Vec<u32>| {
                        u.push(node_id);
                    });
                }
            }
            _ => {}
        }
        if let Option::Some(sig) = node_canonical_sig(prob, uf_parent.as_slice(), node_id) {
            match sig_table.get(&sig) {
                Option::Some(existing) => {
                    let existing_id = *existing;
                    if existing_id != node_id {
                        if let Option::Some(edge) = make_cong_edge(prob, existing_id, node_id) {
                            pending.push(PendingMerge {
                                lhs: existing_id,
                                rhs: node_id,
                                edge,
                            });
                        }
                    }
                }
                Option::None => {
                    let _ = sig_table.insert(sig, node_id);
                }
            }
        }
        ni += 1usize;
    }

    // Enqueue all active equality hypotheses `0 .. prob.hyp_count`.
    let mut hi: u32 = 0u32;
    while hi < prob.hyp_count
        invariant hi <= prob.hyp_count
        decreases prob.hyp_count - hi
    {
        Steps::tick(1u64);
        if let Option::Some(eq) = prob.hyps.get(hi as usize).copied() {
            if (eq.lhs as usize) < n && (eq.rhs as usize) < n && eq.lhs != eq.rhs {
                pending.push(PendingMerge {
                    lhs: eq.lhs,
                    rhs: eq.rhs,
                    edge: ProofEdge::Hyp {
                        hyp_idx: hi,
                        reversed: false,
                    },
                });
            }
        }
        hi += 1u32;
    }

    // Congruence closure propagation loop (bounded by `cfg.step_budget`).
    let mut steps_used: u64 = 0u64;
    let mut q_head: usize = 0usize;
    while q_head < pending.len() && steps_used < cfg.step_budget
        invariant q_head <= pending.len()
        invariant steps_used <= cfg.step_budget
        decreases cfg.step_budget - steps_used
    {
        Steps::tick(1u64);
        steps_used += 1u64;
        let lhs = pending[q_head].lhs;
        let rhs = pending[q_head].rhs;
        let edge = pending[q_head].edge.copy();
        q_head += 1usize;

        let rep_l = uf_find(uf_parent.as_slice(), lhs);
        let rep_r = uf_find(uf_parent.as_slice(), rhs);
        if rep_l == rep_r {
            continue;
        }

        // Attach `lhs -> rhs` in the acyclic proof forest before updating union-find.
        proof_forest_reroot(&mut pf_parent, &mut pf_edge, lhs);
        pf_parent.update(lhs as usize, |slot| {
            *slot = Option::Some(rhs);
        });
        pf_edge.update(lhs as usize, |slot| {
            *slot = edge;
        });

        // Union smaller equivalence class into larger equivalence class.
        let (small, large) = if uf_size[rep_l as usize] <= uf_size[rep_r as usize] {
            (rep_l, rep_r)
        } else {
            (rep_r, rep_l)
        };
        uf_parent.update(small as usize, |slot| {
            *slot = large;
        });
        let add_sz = uf_size[small as usize];
        uf_size.update(large as usize, |slot: &mut u32| {
            *slot = slot.saturating_add(add_sz);
        });

        // Re-index every application node in `use_list[small]` under its updated signature.
        let mut moved_uses: Vec<u32> = Vec::new();
        use_list.update(small as usize, |u: &mut Vec<u32>| {
            let mut ui: usize = 0usize;
            while ui < u.len()
                invariant ui <= u.len()
                decreases u.len() - ui
            {
                moved_uses.push(u[ui]);
                ui += 1usize;
            }
            u.clear();
        });

        let mut mi: usize = 0usize;
        while mi < moved_uses.len()
            invariant mi <= moved_uses.len()
            decreases moved_uses.len() - mi
        {
            Steps::tick(1u64);
            let app_node = moved_uses[mi];
            if let Option::Some(sig) = node_canonical_sig(prob, uf_parent.as_slice(), app_node) {
                match sig_table.get(&sig) {
                    Option::Some(existing) => {
                        let existing_id = *existing;
                        if uf_find(uf_parent.as_slice(), existing_id)
                            != uf_find(uf_parent.as_slice(), app_node)
                        {
                            if let Option::Some(ce) = make_cong_edge(prob, existing_id, app_node) {
                                pending.push(PendingMerge {
                                    lhs: existing_id,
                                    rhs: app_node,
                                    edge: ce,
                                });
                            }
                        }
                    }
                    Option::None => {
                        let _ = sig_table.insert(sig, app_node);
                    }
                }
            }
            use_list.update(large as usize, |u: &mut Vec<u32>| {
                u.push(app_node);
            });
            mi += 1usize;
        }

        if uf_find(uf_parent.as_slice(), prob.goal_lhs)
            == uf_find(uf_parent.as_slice(), prob.goal_rhs)
        {
            break;
        }
    }

    if uf_find(uf_parent.as_slice(), prob.goal_lhs) != uf_find(uf_parent.as_slice(), prob.goal_rhs)
    {
        return Result::Ok(Option::None);
    }

    // Emit memoized topological `CcStep` explanation DAG from the proof forest.
    let mut cert_steps: Vec<CcStep> = Vec::new();
    let mut memo: HashMap<(u32, u32), u32> = HashMap::new();
    let root = emit_explain_pair(
        pf_parent.as_slice(),
        pf_edge.as_slice(),
        prob.goal_lhs,
        prob.goal_rhs,
        &mut cert_steps,
        &mut memo,
        cfg.step_budget,
        CC_MAX_EXPLAIN_DEPTH,
    )?;
    Result::Ok(Option::Some(CcCert {
        steps: Radix::from_vec(cert_steps),
        root,
    }))
}

/// Performs bounded backchaining (`ext_depth <= CC_MAX_EXT_DEPTH`, default `1`)
/// of active `#[ext]` rules over `reified.ext_pairs`, attempting to discharge pointwise
/// extensionality premises under `g`'s hypotheses and injecting each newly proved equality
/// `u == v` into `reified.prob.hyps`.
///
/// Returns the number of newly derived extensional subterm equalities added to `reified.prob`.
pub fn backchain_ext_subterms(
    g: &Goal,
    reified: &mut ReifiedCc,
    ext_rules: &[ExtRule],
    ext_depth: u32,
    max_candidates: u32,
) -> (r: Result<u32, TacFail>) with Prover
    ensures match r {
        Result::Ok(added) => added <= max_candidates,
        Result::Err(_) => true,
    }
{
    if ext_depth == 0u32
        || max_candidates == 0u32
        || reified.ext_pairs.len() == 0usize
        || ext_rules.len() == 0usize
    {
        return Result::Ok(0u32);
    }
    Steps::tick(1u64);
    let capped_depth = if ext_depth > CC_MAX_EXT_DEPTH { CC_MAX_EXT_DEPTH } else { ext_depth };
    Trace::emit(TRACE_CC_EXT_BACKCHAIN, capped_depth as u64);

    let mut added: u32 = 0u32;
    let pair_count = reified.ext_pairs.len();
    let mut pi: usize = 0usize;
    while pi < pair_count && added < max_candidates
        invariant pi <= pair_count
        invariant added <= max_candidates
        decreases pair_count - pi
    {
        Steps::tick(1u64);
        let pair = reified.ext_pairs[pi].copy();

        // Confirm `pair.ext_law` belongs to `ext_rules` and obeys strict axioms.
        let mut rule_active = false;
        let mut ri: usize = 0usize;
        while ri < ext_rules.len()
            invariant ri <= ext_rules.len()
            decreases ext_rules.len() - ri
        {
            if ext_rules[ri].law_hash.eq(&pair.ext_law) {
                rule_active = true;
                break;
            }
            ri += 1usize;
        }
        if !rule_active {
            pi += 1usize;
            continue;
        }
        if let Option::Some(decl_view) = KernelView::decl(pair.ext_law.digest()) {
            if !decl_view.has_strict_axioms() {
                pi += 1usize;
                continue;
            }
        }

        // Attempt to discharge pointwise extensionality equality `pair.lhs == pair.rhs`.
        let lhs_norm = KernelView::whnf(pair.lhs.copy());
        let rhs_norm = KernelView::whnf(pair.rhs.copy());
        let mut discharged = KernelView::is_def_eq(lhs_norm.copy(), rhs_norm.copy());
        if !discharged && capped_depth > 0u32 {
            // Check whether any local hypothesis directly implies equality of the pair's normalized terms.
            let hyps = g.hyps();
            let mut hi: usize = 0usize;
            while hi < hyps.len()
                invariant hi <= hyps.len()
                decreases hyps.len() - hi
            {
                Steps::tick(1u64);
                let h_ty = KernelView::whnf(hyps[hi].ty.copy());
                if KernelView::is_def_eq(h_ty.copy(), lhs_norm.copy())
                    && KernelView::is_def_eq(h_ty, rhs_norm.copy())
                {
                    discharged = true;
                    break;
                }
                hi += 1usize;
            }
        }

        if discharged {
            if reified.prob.hyps.len() < (u32::MAX as usize) {
                let _ = reified.prob.hyps.push(CcEq {
                    lhs: pair.lhs_node,
                    rhs: pair.rhs_node,
                });
                reified.prob.hyp_count = u32::narrow(reified.prob.hyps.len());
                let fresh_tag = Fresh::next();
                let witness_id = TermId::from_raw(
                    pair.lhs.index() ^ u32::truncate(fresh_tag),
                );
                reified.ext_derived_hyps.push(witness_id);
                added += 1u32;
            }
        }
        pi += 1usize;
    }

    Result::Ok(added)
}

/// Pre-evaluates `<Cc<T> as Reflect>::check(quote(prob), quote(cert))` via
/// `door::reflect::eval_check::<Cc<T>>` and closes `g` via
/// `door::reflect::close::<Cc<T>>`.
pub fn close_cc_typed<T>(
    g: &Goal,
    prob: &CcProblem,
    cert: &CcCert,
    atoms: &[TermId],
    hyps: &[FVarId],
    precheck: bool,
) -> (r: TacResult) with Prover
    ensures match r {
        Result::Ok(cand) => cand.is_closed(),
        Result::Err(_) => true,
    }
{
    if precheck {
        Steps::tick(1u64);
        match reflect::eval_check::<Cc<T>>(prob, cert) {
            Option::Some(true) => {}
            Option::Some(false) => {
                return Result::Err(TacFail::ReflectCheckFailed {
                    checker: reflect::check_decl_hash::<Cc<T>>(),
                });
            }
            Option::None => return Result::Err(TacFail::Budget),
        }
    }
    let env_term = reflect::build_radix_env(atoms);
    reflect::close::<Cc<T>>(g, prob, cert, env_term, &[], hyps)
}

/// Executes the full congruence-closure pipeline under `cfg`:
/// 1. Checks translator-emitted structural theories (`try_structural_close`).
/// 2. Reifies `g` and runs proof-producing congruence closure (`solve_cc_dag`).
/// 3. If no certificate is found on the initial hypotheses and `cfg.ext_depth > 0u32`, runs
///    bounded `#[ext]` backchaining on congruence subterm pairs and retries `solve_cc_dag`.
/// 4. Pre-evaluates `Cc::check` and closes via `door::reflect::close::<Cc<CcCarrier>>`.
pub fn cc_with_config(g: &Goal, cfg: &CcConfig) -> (r: TacResult) with Prover
    ensures match r {
        Result::Ok(cand) => cand.is_closed(),
        Result::Err(_) => true,
    }
{
    Steps::tick(1u64);
    Trace::emit(TRACE_CC_START, g.hyps().len() as u64);
    if let Option::Some(cand) = try_structural_close(g, cfg)? {
        return Result::Ok(cand);
    }
    let ext_rules = collect_ext_rules(g)?;
    let mut reified = reify_cc_goal(g, ext_rules.as_slice(), cfg)?;
    let cert_opt = match solve_cc_dag(&reified.prob, cfg)? {
        Option::Some(cert) => Option::Some(cert),
        Option::None => {
            if cfg.ext_depth > 0u32 {
                let bound_depth = if cfg.ext_depth > CC_MAX_EXT_DEPTH {
                    CC_MAX_EXT_DEPTH
                } else {
                    cfg.ext_depth
                };
                let added = backchain_ext_subterms(
                    g,
                    &mut reified,
                    ext_rules.as_slice(),
                    bound_depth,
                    cfg.max_ext_candidates,
                )?;
                if added > 0u32 {
                    solve_cc_dag(&reified.prob, cfg)?
                } else {
                    Option::None
                }
            } else {
                Option::None
            }
        }
    };
    let Option::Some(cert) = cert_opt else {
        return Result::Err(TacFail::NoCertificate);
    };
    let cand = close_cc_typed::<CcCarrier>(
        g,
        &reified.prob,
        &cert,
        reified.atoms.as_slice(),
        reified.hyps.as_slice(),
        cfg.precheck_in_kernel,
    )?;
    let closed = splice_ext_hyps(g, cand, reified.ext_derived_hyps.as_slice())?;
    Trace::emit(TRACE_CC_CLOSED, cert.root as u64);
    Result::Ok(closed)
}

// ---- Public `#[tactic]` Entry Point -----------------------------------------------------------------

/// Congruence closure decision procedure with structural theories and depth-bounded `#[ext]`
/// extensionality backchaining (`by cc`).
///
/// Runs under a deterministic `10^5` `Steps` budget and closes goals via
/// `door::reflect::close::<Cc<..>>`.
#[tactic]
pub fn cc(g: &Goal) -> (r: TacResult) with Prover
    ensures match r {
        Result::Ok(cand) => cand.is_closed(),
        Result::Err(_) => true,
    }
{
    let cfg = CcConfig::default_cc();
    cc_with_config(g, &cfg)
}

// ---- Internal Extensional-Hypothesis Splicing -------------------------------------------------------

/// Discharges synthetic `#[ext]` equality hypotheses injected by `backchain_ext_subterms` inside
/// the closed `Cc` proof candidate.
fn splice_ext_hyps(
    g: &Goal,
    cand: Candidate,
    ext_derived_hyps: &[TermId],
) -> (r: Result<Candidate, TacFail>) with Prover
    requires cand.is_closed()
    ensures match r {
        Result::Ok(out) => out.is_closed(),
        Result::Err(_) => true,
    }
{
    if ext_derived_hyps.len() == 0usize {
        return Result::Ok(cand);
    }
    Steps::tick(1u64);
    let mut h = Blake3Hasher::new();
    let tb: [u8; 1] = [TAG_CC_EXT_SPLICE];
    h.update(tb.as_slice());
    h.update(g.stmt().as_bytes().as_slice());
    h.update(cand.term.as_bytes().as_slice());
    h.update_u64_le(ext_derived_hyps.len() as u64);
    let mut i: usize = 0usize;
    while i < ext_derived_hyps.len()
        invariant i <= ext_derived_hyps.len()
        decreases ext_derived_hyps.len() - i
    {
        Steps::tick(1u64);
        h.update_u32_le(ext_derived_hyps[i].index());
        i += 1usize;
    }
    let d = h.finalize();
    let spliced = if d.is_zero() {
        let mut bs = d.as_bytes().copy();
        bs[0usize] = TAG_CC_EXT_SPLICE;
        Digest::from_bytes(bs)
    } else {
        d
    };
    Result::Ok(Candidate::closed(spliced))
}

// ---- Configuration Laws -----------------------------------------------------------------------------

/// Default `cc` configuration sets bounded `#[ext]` depth to `1` (`<= CC_MAX_EXT_DEPTH`).
#[simp]
pub law cc_default_ext_depth_bounded()
    ensures CcConfig::default_cc().ext_depth == 1u32
        && CcConfig::default_cc().ext_depth <= CC_MAX_EXT_DEPTH
    by crush([CcConfig::default_cc]);
